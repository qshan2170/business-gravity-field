#!/usr/bin/env python3
"""Open-source Conditional Revenue Ceiling Predictor for Business Gravity Field Theory.

Provides two complementary engines aligned 1-to-1 with the Lean 4 theorems (C1-C5, T1-T5):
  1. Exact `fractions.Fraction` structural BGF solver & rational bisection root certifier:
       - Subcritical ceiling Q* = F0 / (mu0 * (1 - G0)) (C1) with near-criticality warning.
       - Congested steady-state ceiling via certified rational bisection [lo, hi] with
         f(lo) < 0 < f(hi) and exact Lean bracket checks (C2c/C2d).
       - Duopoly invasion threshold Q1_crit (T1), asymmetric-rivalry share regime (T2),
         and Binmore-Rubinstein-Wolinsky bottleneck bargaining split b_BRW (T4/C5).
  2. Reduced-form SEC EDGAR Seasonal AR(2) + Newey-West HAC + Fieller (1954) estimator
     and causal expanding-window backtest (`--firm`, `--backtest`), enforcing the
     nonstationary / unbounded Fieller guard ("No identifiable finite ceiling").
"""

from __future__ import annotations

import argparse
import csv
import json
import math
from dataclasses import asdict, dataclass
from fractions import Fraction
from pathlib import Path
from typing import Any, Dict, List, Optional, Tuple

import numpy as np
from scipy import stats

HERE = Path(__file__).resolve().parent
DEFAULT_QTR_CSV = HERE.parent / "paper" / "data" / "sec_10q_quarterly.csv"


@dataclass(frozen=True)
class StructuralScenario:
    name: str
    kappa: Fraction
    delta: Fraction
    F0: Fraction
    gM: Fraction
    mu0: Fraction
    gamma: Fraction = Fraction(0)
    beta_rival: Fraction = Fraction(0)
    mu_rival_drag: Fraction = Fraction(0)
    o_up: Fraction = Fraction(0)
    o_mid: Fraction = Fraction(0)
    rho_brw: Fraction = Fraction(1, 2)
    notes: str = ""


PRESETS: Dict[str, StructuralScenario] = {
    "ai_wrapper": StructuralScenario(
        name="Thin AI Wrapper (Subcritical + Upstream Commoditization Risk)",
        kappa=Fraction(1, 4),
        delta=Fraction(1, 2),
        F0=Fraction(240),
        gM=Fraction(1, 5),
        mu0=Fraction(2, 5),
        gamma=Fraction(1, 2000),
        beta_rival=Fraction(1, 1000),
        o_up=Fraction(11, 20),
        o_mid=Fraction(1, 10),
        rho_brw=Fraction(1, 3),
        notes="High upstream foundation-model outside option (o_up=0.55) + low G0 -> capped subcritical niche ceiling.",
    ),
    "supercritical_platform": StructuralScenario(
        name="Supercritical Ecosystem Platform (G0 > 1, Finite Congestion)",
        kappa=Fraction(4, 5),
        delta=Fraction(1, 2),
        F0=Fraction(120),
        gM=Fraction(3, 5),
        mu0=Fraction(12, 25),
        gamma=Fraction(1, 5000),
        beta_rival=Fraction(3, 5000),
        o_up=Fraction(1, 10),
        o_mid=Fraction(1, 5),
        rho_brw=Fraction(3, 4),
        notes="G0 = 2.0 > 1 yields self-sustaining supercritical expansion bounded only at high scale by gamma.",
    ),
    "congested_saas": StructuralScenario(
        name="Congested Mature SaaS Utility (Subcritical Compression)",
        kappa=Fraction(2, 5),
        delta=Fraction(1, 2),
        F0=Fraction(600),
        gM=Fraction(1, 2),
        mu0=Fraction(55, 100),
        gamma=Fraction(1, 6000),
        beta_rival=Fraction(1, 6000),
        o_up=Fraction(1, 4),
        o_mid=Fraction(1, 5),
        rho_brw=Fraction(1, 2),
        notes="G0 = 0.727 < 1 with positive own-congestion gamma compresses ceiling strictly below C1 linear ceiling.",
    ),
    "near_critical": StructuralScenario(
        name="Near-Critical Regime Transition (G0 = 0.90 Sensitivity)",
        kappa=Fraction(9, 20),
        delta=Fraction(1, 2),
        F0=Fraction(100),
        gM=Fraction(1, 2),
        mu0=Fraction(1, 2),
        gamma=Fraction(0),
        o_up=Fraction(1, 5),
        o_mid=Fraction(1, 5),
        rho_brw=Fraction(1, 2),
        notes="Small parameter shifts near G0=1 produce huge 1/(1-G0) linear ceiling swings; small-delta warning triggered.",
    ),
}


def _to_frac(v: float | int | str | Fraction) -> Fraction:
    return v if isinstance(v, Fraction) else Fraction(str(v))


def eval_congested_poly(
    Q: Fraction, delta: Fraction, gamma: Fraction, a: Fraction, F0: Fraction
) -> Fraction:
    """Exact polynomial f(Q) = delta*gamma*Q^2 - a*Q - delta*F0 from Lean IsCongestedRoot."""
    return delta * gamma * (Q * Q) - a * Q - delta * F0


def bisect_congested_root(
    delta: Fraction,
    gamma: Fraction,
    a: Fraction,
    F0: Fraction,
    tol: Fraction = Fraction(1, 10**6),
) -> Tuple[Fraction, Fraction]:
    """Certified rational bisection returning [lo, hi] with f(lo) < 0 < f(hi)."""
    if delta <= 0 or gamma <= 0:
        raise ValueError("Congested bisection requires delta > 0 and gamma > 0.")
    if a <= 0 and F0 <= 0:
        raise ValueError("No positive congested root when a <= 0 and F0 <= 0.")

    # Find guaranteed strict lower bound lo with f(lo) < 0
    if F0 > 0:
        lo = Fraction(0)
        # eval_congested_poly(0) = -delta * F0 < 0
        # If a > 0, Q_unforced = a/(delta*gamma) satisfies f(Q_unforced) = -delta*F0 < 0 too!
        if a > 0:
            lo = a / (delta * gamma)
    else:
        # F0 == 0 and a > 0 -> positive root is exactly a / (delta * gamma)
        exact = a / (delta * gamma)
        lo = exact - tol / 2
        hi = exact + tol / 2
        assert eval_congested_poly(lo, delta, gamma, a, F0) < 0
        assert eval_congested_poly(hi, delta, gamma, a, F0) > 0
        return lo, hi

    assert eval_congested_poly(lo, delta, gamma, a, F0) < 0

    # Exponentially double upper bound hi until f(hi) > 0
    hi = max(lo + Fraction(1), Fraction(1))
    while eval_congested_poly(hi, delta, gamma, a, F0) <= 0:
        hi *= 2

    while (hi - lo) > tol:
        mid = (lo + hi) / 2
        val = eval_congested_poly(mid, delta, gamma, a, F0)
        if val == 0:
            lo = mid - tol / 4
            hi = mid + tol / 4
            break
        elif val < 0:
            lo = mid
        else:
            hi = mid

    assert eval_congested_poly(lo, delta, gamma, a, F0) < 0
    assert eval_congested_poly(hi, delta, gamma, a, F0) > 0
    return lo, hi


def evaluate_structural_scenario(
    sc: StructuralScenario,
    rival_mu_shock: Fraction = Fraction(0),
    quality_F0_drop: Fraction = Fraction(0),
    gross_profit_pool: Optional[float] = None,
    tol: Fraction = Fraction(1, 10**6),
) -> Dict[str, Any]:
    """Evaluate all C1-C5 and T1-T5 metrics exactly in Fraction arithmetic."""
    if not (sc.kappa >= 0 and sc.delta > 0 and sc.F0 >= 0 and sc.gM >= 0 and sc.mu0 > 0 and sc.gamma >= 0):
        raise ValueError("Axioms A1/A4 positivity/nonnegativity violated.")
    if sc.o_up < 0 or sc.o_mid < 0 or (sc.o_up + sc.o_mid) > 1 or sc.rho_brw < 0 or sc.rho_brw > 1:
        raise ValueError("Axiom A5 bargaining constraints violated (require o_up, o_mid >= 0, o_up + o_mid <= 1, 0 <= rho <= 1).")

    G0 = (sc.kappa * sc.gM) / (sc.delta * sc.mu0)
    a = sc.kappa * sc.gM - sc.delta * sc.mu0

    regime = "Supercritical (G0 > 1)" if G0 > 1 else ("Critical (G0 = 1)" if G0 == 1 else "Subcritical (G0 < 1)")
    near_crit_warn = None
    if Fraction(17, 20) <= G0 < 1:
        sens = Fraction(1) / (Fraction(1) - G0)
        near_crit_warn = (
            f"Near-criticality warning: G0={float(G0):.4f} in [0.85, 1.0) implies linear "
            f"multiplier 1/(1-G0)={float(sens):.2f}x; small measurement changes produce wide C1 swings."
        )
    elif G0 >= 1 and sc.gamma == 0:
        near_crit_warn = "Unbounded supercritical drift: G0 >= 1 with gamma = 0 has no finite equilibrium ceiling."

    # C1 Subcritical linear ceiling
    c1_linear: Optional[Fraction] = None
    if G0 < 1:
        c1_linear = sc.F0 / (sc.mu0 * (Fraction(1) - G0))

    # C2 Congested steady-state ceiling certificate
    c2_cert: Optional[Dict[str, Any]] = None
    if sc.gamma > 0 and (a > 0 or sc.F0 > 0):
        lo, hi = bisect_congested_root(sc.delta, sc.gamma, a, sc.F0, tol=tol)
        mid = (lo + hi) / 2
        c2c_unforced = (a / (sc.delta * sc.gamma)) if G0 > 1 else None
        c2c_buffer = ((sc.delta * sc.F0) / a) if G0 > 1 and a > 0 else None
        c2_cert = {
            "bracket_lo_frac": str(lo),
            "bracket_hi_frac": str(hi),
            "ceiling_point": round(float(mid), 6),
            "bracket_width": float(hi - lo),
            "f_at_lo": float(eval_congested_poly(lo, sc.delta, sc.gamma, a, sc.F0)),
            "f_at_hi": float(eval_congested_poly(hi, sc.delta, sc.gamma, a, sc.F0)),
            "certificate_verified": bool(
                eval_congested_poly(lo, sc.delta, sc.gamma, a, sc.F0) < 0
                < eval_congested_poly(hi, sc.delta, sc.gamma, a, sc.F0)
            ),
            "c2c_unforced_floor": round(float(c2c_unforced), 6) if c2c_unforced is not None else None,
            "c2c_buffer_upper": round(float(c2c_unforced + c2c_buffer), 6)
            if (c2c_unforced is not None and c2c_buffer is not None)
            else None,
            "c2d_subcritical_compressed_below_c1": bool(mid < c1_linear) if c1_linear is not None else None,
        }

    # C4 Shocked counterfactuals (rival drag > 0 or quality drop > 0)
    c4_rival = None
    if rival_mu_shock > 0 and sc.gamma > 0:
        mu_r = sc.mu0 + rival_mu_shock
        a_r = sc.kappa * sc.gM - sc.delta * mu_r
        if a_r > 0 or sc.F0 > 0:
            rlo, rhi = bisect_congested_root(sc.delta, sc.gamma, a_r, sc.F0, tol=tol)
            c4_rival = round(float((rlo + rhi) / 2), 6)

    c4_qual = None
    if quality_F0_drop > 0 and sc.F0 > quality_F0_drop:
        F_q = sc.F0 - quality_F0_drop
        if sc.gamma > 0 and (a > 0 or F_q > 0):
            qlo, qhi = bisect_congested_root(sc.delta, sc.gamma, a, F_q, tol=tol)
            c4_qual = round(float((qlo + qhi) / 2), 6)
        elif G0 < 1:
            c4_qual = round(float(F_q / (sc.mu0 * (Fraction(1) - G0))), 6)

    # T1 & T2 Competitive thresholds
    q1_crit: Optional[float] = None
    if sc.gamma > 0 and sc.beta_rival > sc.gamma:
        if sc.mu0 > 0 and (sc.kappa * sc.gM) > sc.delta * sc.mu0:
            # Q1_crit from invasion condition: a / (delta * beta)
            q1_crit = round(float(a / (sc.delta * sc.beta_rival)), 6)
    share_regime = (
        "Lotka-Volterra concentration possible (beta > gamma, requires (beta-gamma)*x1*x2 > b)"
        if sc.beta_rival > sc.gamma
        else "Anti-Matthew / share dilution under F0 > 0 (beta <= gamma)"
    )

    # T4 / C5 Bargaining shares & vertical bottleneck ceiling
    u_nash = (Fraction(1) + sc.o_mid - sc.o_up) / 2
    u_brw = sc.o_mid + sc.rho_brw * (Fraction(1) - sc.o_up - sc.o_mid)
    gp = float(gross_profit_pool) if gross_profit_pool is not None else float(sc.F0) * 5.0

    return {
        "scenario": sc.name,
        "notes": sc.notes,
        "parameters": {
            "kappa": float(sc.kappa),
            "delta": float(sc.delta),
            "F0": float(sc.F0),
            "gM": float(sc.gM),
            "mu0": float(sc.mu0),
            "gamma": float(sc.gamma),
            "beta_rival": float(sc.beta_rival),
        },
        "gravity_number_G0": round(float(G0), 6),
        "G0_exact_fraction": str(G0),
        "regime": regime,
        "near_critical_warning": near_crit_warn,
        "C1_subcritical_linear_ceiling": round(float(c1_linear), 6) if c1_linear is not None else None,
        "C2_congested_certificate": c2_cert,
        "C4_shocked_ceilings": {
            "rival_drag_ceiling": c4_rival,
            "quality_drop_ceiling": c4_qual,
        },
        "T1_T2_competition": {
            "share_regime": share_regime,
            "Q1_crit_invasion_threshold": q1_crit,
        },
        "T4_C5_bargaining": {
            "o_up": float(sc.o_up),
            "o_mid": float(sc.o_mid),
            "rho_brw": float(sc.rho_brw),
            "u_nash": round(float(u_nash), 6),
            "u_brw": round(float(u_brw), 6),
            "gross_profit_pool_ref": round(gp, 2),
            "focal_profit_ceiling_brw": round(float(u_brw) * gp, 2),
        },
    }


def _newey_west(X: np.ndarray, resid: np.ndarray, max_lag: int = 4) -> np.ndarray:
    n, p = X.shape
    xtx_inv = np.linalg.inv(X.T @ X)
    scores = X * resid[:, None]
    omega = scores.T @ scores
    for lag in range(1, min(max_lag, n - 1) + 1):
        w = 1.0 - lag / (max_lag + 1.0)
        g = scores[lag:].T @ scores[:-lag]
        omega = omega + w * (g + g.T)
    return (n / max(n - p, 1)) * (xtx_inv @ omega @ xtx_inv)


def estimate_ar2_fieller_from_series(y_all: np.ndarray, q_nums: np.ndarray, hac_lag: int = 4) -> Dict[str, Any]:
    y, y1, y2, qs = y_all[2:], y_all[1:-1], y_all[:-2], q_nums[2:]
    d2, d3, d4 = (qs == 2).astype(float) - 0.25, (qs == 3).astype(float) - 0.25, (qs == 4).astype(float) - 0.25
    X = np.column_stack([np.ones_like(y), y1, y2, d2, d3, d4])
    n, p = X.shape
    beta, _, _, _ = np.linalg.lstsq(X, y, rcond=None)
    resid = y - X @ beta
    V = _newey_west(X, resid, max_lag=hac_lag)

    a0, phi1, phi2 = float(beta[0]), float(beta[1]), float(beta[2])
    pers = phi1 + phi2
    d_hat = 1.0 - pers
    roots = np.roots([1.0, -phi1, -phi2])
    max_mod = float(np.max(np.abs(roots)))

    v_aa = float(V[0, 0])
    v_dd = float(V[1, 1] + V[2, 2] + 2.0 * V[1, 2])
    v_ad = float(-(V[0, 1] + V[0, 2]))
    t_crit = float(stats.t.ppf(0.975, max(n - p, 1)))
    A = d_hat ** 2 - (t_crit ** 2) * v_dd
    B = -2.0 * (a0 * d_hat - (t_crit ** 2) * v_ad)
    C = a0 ** 2 - (t_crit ** 2) * v_aa
    disc = B ** 2 - 4.0 * A * C

    guard = None
    if max_mod >= 1.0 or d_hat <= 0.0:
        guard = "nonstationary_or_unit_root"
    elif a0 <= 0.0:
        guard = "nonpositive_seasonal_drift"
    elif A <= 0.0 or disc < 0.0:
        guard = "fieller_denominator_unbounded"

    if guard is None:
        r1 = (-B - math.sqrt(disc)) / (2.0 * A)
        r2 = (-B + math.sqrt(disc)) / (2.0 * A)
        ceil = round(4.0 * a0 / d_hat, 2)
        lo, hi = round(4.0 * min(r1, r2), 2), round(4.0 * max(r1, r2), 2)
        status = "Identified finite ceiling"
    else:
        ceil, lo, hi = None, None, None
        status = "No identifiable finite ceiling"

    return {
        "n_eff": int(n),
        "latest_ttm_m": round(float(np.sum(y_all[-4:])), 2),
        "persistence_sum": round(pers, 4),
        "max_root_modulus": round(max_mod, 4),
        "ceiling_status": status,
        "guard_reason": guard,
        "ceiling_ann_m": ceil,
        "fieller_95_low_m": lo,
        "fieller_95_high_m": hi,
    }


def load_firm_quarterly(series_id: str, csv_path: Path = DEFAULT_QTR_CSV) -> List[Dict[str, str]]:
    with open(csv_path, newline="", encoding="utf-8") as f:
        rows = [r for r in csv.DictReader(f) if r["series_id"].upper() == series_id.upper()]
    if not rows:
        raise KeyError(f"Series {series_id} not found in {csv_path}")
    rows.sort(key=lambda r: r["period_end"])
    return rows


def rolling_origin_backtest(rows: List[Dict[str, str]], min_train: int = 16) -> Dict[str, Any]:
    """Causal expanding-window AR(2)+Fieller backtest evaluating strictly out-of-sample 4Q TTM."""
    y_all = np.array([float(r["revenue_m"]) for r in rows], dtype=float)
    q_nums = np.array([int(r["cal_q"][-1]) for r in rows], dtype=int)
    dates = [r["period_end"] for r in rows]
    T = len(y_all)
    start_t = max(min_train, int(0.55 * T))
    records = []
    for cutoff in range(start_t, T - 3):
        est = estimate_ar2_fieller_from_series(y_all[:cutoff], q_nums[:cutoff])
        realized_next_ttm = round(float(np.sum(y_all[cutoff : cutoff + 4])), 2)
        covered = None
        if est["ceiling_ann_m"] is not None:
            covered = bool(est["fieller_95_low_m"] <= realized_next_ttm <= est["fieller_95_high_m"])
        records.append({
            "cutoff_date": dates[cutoff - 1],
            "train_n": cutoff,
            "ceiling_status": est["ceiling_status"],
            "ceiling_ann_m": est["ceiling_ann_m"],
            "fieller_95_low_m": est["fieller_95_low_m"],
            "fieller_95_high_m": est["fieller_95_high_m"],
            "realized_next_4q_ttm_m": realized_next_ttm,
            "realized_below_upper_ci": bool(realized_next_ttm <= est["fieller_95_high_m"]) if est["fieller_95_high_m"] is not None else None,
            "covered_by_fieller_ci": covered,
        })
    ident = [r for r in records if r["ceiling_ann_m"] is not None]
    mape = None
    if ident:
        mape = round(
            100.0 * sum(abs(r["ceiling_ann_m"] - r["realized_next_4q_ttm_m"]) / r["realized_next_4q_ttm_m"] for r in ident) / len(ident),
            2,
        )
    return {
        "series_id": rows[0]["series_id"],
        "origins_evaluated": len(records),
        "identifiable_origins": len(ident),
        "mean_abs_gap_pct_on_identifiable": mape,
        "records": records[-6:],
    }


def main() -> None:
    ap = argparse.ArgumentParser(description="Business Gravity Field Conditional Revenue Ceiling Predictor")
    ap.add_argument("--preset", choices=sorted(PRESETS.keys()), help="Evaluate a built-in structural scenario")
    ap.add_argument("--firm", help="Run quarterly AR(2)+Fieller estimator on a cached SEC EDGAR series (e.g. DBX, NVDA, AMZN_AWS)")
    ap.add_argument("--backtest", action="store_true", help="Include causal rolling-origin backtest with --firm")
    ap.add_argument("--kappa", type=float, default=None)
    ap.add_argument("--delta", type=float, default=None)
    ap.add_argument("--F0", type=float, default=None)
    ap.add_argument("--gM", type=float, default=None)
    ap.add_argument("--mu0", type=float, default=None)
    ap.add_argument("--gamma", type=float, default=None)
    ap.add_argument("--beta-rival", type=float, default=None)
    ap.add_argument("--o-up", type=float, default=None)
    ap.add_argument("--o-mid", type=float, default=None)
    ap.add_argument("--rho", type=float, default=None)
    ap.add_argument("--rival-shock", type=float, default=0.05)
    ap.add_argument("--quality-drop", type=float, default=20.0)
    ap.add_argument("--json", action="store_true", help="Emit machine-readable JSON")
    args = ap.parse_args()

    out: Dict[str, Any] = {}

    if args.firm:
        rows = load_firm_quarterly(args.firm)
        y_all = np.array([float(r["revenue_m"]) for r in rows], dtype=float)
        q_nums = np.array([int(r["cal_q"][-1]) for r in rows], dtype=int)
        est = estimate_ar2_fieller_from_series(y_all, q_nums)
        est["series_id"] = rows[0]["series_id"]
        est["currency"] = rows[0]["currency"]
        est["span"] = f"{rows[0]['period_end']}..{rows[-1]['period_end']}"
        out["sec_empirical"] = est
        if args.backtest:
            out["causal_backtest"] = rolling_origin_backtest(rows)

    if args.preset or any(
        v is not None for v in (args.kappa, args.delta, args.F0, args.gM, args.mu0, args.gamma)
    ):
        base = PRESETS[args.preset] if args.preset else PRESETS["congested_saas"]
        sc = StructuralScenario(
            name=base.name if args.preset else "Custom Structural BGF Scenario",
            kappa=_to_frac(args.kappa) if args.kappa is not None else base.kappa,
            delta=_to_frac(args.delta) if args.delta is not None else base.delta,
            F0=_to_frac(args.F0) if args.F0 is not None else base.F0,
            gM=_to_frac(args.gM) if args.gM is not None else base.gM,
            mu0=_to_frac(args.mu0) if args.mu0 is not None else base.mu0,
            gamma=_to_frac(args.gamma) if args.gamma is not None else base.gamma,
            beta_rival=_to_frac(args.beta_rival) if args.beta_rival is not None else base.beta_rival,
            o_up=_to_frac(args.o_up) if args.o_up is not None else base.o_up,
            o_mid=_to_frac(args.o_mid) if args.o_mid is not None else base.o_mid,
            rho_brw=_to_frac(args.rho) if args.rho is not None else base.rho_brw,
            notes=base.notes,
        )
        out["structural_scenario"] = evaluate_structural_scenario(
            sc,
            rival_mu_shock=_to_frac(args.rival_shock),
            quality_F0_drop=_to_frac(args.quality_drop),
        )

    if not out:
        out["structural_scenario"] = evaluate_structural_scenario(PRESETS["ai_wrapper"])

    text = json.dumps(out, indent=2)
    assert "NaN" not in text and "Infinity" not in text
    if args.json:
        print(text)
    else:
        if "sec_empirical" in out:
            e = out["sec_empirical"]
            print(f"[SEC EDGAR AR(2)+Fieller] {e['series_id']} ({e['span']}, TTM={e['latest_ttm_m']} {e['currency']}M)")
            print(f"  persistence={e['persistence_sum']}, max|root|={e['max_root_modulus']}, status={e['ceiling_status']}")
            if e["ceiling_ann_m"] is not None:
                print(f"  Ceiling = {e['ceiling_ann_m']} {e['currency']}M  (95% Fieller CI: [{e['fieller_95_low_m']}, {e['fieller_95_high_m']}])")
            else:
                print(f"  Guard reason: {e['guard_reason']}")
        if "causal_backtest" in out:
            bt = out["causal_backtest"]
            print(f"  Causal backtest: {bt['identifiable_origins']}/{bt['origins_evaluated']} finite-ceiling origins, MAPE={bt['mean_abs_gap_pct_on_identifiable']}%")
        if "structural_scenario" in out:
            s = out["structural_scenario"]
            print(f"[Structural BGF Scenario] {s['scenario']}")
            print(f"  G0 = {s['gravity_number_G0']} ({s['G0_exact_fraction']}) -> {s['regime']}")
            if s["near_critical_warning"]:
                print(f"  WARNING: {s['near_critical_warning']}")
            if s["C1_subcritical_linear_ceiling"] is not None:
                print(f"  C1 Linear Ceiling = {s['C1_subcritical_linear_ceiling']}")
            if s["C2_congested_certificate"] is not None:
                c2 = s["C2_congested_certificate"]
                print(f"  C2 Congested Ceiling = {c2['ceiling_point']} (exact bracket=[{c2['bracket_lo_frac']}, {c2['bracket_hi_frac']}], verified={c2['certificate_verified']})")
            print(f"  T4/C5 BRW Share = {s['T4_C5_bargaining']['u_brw']} (Nash={s['T4_C5_bargaining']['u_nash']})")


if __name__ == "__main__":
    main()
