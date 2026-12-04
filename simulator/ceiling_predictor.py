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
DEFAULT_PANEL_V5_CSV = HERE.parent / "paper" / "data" / "sec_saas_panel_v5.csv"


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


def evaluate_two_layer_allocation(g1: float, g2: float, c12: float, c21: float) -> Dict[str, Any]:
    """Theorem 3 exact budget-constrained two-layer spillover dichotomy."""
    if g1 < 0 or g2 < 0 or c12 < 0 or c21 < 0:
        raise ValueError("Theorem 3 requires g1, g2, c12, c21 >= 0.")
    c = c12 * c21
    s = math.sqrt(c)
    g_hi, g_lo = (g1, g2) if g1 >= g2 else (g2, g1)
    stronger_layer = 1 if g1 >= g2 else 2

    if c < g1 * g2:
        curvature = "strictly_convex_dilution"
    elif abs(c - g1 * g2) < 1e-12:
        curvature = "linear_boundary"
    else:
        curvature = "strictly_concave"

    if s <= g_hi:
        theta_hi = 1.0
        rho_star = g_hi
        regime = "corner_focus"
    else:
        theta_hi = (s - g_lo) / (2.0 * s - g_hi - g_lo)
        rho_star = (s * s - g_hi * g_lo) / (2.0 * s - g_hi - g_lo)
        regime = "diversified_ignition" if (g_hi < 1.0 and rho_star >= 1.0) else "interior_synergy"

    theta_1 = theta_hi if stronger_layer == 1 else (1.0 - theta_hi)
    theta_2 = 1.0 - theta_1
    ign_frontier = (1.0 + math.sqrt(max(0.0, (1.0 - g1) * (1.0 - g2)))) if g_hi < 1.0 else None

    return {
        "theorem": "Theorem 3 (Budget-Constrained Two-Layer Spillovers)",
        "inputs": {"g1": g1, "g2": g2, "c12": c12, "c21": c21},
        "spillover_product_c": round(c, 6),
        "cross_spillover_s": round(s, 6),
        "convexity_boundary_sqrt_g1g2": round(math.sqrt(g1 * g2), 6),
        "curvature_regime": curvature,
        "diversification_threshold_max_g": round(g_hi, 6),
        "ignition_frontier_s_star": round(ign_frontier, 6) if ign_frontier is not None else None,
        "optimal_regime": regime,
        "stronger_standalone_layer": stronger_layer,
        "theta_1_star": round(theta_1, 6),
        "theta_2_star": round(theta_2, 6),
        "optimal_spectral_radius_rho_star": round(rho_star, 6),
        "ignites_supercriticality_from_subcritical_layers": bool(g_hi < 1.0 and rho_star >= 1.0),
    }


def evaluate_haircut_resolvent(
    r: float = 0.04,
    delta: float = 0.26,
    mu0: float = 0.40,
    kappa: float = 1.15,
    gM: float = 0.50,
    eta: float = 0.16,
    theta_M: float = 0.50,
    theta_Q: float = 0.50,
    g_max: float = 5.20,
    K_M: float = 2.60,
    alpha: float = 0.60,
    c_cost: float = 1.45,
) -> Dict[str, Any]:
    """Theorem 2(a)-(b) Theta-haircut resolvent, Secant gravity G_sec, and Lemma 1(b) thresholds."""
    if not (r > 0 and delta > 0 and mu0 > 0 and kappa >= 0 and gM >= 0 and eta >= 0):
        raise ValueError("Require r, delta, mu0 > 0 and kappa, gM, eta >= 0.")
    if not (0.0 <= theta_M <= 1.0 and 0.0 <= theta_Q <= 1.0):
        raise ValueError("Require theta_M, theta_Q in [0, 1].")

    a11 = r + delta + eta * (1.0 - theta_M)
    a22 = r + mu0 + eta * (1.0 - theta_Q)
    g0_eff = (kappa * gM) / (a11 * a22)
    g0_total_exit = (kappa * gM) / ((r + delta + eta) * (r + mu0 + eta))
    g0_moat_only_destroy = (kappa * gM) / ((r + delta + eta) * (r + mu0))

    p_myop = c_cost + (1.0 / alpha if alpha > 0 else 0.0)
    g_sec_0 = (kappa * g_max) / (2.0 * delta * K_M) if (delta > 0 and K_M > 0) else 0.0
    g_sec_myop = g_sec_0 * math.exp(-alpha * p_myop) if alpha > 0 else g_sec_0

    psi_pen_crit = 1.0 / (kappa * alpha) if (kappa > 0 and alpha > 0) else None
    psi_free_crit = (c_cost + 1.0 / alpha) / kappa if (kappa > 0 and alpha > 0) else None

    return {
        "theorem": "Lemma 1 & Theorems 1-2 (Theta-Haircut Resolvent & Secant Criticality)",
        "G0_eff_haircut": round(g0_eff, 6),
        "resolvent_nonnegative_finite_pv": bool(g0_eff < 1.0),
        "G0_eff_total_exit": round(g0_total_exit, 6),
        "G0_eff_moat_only_destruction": round(g0_moat_only_destroy, 6),
        "theorem2b_moat_only_ge_total_exit": bool(g0_moat_only_destroy >= g0_total_exit),
        "p_myopic_exp": round(p_myop, 4),
        "G_sec_free_zero_price": round(g_sec_0, 4),
        "G_sec_at_myopic_price": round(g_sec_myop, 4),
        "bistable_penetration_plausible": bool(g_sec_0 >= 1.0 and g_sec_myop < 1.0),
        "costate_below_cost_threshold": round(psi_pen_crit, 4) if psi_pen_crit is not None else None,
        "costate_free_tier_threshold": round(psi_free_crit, 4) if psi_free_crit is not None else None,
    }


def diagnose_billings_waterfall(ticker: str, panel_csv: Path = DEFAULT_PANEL_V5_CSV) -> Dict[str, Any]:
    """Module A/B diagnostic: separate GAAP Revenue Q from Implied Billings B = Q + dM and M/Q buffer."""
    rows: List[Dict[str, Any]] = []
    with open(panel_csv, newline="", encoding="utf-8") as f:
        for r in csv.DictReader(f):
            if r["ticker"].upper() == ticker.upper():
                q_m = float(r["Q_m"])
                m_m = float(r["M_m"])
                b_m = float(r["B_m"]) if r.get("B_m", "") != "" else None
                rows.append({
                    "cal_q": r["cal_q"],
                    "product_exp": int(r["product_exp"]),
                    "exit_status": r["exit_status"],
                    "Q_m": q_m,
                    "M_m": m_m,
                    "B_m": b_m,
                })
    if not rows:
        raise KeyError(f"Ticker {ticker} not found in {panel_csv}")
    rows.sort(key=lambda x: x["cal_q"])

    latest = rows[-1]
    mq_latest = latest["M_m"] / latest["Q_m"] if latest["Q_m"] > 0 else None
    pre = [r["M_m"] / r["Q_m"] for r in rows if r["cal_q"] <= "2022Q3" and r["Q_m"] > 0]
    med_mq_pre = float(np.median(pre)) if pre else None

    yoy_q, yoy_b = None, None
    if len(rows) >= 5:
        q_now, q_4 = rows[-1]["Q_m"], rows[-5]["Q_m"]
        if q_now > 0 and q_4 > 0:
            yoy_q = math.log(q_now / q_4)
        b_now, b_4 = rows[-1]["B_m"], rows[-5]["B_m"]
        if b_now and b_4 and b_now > 0 and b_4 > 0:
            yoy_b = math.log(b_now / b_4)

    waterfall_warning = None
    if yoy_q is not None and yoy_b is not None and (yoy_q - yoy_b) > 0.03:
        waterfall_warning = "Revenue YoY outpaces Implied Billings YoY by >3pp; deferred-revenue amortization may mask bookings slowdown."

    return {
        "ticker": ticker.upper(),
        "span": f"{rows[0]['cal_q']}..{rows[-1]['cal_q']}",
        "n_quarters": len(rows),
        "product_exposure_group": latest["product_exp"],
        "exit_status": latest["exit_status"],
        "latest_Q_m": round(latest["Q_m"], 2),
        "latest_M_m": round(latest["M_m"], 2),
        "latest_B_m": round(latest["B_m"], 2) if latest["B_m"] is not None else None,
        "latest_contract_liab_buffer_MQ": round(mq_latest, 4) if mq_latest is not None else None,
        "pre_2022_median_MQ_buffer": round(med_mq_pre, 4) if med_mq_pre is not None else None,
        "latest_yoy_revenue_d4ln": round(yoy_q, 4) if yoy_q is not None else None,
        "latest_yoy_billings_d4ln": round(yoy_b, 4) if yoy_b is not None else None,
        "waterfall_warning": waterfall_warning,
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
    ap.add_argument("--two-layer", action="store_true", help="Evaluate Theorem 3 budget-constrained two-layer spillover dichotomy")
    ap.add_argument("--g1", type=float, default=0.70)
    ap.add_argument("--g2", type=float, default=0.40)
    ap.add_argument("--c12", type=float, default=0.95)
    ap.add_argument("--c21", type=float, default=0.95)
    ap.add_argument("--eta", type=float, default=None, help="Displacement Poisson hazard rate (Theorem 1/2)")
    ap.add_argument("--theta-M", type=float, default=0.5, help="Retained installed-base fraction after shock")
    ap.add_argument("--theta-Q", type=float, default=0.5, help="Retained demand-flow fraction after shock")
    ap.add_argument("--billings-firm", help="Run Module A/B Implied Billings & M/Q buffer diagnostic on 82-firm SEC V5 panel")
    ap.add_argument("--json", action="store_true", help="Emit machine-readable JSON")
    args = ap.parse_args()

    out: Dict[str, Any] = {}

    if args.billings_firm:
        out["billings_waterfall"] = diagnose_billings_waterfall(args.billings_firm)

    if args.two_layer:
        out["two_layer_allocation"] = evaluate_two_layer_allocation(args.g1, args.g2, args.c12, args.c21)

    if args.eta is not None:
        out["haircut_resolvent"] = evaluate_haircut_resolvent(
            delta=args.delta if args.delta is not None else 0.26,
            mu0=args.mu0 if args.mu0 is not None else 0.40,
            kappa=args.kappa if args.kappa is not None else 1.15,
            gM=args.gM if args.gM is not None else 0.50,
            eta=args.eta,
            theta_M=args.theta_M,
            theta_Q=args.theta_Q,
        )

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
        if "two_layer_allocation" in out:
            t3 = out["two_layer_allocation"]
            print(f"[Theorem 3 Two-Layer] regime={t3['optimal_regime']} theta1*={t3['theta_1_star']} rho*={t3['optimal_spectral_radius_rho_star']} (s={t3['cross_spillover_s']})")
        if "haircut_resolvent" in out:
            hr = out["haircut_resolvent"]
            print(f"[Theorem 2 Haircut Resolvent] G0_eff={hr['G0_eff_haircut']} finite_pv={hr['resolvent_nonnegative_finite_pv']} G_sec(0)={hr['G_sec_free_zero_price']}")
        if "billings_waterfall" in out:
            bw = out["billings_waterfall"]
            print(f"[SEC V5 Billings Diagnostic] {bw['ticker']} ({bw['span']}, {bw['exit_status']}) M/Q_pre={bw['pre_2022_median_MQ_buffer']} YoY_Q={bw['latest_yoy_revenue_d4ln']} YoY_B={bw['latest_yoy_billings_d4ln']}")


if __name__ == "__main__":
    main()
