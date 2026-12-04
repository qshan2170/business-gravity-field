#!/usr/bin/env python3
"""Econometric validation of Business Gravity Field Theory on 12 audited SEC EDGAR firms.

Implements four pre-registered econometric tests on audited SEC XBRL data:
  1. Quarterly Seasonal AR(2) with Newey-West HAC (L=4) covariance and exact
     Fieller (1954) 95% confidence intervals on all 10 US GAAP consolidated
     filers plus continuous segment disclosures (AAPL_SERVICES, AMZN_AWS),
     including unit-root / Fieller existence guards ("No identifiable finite ceiling").
  2. Same-scale Level Nonlinear Least Squares (Linear vs. Exponential vs.
     Congested-Saturating Logistic) scored via small-sample AICc across all
     12 annual consolidated series (native GAAP currency) plus 2 segments.
  3. Exact permutation test strictly comparing Archetype I (7 firms) vs.
     Archetype II (3 firms), C(10,3) = 120 exact partitions, explicitly
     excluding Archetype III structural-break firms (INTC, CHGG).
  4. Andrews (1993) sup-Wald structural break test (15% trimming, HC1 robust
     Wald + wild bootstrap p-values) with Holm-Bonferroni correction on
     Archetype III firms (CHGG, INTC), alongside a mature Archetype II check (DBX).
"""

from __future__ import annotations

import csv
import itertools
import json
import math
from collections import defaultdict
from pathlib import Path
from typing import Any, Dict, List, Optional, Tuple

import numpy as np
from scipy import optimize, stats

HERE = Path(__file__).resolve().parent
DATA_DIR = HERE / "data"
ANN_CSV = DATA_DIR / "sec_10k_panel.csv"
QTR_CSV = DATA_DIR / "sec_10q_quarterly.csv"
OUT_JSON = DATA_DIR / "validation_summary.json"

ARCH_I = ["NVDA", "MSFT", "AAPL", "AMZN", "META", "TSM", "ASML"]
ARCH_II = ["ZM", "DBX", "ANSS"]
ARCH_III = ["INTC", "CHGG"]

# Andrews (1993, Econometrica 61(4), Table I) asymptotic critical values for p=2, pi_0=0.15
ANDREWS_CV_P2_TRIM15 = {"10%": 9.75, "5%": 11.79, "1%": 16.45}


def _load_grouped(path: Path) -> Dict[str, List[Dict[str, str]]]:
    groups: Dict[str, List[Dict[str, str]]] = defaultdict(list)
    with open(path, newline="", encoding="utf-8") as f:
        for row in csv.DictReader(f):
            groups[row["series_id"]].append(row)
    for k in groups:
        groups[k].sort(key=lambda r: r["period_end"])
    return groups


def _newey_west_cov(X: np.ndarray, resid: np.ndarray, max_lag: int = 4) -> np.ndarray:
    n, p = X.shape
    xtx_inv = np.linalg.inv(X.T @ X)
    scores = X * resid[:, None]
    omega = scores.T @ scores
    for lag in range(1, min(max_lag, n - 1) + 1):
        w = 1.0 - lag / (max_lag + 1.0)
        gamma_l = scores[lag:].T @ scores[:-lag]
        omega = omega + w * (gamma_l + gamma_l.T)
    scale = n / max(n - p, 1)
    return scale * (xtx_inv @ omega @ xtx_inv)


def fit_quarterly_ar2_fieller(rows: List[Dict[str, str]], hac_lag: int = 4) -> Dict[str, Any]:
    y_all = np.array([float(r["revenue_m"]) for r in rows], dtype=float)
    q_nums = np.array([int(r["cal_q"][-1]) for r in rows], dtype=int)
    n_raw = len(y_all)
    if n_raw < 12:
        raise ValueError(f"Insufficient quarterly points ({n_raw})")

    y = y_all[2:]
    y_l1 = y_all[1:-1]
    y_l2 = y_all[:-2]
    qs = q_nums[2:]
    # Centered seasonal dummies (zero mean over balanced cycle -> intercept = seasonal average)
    d2 = (qs == 2).astype(float) - 0.25
    d3 = (qs == 3).astype(float) - 0.25
    d4 = (qs == 4).astype(float) - 0.25

    X = np.column_stack([np.ones_like(y), y_l1, y_l2, d2, d3, d4])
    n, p = X.shape
    beta, _, _, _ = np.linalg.lstsq(X, y, rcond=None)
    resid = y - X @ beta
    V = _newey_west_cov(X, resid, max_lag=hac_lag)
    se = np.sqrt(np.diag(V))

    alpha0, phi1, phi2 = float(beta[0]), float(beta[1]), float(beta[2])
    persistence = phi1 + phi2
    d_hat = 1.0 - persistence
    # Companion polynomial z^2 - phi1 z - phi2 = 0
    roots = np.roots([1.0, -phi1, -phi2])
    max_root_mod = float(np.max(np.abs(roots)))

    # Variance of d = 1 - phi1 - phi2 and Cov(alpha0, d) = -Cov(alpha0, phi1+phi2)
    v_aa = float(V[0, 0])
    v_dd = float(V[1, 1] + V[2, 2] + 2.0 * V[1, 2])
    v_ad = float(-(V[0, 1] + V[0, 2]))
    se_d = math.sqrt(max(v_dd, 0.0))

    df = n - p
    t_crit = float(stats.t.ppf(0.975, df))
    A = d_hat ** 2 - (t_crit ** 2) * v_dd
    B = -2.0 * (alpha0 * d_hat - (t_crit ** 2) * v_ad)
    C = alpha0 ** 2 - (t_crit ** 2) * v_aa
    disc = B ** 2 - 4.0 * A * C

    guard_reason: Optional[str] = None
    if max_root_mod >= 1.0 or d_hat <= 0.0:
        guard_reason = "nonstationary_or_unit_root"
    elif alpha0 <= 0.0:
        guard_reason = "nonpositive_seasonal_drift"
    elif A <= 0.0 or disc < 0.0:
        guard_reason = "fieller_denominator_unbounded"

    last_ann = float(np.sum(y_all[-4:]))
    if guard_reason is None:
        r1 = (-B - math.sqrt(disc)) / (2.0 * A)
        r2 = (-B + math.sqrt(disc)) / (2.0 * A)
        ci_low_ann = round(4.0 * min(r1, r2), 2)
        ci_high_ann = round(4.0 * max(r1, r2), 2)
        ceiling_ann = round(4.0 * alpha0 / d_hat, 2)
        ceiling_status = "Identified finite ceiling"
        headroom_pct = round(100.0 * (ceiling_ann - last_ann) / max(last_ann, 1e-9), 2)
    else:
        ci_low_ann = None
        ci_high_ann = None
        ceiling_ann = None
        ceiling_status = "No identifiable finite ceiling"
        headroom_pct = None

    tss = float(np.sum((y - np.mean(y)) ** 2))
    rss = float(np.sum(resid ** 2))
    r2 = 1.0 - rss / tss if tss > 0 else 0.0

    return {
        "series_id": rows[0]["series_id"],
        "ticker": rows[0]["ticker"],
        "scope": rows[0]["series_scope"],
        "archetype": rows[0]["archetype"],
        "currency": rows[0]["currency"],
        "n_quarters_raw": n_raw,
        "n_eff": int(n),
        "span": f"{rows[0]['period_end']}..{rows[-1]['period_end']}",
        "latest_ttm_m": round(last_ann, 2),
        "alpha0_m": round(alpha0, 2),
        "alpha0_se_hac": round(float(se[0]), 2),
        "phi1": round(phi1, 4),
        "phi2": round(phi2, 4),
        "persistence_sum": round(persistence, 4),
        "one_minus_persistence": round(d_hat, 4),
        "d_se_hac": round(se_d, 4),
        "max_root_modulus": round(max_root_mod, 4),
        "r2": round(r2, 4),
        "ceiling_status": ceiling_status,
        "guard_reason": guard_reason,
        "ceiling_ann_m": ceiling_ann,
        "fieller_95_low_m": ci_low_ann,
        "fieller_95_high_m": ci_high_ann,
        "implied_headroom_pct": headroom_pct,
    }


def _aicc(rss: float, n: int, k: int) -> float:
    rss_c = max(rss, 1e-12)
    denom = max(n - k - 1, 1)
    return n * math.log(rss_c / n) + 2.0 * k + (2.0 * k * (k + 1.0)) / denom


def fit_annual_nls_models(rows: List[Dict[str, str]]) -> Dict[str, Any]:
    y = np.array([float(r["revenue_m"]) for r in rows], dtype=float)
    n = len(y)
    t = np.arange(n, dtype=float)
    y_max = float(np.max(y))
    y0 = max(float(y[0]), 1e-6)

    # 1. Linear (k=3: intercept, slope, sigma^2)
    c1, c0 = np.polyfit(t, y, 1)
    y_lin = c0 + c1 * t
    rss_lin = float(np.sum((y - y_lin) ** 2))
    aicc_lin = _aicc(rss_lin, n, 3)

    # 2. Exponential (k=3: a, r, sigma^2) via multi-start least_squares on identical level scale
    best_exp_rss = float("inf")
    best_exp_p = (y0, 0.1)
    r_init = math.log(max(y[-1], 1e-3) / y0) / max(n - 1, 1)
    for r0 in (r_init, 0.05, 0.15, -0.05):
        res = optimize.least_squares(
            lambda th: th[0] * np.exp(np.clip(th[1] * t, -20.0, 20.0)) - y,
            x0=[max(y0, 1e-3), r0],
            bounds=([1e-6, -1.0], [10.0 * y_max, 1.5]),
            max_nfev=2000,
        )
        rss_c = float(np.sum(res.fun ** 2))
        if rss_c < best_exp_rss:
            best_exp_rss = rss_c
            best_exp_p = (float(res.x[0]), float(res.x[1]))
    aicc_exp = _aicc(best_exp_rss, n, 3)

    # 3. Congested-Saturating Logistic (k=4: K, r, t_mid, sigma^2)
    best_log_rss = float("inf")
    best_log_p = (1.5 * y_max, 0.2, n * 0.5)
    for k_mult in (1.05, 1.3, 2.0, 4.0):
        for r0 in (0.15, 0.35, -0.15):
            for tm in (0.3 * n, 0.6 * n, 0.9 * n):
                res = optimize.least_squares(
                    lambda th: th[0] / (1.0 + np.exp(np.clip(-th[1] * (t - th[2]), -30.0, 30.0))) - y,
                    x0=[k_mult * y_max, r0, tm],
                    bounds=([0.5 * y_max, -2.0, -2.0 * n], [25.0 * y_max, 2.5, 4.0 * n]),
                    max_nfev=2500,
                )
                rss_c = float(np.sum(res.fun ** 2))
                if rss_c < best_log_rss:
                    best_log_rss = rss_c
                    best_log_p = (float(res.x[0]), float(res.x[1]), float(res.x[2]))
    aicc_log = _aicc(best_log_rss, n, 4)

    models = {"linear": aicc_lin, "exponential": aicc_exp, "logistic_congested": aicc_log}
    best_model = min(models, key=models.get)  # type: ignore[arg-type]

    # Trailing 4Y CAGR (dimensionless)
    span_yrs = min(4, n - 1)
    cagr_4y = ((float(y[-1]) / max(float(y[-1 - span_yrs]), 1e-9)) ** (1.0 / span_yrs) - 1.0) * 100.0
    last = rows[-1]
    op_m = float(last["op_margin_pct"]) if last["op_margin_pct"] != "" else None
    rd_p = float(last["rd_pct_rev"]) if last["rd_pct_rev"] != "" else None

    return {
        "series_id": rows[0]["series_id"],
        "ticker": rows[0]["ticker"],
        "company": rows[0]["company"],
        "archetype": rows[0]["archetype"],
        "scope": rows[0]["series_scope"],
        "currency": rows[0]["currency"],
        "n_years": n,
        "span": f"{rows[0]['fiscal_year']}..{rows[-1]['fiscal_year']}",
        "latest_rev_m": round(float(y[-1]), 2),
        "cagr_4y_pct": round(cagr_4y, 2),
        "latest_op_margin_pct": round(op_m, 2) if op_m is not None else None,
        "latest_rd_pct_rev": round(rd_p, 2) if rd_p is not None else None,
        "linear": {"rmse_m": round(math.sqrt(rss_lin / n), 2), "aicc": round(aicc_lin, 2)},
        "exponential": {"rmse_m": round(math.sqrt(best_exp_rss / n), 2), "aicc": round(aicc_exp, 2), "rate": round(best_exp_p[1], 4)},
        "logistic_congested": {
            "rmse_m": round(math.sqrt(best_log_rss / n), 2),
            "aicc": round(aicc_log, 2),
            "K_m": round(best_log_p[0], 2),
            "r": round(best_log_p[1], 4),
        },
        "best_aicc_model": best_model,
        "delta_aicc_logistic_vs_exp": round(aicc_log - aicc_exp, 2),
        "delta_aicc_logistic_vs_lin": round(aicc_log - aicc_lin, 2),
    }


def exact_perm_test(grp1: List[float], grp2: List[float]) -> Dict[str, Any]:
    """Exact permutation test across all C(n1+n2, n2) partitions."""
    combined = list(grp1) + list(grp2)
    n1, n2 = len(grp1), len(grp2)
    obs_diff = float(np.mean(grp1) - np.mean(grp2))
    all_idx = set(range(n1 + n2))
    diffs = []
    for sub2 in itertools.combinations(range(n1 + n2), n2):
        sub1 = all_idx - set(sub2)
        m1 = sum(combined[i] for i in sub1) / n1
        m2 = sum(combined[i] for i in sub2) / n2
        diffs.append(m1 - m2)
    n_perm = len(diffs)
    p_two = sum(1 for d in diffs if abs(d) >= abs(obs_diff) - 1e-12) / n_perm
    p_one = sum(1 for d in diffs if d >= obs_diff - 1e-12) / n_perm

    # Nonparametric Mann-Whitney U / rank-sum exact permutation across all 120 partitions
    ranks = stats.rankdata(combined)
    obs_u = float(sum(ranks[:n1]) - n1 * (n1 + 1) / 2.0)
    u_null = []
    for sub2 in itertools.combinations(range(n1 + n2), n2):
        sub1 = all_idx - set(sub2)
        u_null.append(float(sum(ranks[i] for i in sub1) - n1 * (n1 + 1) / 2.0))
    mu_u = n1 * n2 / 2.0
    p_u_one = sum(1 for u in u_null if u >= obs_u - 1e-12) / n_perm
    p_u_two = sum(1 for u in u_null if abs(u - mu_u) >= abs(obs_u - mu_u) - 1e-12) / n_perm

    return {
        "n1": n1, "n2": n2, "n_permutations": n_perm,
        "mean_arch_I": round(float(np.mean(grp1)), 2),
        "mean_arch_II": round(float(np.mean(grp2)), 2),
        "median_arch_I": round(float(np.median(grp1)), 2),
        "median_arch_II": round(float(np.median(grp2)), 2),
        "obs_diff": round(obs_diff, 2),
        "exact_p_one_sided": round(p_one, 4),
        "exact_p_two_sided": round(p_two, 4),
        "mann_whitney_u": round(obs_u, 2),
        "mw_exact_p_one_sided": round(p_u_one, 4),
        "mw_exact_p_two_sided": round(p_u_two, 4),
    }


def andrews_sup_wald_ar1(rows: List[Dict[str, str]], trim: float = 0.15, n_boot: int = 2000, seed: int = 20261204) -> Dict[str, Any]:
    """Andrews (1993) sup-Wald break test on seasonal AR(1) for persistence & intercept (q=2).

    Model: Q_t = alpha + phi Q_{t-1} + s2 D2 + s3 D3 + s4 D4 + delta_0 * 1[t >= tb]
                 + delta_1 * (Q_{t-1} * 1[t >= tb]) + eps_t
    Tests H0: delta_0 = delta_1 = 0 with HC1 covariance across trimmed candidate breaks.
    """
    y_all = np.array([float(r["revenue_m"]) for r in rows], dtype=float)
    qs_all = np.array([int(r["cal_q"][-1]) for r in rows], dtype=int)
    dates_all = [r["period_end"] for r in rows]

    y = y_all[1:]
    y_l1 = y_all[:-1]
    qs = qs_all[1:]
    dates = dates_all[1:]
    n = len(y)

    d2 = (qs == 2).astype(float) - 0.25
    d3 = (qs == 3).astype(float) - 0.25
    d4 = (qs == 4).astype(float) - 0.25
    X_base = np.column_stack([np.ones(n), y_l1, d2, d3, d4])

    t_min = max(6, int(math.ceil(trim * n)))
    t_max = min(n - 6, int(math.floor((1.0 - trim) * n)))

    def _compute_wald_curve(y_vec: np.ndarray) -> Tuple[float, int, List[Dict[str, Any]]]:
        curve = []
        sup_w = -1.0
        best_tb = t_min
        for tb in range(t_min, t_max + 1):
            ind = np.zeros(n)
            ind[tb:] = 1.0
            X = np.column_stack([X_base, ind, y_l1 * ind])
            k = X.shape[1]
            b, _, _, _ = np.linalg.lstsq(X, y_vec, rcond=None)
            u = y_vec - X @ b
            # HC1 sandwich variance
            xtx_inv = np.linalg.inv(X.T @ X)
            meat = X.T @ ((u ** 2)[:, None] * X)
            V = (n / max(n - k, 1)) * (xtx_inv @ meat @ xtx_inv)
            b_sub = b[-2:]
            V_sub = V[-2:, -2:]
            w = float(b_sub.T @ np.linalg.solve(V_sub, b_sub))
            curve.append({"idx": int(tb), "period_end": dates[tb], "wald": round(w, 3)})
            if w > sup_w:
                sup_w = w
                best_tb = tb
        return sup_w, best_tb, curve

    sup_w, best_tb, curve = _compute_wald_curve(y)

    # Pre-break vs post-break seasonal AR(1) summary
    pre_y, pre_l1 = y[:best_tb], y_l1[:best_tb]
    post_y, post_l1 = y[best_tb:], y_l1[best_tb:]
    b_pre = np.linalg.lstsq(X_base[:best_tb], pre_y, rcond=None)[0]
    b_post = np.linalg.lstsq(X_base[best_tb:], post_y, rcond=None)[0]

    # Fixed-seed Rademacher wild bootstrap under H0
    rng = np.random.default_rng(seed)
    b0 = np.linalg.lstsq(X_base, y, rcond=None)[0]
    yhat0 = X_base @ b0
    u0 = y - yhat0
    exceed = 0
    X_cands = []
    for tb in range(t_min, t_max + 1):
        ind = np.zeros(n); ind[tb:] = 1.0
        X = np.column_stack([X_base, ind, y_l1 * ind])
        X_cands.append((X, np.linalg.inv(X.T @ X)))
    k_tot = X_base.shape[1] + 2
    scale_hc1 = n / max(n - k_tot, 1)

    for _ in range(n_boot):
        signs = rng.choice([-1.0, 1.0], size=n)
        yb = yhat0 + u0 * signs
        max_wb = 0.0
        for X, xtx_inv in X_cands:
            bb = xtx_inv @ (X.T @ yb)
            ub = yb - X @ bb
            V = scale_hc1 * (xtx_inv @ (X.T @ ((ub ** 2)[:, None] * X)) @ xtx_inv)
            b_sub = bb[-2:]
            wb = float(b_sub.T @ np.linalg.solve(V[-2:, -2:], b_sub))
            if wb > max_wb:
                max_wb = wb
        if max_wb >= sup_w:
            exceed += 1
    p_boot = (exceed + 1.0) / (n_boot + 1.0)

    return {
        "series_id": rows[0]["series_id"],
        "n_eff": int(n),
        "trim": trim,
        "sup_wald": round(sup_w, 3),
        "break_date": dates[best_tb],
        "andrews_cv_q2_15pct": ANDREWS_CV_P2_TRIM15,
        "exceeds_1pct_asymptotic": bool(sup_w > ANDREWS_CV_P2_TRIM15["1%"]),
        "wild_bootstrap_p": round(p_boot, 4),
        "n_boot": n_boot,
        "pre_break_phi": round(float(b_pre[1]), 4),
        "post_break_phi": round(float(b_post[1]), 4),
        "wald_profile": curve,
    }


def main() -> None:
    ann = _load_grouped(ANN_CSV)
    qtr = _load_grouped(QTR_CSV)

    # 1. Quarterly Seasonal AR(2) + Fieller
    q_order = [
        "NVDA", "MSFT", "AAPL", "AAPL_SERVICES", "AMZN", "AMZN_AWS",
        "META", "INTC", "ZM", "DBX", "CHGG", "ANSS",
    ]
    ar2_results = [fit_quarterly_ar2_fieller(qtr[sid]) for sid in q_order]

    # 2. Same-scale Annual Level NLS + AICc (all 12 firms + 2 segments)
    a_order = [
        "NVDA", "MSFT", "AAPL", "AAPL_SERVICES", "AMZN", "AMZN_AWS",
        "META", "TSM", "ASML", "INTC", "ZM", "DBX", "CHGG", "ANSS",
    ]
    nls_results = [fit_annual_nls_models(ann[sid]) for sid in a_order]
    nls_map = {r["series_id"]: r for r in nls_results}

    # 3. Exact Permutation Test strictly Archetype I (7) vs Archetype II (3)
    cagr_I = [nls_map[t]["cagr_4y_pct"] for t in ARCH_I]
    cagr_II = [nls_map[t]["cagr_4y_pct"] for t in ARCH_II]
    op_I = [nls_map[t]["latest_op_margin_pct"] for t in ARCH_I]
    op_II = [nls_map[t]["latest_op_margin_pct"] for t in ARCH_II]
    perm_tests = {
        "note": "Exact C(10,3)=120 enumeration strictly comparing Archetype I (7 firms) vs Archetype II (3 firms); Archetype III (INTC, CHGG) explicitly excluded.",
        "archetype_I": ARCH_I,
        "archetype_II": ARCH_II,
        "excluded_archetype_III": ARCH_III,
        "trailing_4y_cagr_pct": exact_perm_test(cagr_I, cagr_II),
        "latest_op_margin_pct": exact_perm_test(op_I, op_II),
    }

    # 4. Andrews sup-Wald structural break tests on Archetype III (CHGG, INTC) + Holm-Bonferroni (m=2)
    raw_breaks = [andrews_sup_wald_ar1(qtr["CHGG"]), andrews_sup_wald_ar1(qtr["INTC"])]
    # Holm-Bonferroni adjustment for primary family m=2
    sorted_idx = sorted(range(len(raw_breaks)), key=lambda i: raw_breaks[i]["wild_bootstrap_p"])
    m = len(raw_breaks)
    running_max = 0.0
    for rank, idx in enumerate(sorted_idx):
        p_adj = min(1.0, (m - rank) * raw_breaks[idx]["wild_bootstrap_p"])
        running_max = max(running_max, p_adj)
        raw_breaks[idx]["holm_bonferroni_p"] = round(running_max, 4)

    # Mature Archetype II check (DBX) kept separate so family hypothesis m=2 for Archetype III is clean
    dbx_check = andrews_sup_wald_ar1(qtr["DBX"])

    summary = {
        "metadata": {
            "source": "SEC EDGAR XBRL companyfacts + 10-K/10-Q/20-F schedules",
            "n_consolidated_firms": 12,
            "n_continuous_segments": 2,
            "quarterly_hac_lag": 4,
            "bootstrap_draws": 2000,
        },
        "quarterly_ar2_fieller": ar2_results,
        "annual_nls_aicc": nls_results,
        "exact_permutation_I_vs_II": perm_tests,
        "andrews_structural_breaks": {
            "archetype_III_family_holm": raw_breaks,
            "mature_congested_benchmark": dbx_check,
        },
    }

    text = json.dumps(summary, indent=2)
    assert "NaN" not in text and "Infinity" not in text, "NaN or Infinity detected in validation JSON"
    OUT_JSON.write_text(text + "\n", encoding="utf-8")

    print("=== QUARTERLY SEASONAL AR(2) + FIELLER (1954) 95% CI ===")
    for r in ar2_results:
        ci = f"[{r['fieller_95_low_m']}, {r['fieller_95_high_m']}]" if r["ceiling_ann_m"] is not None else r["guard_reason"]
        print(f"  {r['series_id']:14s} | n={r['n_eff']:2d} | phi1+phi2={r['persistence_sum']:.4f} | max|r|={r['max_root_modulus']:.4f} | TTM={r['latest_ttm_m']:9.1f} | Ceiling={str(r['ceiling_ann_m']):>10s} | {ci}")
    print("\n=== ANNUAL SAME-SCALE NLS + AICc ===")
    for r in nls_results:
        print(f"  {r['series_id']:14s} ({r['currency']}) | CAGR4={r['cagr_4y_pct']:6.2f}% | OpM={str(r['latest_op_margin_pct']):>6s}% | best={r['best_aicc_model']:18s} | dAICc(Log-Exp)={r['delta_aicc_logistic_vs_exp']:6.2f}")
    print("\n=== PERMUTATION (ARCH I n=7 vs ARCH II n=3, C(10,3)=120) ===")
    print("  4Y CAGR:", perm_tests["trailing_4y_cagr_pct"])
    print("  OpMargin:", perm_tests["latest_op_margin_pct"])
    print("\n=== ANDREWS (1993) SUP-WALD + HOLM-BONFERRONI ===")
    for b in raw_breaks:
        print(f"  {b['series_id']:6s}: supW={b['sup_wald']:7.2f} at {b['break_date']} | boot_p={b['wild_bootstrap_p']:.4f} | holm_p={b['holm_bonferroni_p']:.4f} | phi: {b['pre_break_phi']} -> {b['post_break_phi']}")
    print(f"  {dbx_check['series_id']:6s} (benchmark): supW={dbx_check['sup_wald']:7.2f} at {dbx_check['break_date']} | boot_p={dbx_check['wild_bootstrap_p']:.4f}")


if __name__ == "__main__":
    main()
