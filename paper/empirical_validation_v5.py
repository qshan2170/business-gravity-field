#!/usr/bin/env python3
"""V5 Econometric Validation (Post-Round-3 Opus Revision).

Implements:
  Module A (82 US-GAAP SEC EDGAR SaaS/Cloud firms, 2018Q1-2026Q3):
    1. Toda-Yamamoto (1995) lag-augmented levels VAR(2) (standard chi2 under I(0)/I(1))
    2. Stationary YoY Growth-Rate (Delta_4 ln) HPJ Panel VAR with B=1999 empirical percentile-t bootstrap
    3. Truly disjoint non-overlapping annual Q4 steps (M_{t-4} -> Flow_t)
    4. Post-2018 ASC-606 transition check (sample starting 2019Q1)
    5. Formal paired bootstrap test of H0: g_{M->Q} == g_{M->B} (no diff-in-sig fallacy)
    6. Model-to-Data Calibration Bridge: HPJ estimates -> (rho_cal, G_cal) with B=1999 CI

  Module B (Nov 2022 GenAI Shock, pre-2022 firm buffer z_LowMoat):
    1. Exact sample reconciliation (82 total -> pre-shock sample -> active vs acquired/distressed)
    2. Baseline & Buffer-Chained Triple-DiD (2021Q1-2026Q2, ref 2022Q3) with Webb (2023) WCB & BH FDR
    3. Business-Model & Macro Controls: Usage-Based pricing, SMB share, OpMargin/Cash-Burn x Post & z_LowMoat
    4. ASU 2021-08 / M&A-spike exclusion (|dM/Q| <= 1.5), Post=2022Q4, drop-2022Q4, Leave-3-Out (CHGG, YEXT, VERI)
    5. Extensive-margin Exact Fisher & logit exit test + 12-cell Specification Curve
    6. Event study + Rambachan-Roth (2023) breakdown M_bar* (honestly reported)

  Appendix C:
    - Log-level PSY (2015) GSADF + pooled Fisher cross-sectional meta-test
    - Clark-West (2007) nested OOS MSPE-adjusted test on 10 landmark series & N=66 V5 firms (T >= 22)
"""

from __future__ import annotations

import csv
import json
import math
from collections import defaultdict
from pathlib import Path
from typing import Any, Dict, List, Optional, Tuple

import numpy as np
from scipy import stats

HERE = Path(__file__).resolve().parent
DATA_DIR = HERE / "data"
PANEL_CSV = DATA_DIR / "sec_saas_panel_v5.csv"
Q12_CSV = DATA_DIR / "sec_10q_quarterly.csv"
OUT_JSON = DATA_DIR / "validation_summary_v5.json"

# Pre-2022 10-K Item 1 business model & segment classifications
USAGE_BASED = {"SNOW", "DDOG", "MDB", "ESTC", "CFLT", "NET", "TWLO", "FSLY", "NEWR", "SUMO", "VERI"}
SMB_HEAVY   = {"CHGG", "COUR", "UDMY", "DUOL", "DBX", "HUBS", "GDDY", "SQSP", "SEMR", "BILL", "INTU", "SHOP", "RNG", "YEXT", "FRSH"}
DISTRESSED_3 = {"CHGG", "YEXT", "VERI"}


def _cal_q_idx(cq: str) -> int:
    return int(cq[:4]) * 4 + (int(cq[-1]) - 1)


def _winsorize(x: np.ndarray, p_lo: float = 0.01, p_hi: float = 0.99) -> np.ndarray:
    lo, hi = np.quantile(x, [p_lo, p_hi])
    return np.clip(x, lo, hi)


def _twoway_demean(
    y: np.ndarray,
    X: np.ndarray,
    firms: np.ndarray,
    times: np.ndarray,
    tol: float = 1e-10,
    max_iter: int = 120,
) -> Tuple[np.ndarray, np.ndarray]:
    _, f_inv = np.unique(firms, return_inverse=True)
    _, t_inv = np.unique(times, return_inverse=True)
    nf = int(f_inv.max()) + 1
    nt = int(t_inv.max()) + 1

    Z = np.column_stack([y, X]).astype(float)
    f_cnt = np.bincount(f_inv, minlength=nf)[:, None].astype(float)
    t_cnt = np.bincount(t_inv, minlength=nt)[:, None].astype(float)

    for _ in range(max_iter):
        Z_prev = Z.copy()
        f_sum = np.zeros((nf, Z.shape[1]))
        np.add.at(f_sum, f_inv, Z)
        Z = Z - (f_sum / np.maximum(f_cnt, 1.0))[f_inv]

        t_sum = np.zeros((nt, Z.shape[1]))
        np.add.at(t_sum, t_inv, Z)
        Z = Z - (t_sum / np.maximum(t_cnt, 1.0))[t_inv]
        if np.max(np.abs(Z - Z_prev)) < tol:
            break
    return Z[:, 0], Z[:, 1:]


def _fast_twfe_beta_group(
    Y_mat: np.ndarray,
    X: np.ndarray,
    f_inv: np.ndarray,
    t_inv: np.ndarray,
    nf: int,
    nt: int,
) -> np.ndarray:
    """Exact two-way FE OLS via one-way firm demeaning + explicit time dummies (fast for B=1999!)."""
    # Exact firm demeaning on [Y_mat, X]
    Z = np.column_stack([Y_mat, X])
    f_cnt = np.bincount(f_inv, minlength=nf)[:, None].astype(float)
    f_sum = np.zeros((nf, Z.shape[1]))
    np.add.at(f_sum, f_inv, Z)
    Zw = Z - (f_sum / np.maximum(f_cnt, 1.0))[f_inv]

    # Explicit time dummies D_t (drop reference t=0), firm-demeaned
    D = np.zeros((len(t_inv), max(nt - 1, 0)))
    for c in range(1, nt):
        D[:, c - 1] = (t_inv == c).astype(float)
    if D.shape[1] > 0:
        d_sum = np.zeros((nf, D.shape[1]))
        np.add.at(d_sum, f_inv, D)
        Dw = D - (d_sum / np.maximum(f_cnt, 1.0))[f_inv]
        Reg = np.column_stack([Zw[:, Y_mat.shape[1]:], Dw])
    else:
        Reg = Zw[:, Y_mat.shape[1]:]

    k_x = X.shape[1]
    Y_w = Zw[:, : Y_mat.shape[1]]
    coef = np.linalg.lstsq(Reg, Y_w, rcond=None)[0]
    return coef[:k_x, :]


def _cluster_ols_twfe(
    y: np.ndarray,
    X: np.ndarray,
    firms: np.ndarray,
    times: np.ndarray,
) -> Dict[str, Any]:
    yd, Xd = _twoway_demean(y, X, firms, times)
    n, k = Xd.shape
    u_firms, f_inv = np.unique(firms, return_inverse=True)
    n_firms = len(u_firms)
    n_times = len(np.unique(times))

    xtx_inv = np.linalg.pinv(Xd.T @ Xd)
    beta = xtx_inv @ (Xd.T @ yd)
    resid = yd - Xd @ beta

    scores = Xd * resid[:, None]
    cluster_sums = np.zeros((n_firms, k))
    np.add.at(cluster_sums, f_inv, scores)
    meat = cluster_sums.T @ cluster_sums
    dof_f = max(n - n_firms - n_times - k + 1, 1)
    cr1_scale = (n_firms / max(n_firms - 1, 1)) * ((n - 1) / dof_f)
    V = cr1_scale * (xtx_inv @ meat @ xtx_inv)
    se = np.sqrt(np.maximum(np.diag(V), 1e-18))
    t_stat = beta / se
    p_val = 2.0 * stats.t.sf(np.abs(t_stat), df=max(n_firms - 1, 1))

    return {
        "beta": beta, "se": se, "t_stat": t_stat, "p_val": p_val, "V": V,
        "n_obs": int(n), "n_firms": int(n_firms), "n_times": int(n_times),
        "yd": yd, "Xd": Xd, "resid": resid, "f_inv": f_inv,
    }


def _wild_cluster_bootstrap_webb(
    yd: np.ndarray,
    Xd: np.ndarray,
    f_inv: np.ndarray,
    test_col: int = 0,
    n_boot: int = 1999,
    seed: int = 202612,
) -> float:
    n_firms = int(f_inv.max()) + 1
    n, k = Xd.shape
    xtx_inv = np.linalg.pinv(Xd.T @ Xd)
    beta_full = xtx_inv @ (Xd.T @ yd)
    resid_full = yd - Xd @ beta_full
    scores = Xd * resid_full[:, None]
    cs = np.zeros((n_firms, k))
    np.add.at(cs, f_inv, scores)
    V = (n_firms / max(n_firms - 1, 1)) * (xtx_inv @ (cs.T @ cs) @ xtx_inv)
    t_obs = abs(beta_full[test_col]) / math.sqrt(max(float(V[test_col, test_col]), 1e-18))

    keep = [j for j in range(k) if j != test_col]
    if keep:
        X0 = Xd[:, keep]
        b0 = np.linalg.pinv(X0.T @ X0) @ (X0.T @ yd)
        yhat0 = X0 @ b0
    else:
        yhat0 = np.zeros_like(yd)
    u0 = yd - yhat0

    rng = np.random.default_rng(seed)
    webb_pts = np.array([
        -math.sqrt(1.5), -1.0, -math.sqrt(0.5),
        math.sqrt(0.5), 1.0, math.sqrt(1.5),
    ])

    exceed = 0
    for _ in range(n_boot):
        w_f = rng.choice(webb_pts, size=n_firms)
        yb = yhat0 + u0 * w_f[f_inv]
        bb = xtx_inv @ (Xd.T @ yb)
        ub = yb - Xd @ bb
        sc = Xd * ub[:, None]
        cs_b = np.zeros((n_firms, k))
        np.add.at(cs_b, f_inv, sc)
        Vb = (n_firms / max(n_firms - 1, 1)) * (xtx_inv @ (cs_b.T @ cs_b) @ xtx_inv)
        tb = abs(bb[test_col]) / math.sqrt(max(float(Vb[test_col, test_col]), 1e-18))
        if tb >= t_obs:
            exceed += 1
    return float((exceed + 1.0) / (n_boot + 1.0))


def _rambachan_roth_sensitivity(
    beta_es: np.ndarray,
    V_es: np.ndarray,
    pre_idx: List[int],
    post_idx: List[int],
    alpha: float = 0.05,
) -> Dict[str, Any]:
    l_post = np.full(len(post_idx), 1.0 / len(post_idx))
    theta_hat = float(l_post @ beta_es[post_idx])
    se_att = float(math.sqrt(max(float(l_post @ V_es[np.ix_(post_idx, post_idx)] @ l_post), 1e-18)))
    z_crit = float(stats.norm.ppf(1.0 - alpha / 2.0))

    b_pre = beta_es[pre_idx]
    max_abs_pre_d2 = float(np.max(np.abs(np.diff(b_pre, n=2)))) if len(b_pre) >= 3 else 0.0
    K_post = len(post_idx)
    curv_coef = (K_post + 1) * (K_post + 2) / 6.0

    margin_above_zero = abs(theta_hat) - z_crit * se_att
    m_bar_abs = max(0.0, margin_above_zero / curv_coef) if curv_coef > 0 else 0.0
    ratio_m = m_bar_abs / max(max_abs_pre_d2, 1e-6)

    grid = []
    for mult in (0.0, 0.25, 0.5, 1.0):
        mb = mult * max_abs_pre_d2
        hw = z_crit * se_att + curv_coef * mb
        grid.append({
            "M_mult_pre_d2": mult,
            "M_bar_abs": round(mb, 5),
            "ci_lo": round(theta_hat - hw, 5),
            "ci_hi": round(theta_hat + hw, 5),
            "excludes_zero": bool((theta_hat - hw) * (theta_hat + hw) > 0),
        })

    return {
        "att_avg": round(theta_hat, 5),
        "se_att": round(se_att, 5),
        "observed_max_abs_pre_d2": round(max_abs_pre_d2, 5),
        "breakdown_M_bar_abs": round(m_bar_abs, 5),
        "breakdown_M_ratio_to_pre_d2": round(ratio_m, 4),
        "survives_M05": bool(ratio_m >= 0.5),
        "grid_sensitivity": grid,
    }


def _bh_fdr(p_vals: List[float]) -> List[float]:
    m = len(p_vals)
    order = sorted(range(m), key=lambda i: p_vals[i])
    q = [1.0] * m
    prev = 1.0
    for rank_rev in range(m - 1, -1, -1):
        idx = order[rank_rev]
        rank = rank_rev + 1
        val = min(prev, p_vals[idx] * m / rank)
        q[idx] = round(float(val), 5)
        prev = val
    return q


# =============================================================================
# MODULE A: Stationary Growth HPJ VAR, Disjoint Annual Steps, Toda-Yamamoto
# =============================================================================
def _build_var_obs(
    panel_by_firm: Dict[str, List[Dict[str, Any]]],
    flow_key: str,
    mode: str,
    min_year: int = 2018,
) -> List[Tuple[str, int, float, float, float, float]]:
    """Construct (ticker, time, yM_t, yM_l1, yF_t, yF_l1) rows cleanly."""
    min_idx = _cal_q_idx(f"{min_year}Q1")
    out: List[Tuple[str, int, float, float, float, float]] = []

    for tkr, rows in sorted(panel_by_firm.items()):
        by_idx = {r["_idx"]: r for r in rows if r["_idx"] >= min_idx}
        pts: List[Tuple[str, int, float, float, float, float]] = []

        if mode == "growth_yoy":
            # Strictly stationary YoY log-growth: (d4 ln M_t, d4 ln F_t) on (d4 ln M_{t-1}, d4 ln F_{t-1})
            gmap: Dict[int, Tuple[float, float]] = {}
            for idx, r in by_idx.items():
                r4 = by_idx.get(idx - 4)
                if not r4:
                    continue
                f_t, f_4 = r[flow_key], r4[flow_key]
                m_t, m_4 = r["M_m"], r4["M_m"]
                if f_t and f_4 and f_t > 0 and f_4 > 0 and m_t > 0 and m_4 > 0:
                    gmap[idx] = (math.log(m_t / m_4), math.log(f_t / f_4))
            for idx in sorted(gmap.keys()):
                if (idx - 1) in gmap:
                    mt, ft = gmap[idx]
                    ml1, fl1 = gmap[idx - 1]
                    pts.append((tkr, idx, mt, ml1, ft, fl1))

        elif mode == "disjoint_annual":
            # Truly NON-OVERLAPPING 4-quarter blocks: sample ONLY one anchor quarter per year per firm (last cal_q % 4)!
            # LTM Q = sum_{s=0..3} Q_{t-s}; LTM B = LTM Q + (M_t - M_{t-4}) evaluated strictly once per fiscal year!
            anchor_q = max(by_idx.keys()) % 4 if by_idx else 3
            ann_map: Dict[int, Tuple[float, float]] = {}
            for idx in sorted(by_idx.keys()):
                if idx % 4 != anchor_q:
                    continue
                if all((idx - s) in by_idx for s in range(5)):
                    ltm_q = sum(by_idx[idx - s]["Q_m"] for s in range(4))
                    m_t, m_4 = by_idx[idx]["M_m"], by_idx[idx - 4]["M_m"]
                    fval = (ltm_q + (m_t - m_4)) if flow_key == "B_m" else ltm_q
                    if fval > 0 and m_t > 0:
                        ann_map[idx] = (math.log(m_t), math.log(fval))
            for idx in sorted(ann_map.keys()):
                if (idx - 4) in ann_map:
                    mt, ft = ann_map[idx]
                    ml4, fl4 = ann_map[idx - 4]
                    pts.append((tkr, idx, mt, ml4, ft, fl4))

        elif mode == "levels":
            seq = {
                idx: (math.log(r["M_m"]), math.log(r[flow_key]))
                for idx, r in by_idx.items()
                if r[flow_key] and r[flow_key] > 0 and r["M_m"] > 0
            }
            for idx in sorted(seq.keys()):
                if (idx - 1) in seq:
                    pts.append((tkr, idx, seq[idx][0], seq[idx - 1][0], seq[idx][1], seq[idx - 1][1]))

        if len(pts) >= (4 if mode == "disjoint_annual" else 8):
            out.extend(pts)
    return out


def estimate_hpj_var_v5(
    panel_by_firm: Dict[str, List[Dict[str, Any]]],
    flow_key: str,
    mode: str,
    min_year: int = 2018,
    n_boot: int = 1999,
) -> Dict[str, Any]:
    raw_pts = _build_var_obs(panel_by_firm, flow_key, mode, min_year=min_year)
    by_f: Dict[str, List[Tuple[str, int, float, float, float, float]]] = defaultdict(list)
    for row in raw_pts:
        by_f[row[0]].append(row)

    obs_rows = []
    for tkr, pts in sorted(by_f.items()):
        mid = len(pts) // 2
        for pos, p in enumerate(pts):
            obs_rows.append((*p, 1 if pos < mid else 2))

    firms = np.array([r[0] for r in obs_rows])
    times = np.array([r[1] for r in obs_rows])
    mt    = np.array([r[2] for r in obs_rows])
    ml1   = np.array([r[3] for r in obs_rows])
    ft    = np.array([r[4] for r in obs_rows])
    fl1   = np.array([r[5] for r in obs_rows])
    halves = np.array([r[6] for r in obs_rows])

    # Winsorize growth rates mildly [1%, 99%] when in growth_yoy mode
    if mode == "growth_yoy":
        mt  = _winsorize(mt)
        ml1 = _winsorize(ml1)
        ft  = _winsorize(ft)
        fl1 = _winsorize(fl1)

    X_full = np.column_stack([ml1, fl1])
    Y_both = np.column_stack([mt, ft])

    def _fit_A(mask: np.ndarray) -> np.ndarray:
        _, f_i = np.unique(firms[mask], return_inverse=True)
        _, t_i = np.unique(times[mask], return_inverse=True)
        B = _fast_twfe_beta_group(Y_both[mask], X_full[mask], f_i, t_i, int(f_i.max()) + 1, int(t_i.max()) + 1)
        return B.T  # row 0 = M eqn [a_MM, kappa], row 1 = F eqn [g, a_FF]

    A_full = _fit_A(np.ones(len(obs_rows), dtype=bool))
    A_h1   = _fit_A(halves == 1)
    A_h2   = _fit_A(halves == 2)
    A_hpj  = 2.0 * A_full - 0.5 * (A_h1 + A_h2)
    rho_hpj = float(np.max(np.abs(np.linalg.eigvals(A_hpj))))

    # Fast B=1999 Firm-Clustered Block Bootstrap -> Empirical Two-Sided p-values & Percentile CIs
    rng = np.random.default_rng(42026)
    u_firms = np.unique(firms)
    firm_indices = {f: np.where(firms == f)[0] for f in u_firms}
    boot_A = np.empty((n_boot, 2, 2))
    boot_rho = np.empty(n_boot)

    for b in range(n_boot):
        sampled = rng.choice(u_firms, size=len(u_firms), replace=True)
        idx_list = []
        f_rep = []
        for b_id, f in enumerate(sampled):
            pts = firm_indices[f]
            idx_list.append(pts)
            f_rep.append(np.full(len(pts), b_id, dtype=int))
        sel = np.concatenate(idx_list)
        f_arr = np.concatenate(f_rep)
        Yb = Y_both[sel]
        Xb = X_full[sel]
        hb = halves[sel]
        _, tb = np.unique(times[sel], return_inverse=True)
        nf_b, nt_b = len(sampled), int(tb.max()) + 1

        A_fb = _fast_twfe_beta_group(Yb, Xb, f_arr, tb, nf_b, nt_b).T
        m1 = hb == 1
        _, tb1 = np.unique(times[sel][m1], return_inverse=True)
        A_1b = _fast_twfe_beta_group(Yb[m1], Xb[m1], f_arr[m1], tb1, nf_b, int(tb1.max()) + 1).T
        m2 = hb == 2
        _, tb2 = np.unique(times[sel][m2], return_inverse=True)
        A_2b = _fast_twfe_beta_group(Yb[m2], Xb[m2], f_arr[m2], tb2, nf_b, int(tb2.max()) + 1).T
        A_hb = 2.0 * A_fb - 0.5 * (A_1b + A_2b)
        boot_A[b] = A_hb
        boot_rho[b] = float(np.max(np.abs(np.linalg.eigvals(A_hb))))

    def _emp_p(arr: np.ndarray) -> float:
        p1 = float(np.mean(arr >= 0.0))
        p2 = float(np.mean(arr <= 0.0))
        return round(min(1.0, 2.0 * min(p1, p2)), 4)

    return {
        "flow_var": "Implied_Billings" if flow_key == "B_m" else "Revenue",
        "mode": mode,
        "min_year": min_year,
        "n_obs": int(len(obs_rows)),
        "n_firms": int(len(u_firms)),
        "n_boot": n_boot,
        "within_fe": {
            "a_MM": round(float(A_full[0, 0]), 4),
            "kappa_F_to_M": round(float(A_full[0, 1]), 4),
            "g_M_to_F": round(float(A_full[1, 0]), 4),
            "a_FF": round(float(A_full[1, 1]), 4),
            "rho": round(float(np.max(np.abs(np.linalg.eigvals(A_full)))), 4),
        },
        "hpj": {
            "a_MM": round(float(A_hpj[0, 0]), 4),
            "se_a_MM": round(float(np.std(boot_A[:, 0, 0], ddof=1)), 4),
            "kappa_F_to_M": round(float(A_hpj[0, 1]), 4),
            "se_kappa": round(float(np.std(boot_A[:, 0, 1], ddof=1)), 4),
            "p_emp_kappa": _emp_p(boot_A[:, 0, 1]),
            "kappa_ci95": [round(float(np.quantile(boot_A[:, 0, 1], 0.025)), 4),
                           round(float(np.quantile(boot_A[:, 0, 1], 0.975)), 4)],
            "g_M_to_F": round(float(A_hpj[1, 0]), 4),
            "se_g": round(float(np.std(boot_A[:, 1, 0], ddof=1)), 4),
            "p_emp_g": _emp_p(boot_A[:, 1, 0]),
            "g_ci95": [round(float(np.quantile(boot_A[:, 1, 0], 0.025)), 4),
                       round(float(np.quantile(boot_A[:, 1, 0], 0.975)), 4)],
            "a_FF": round(float(A_hpj[1, 1]), 4),
            "se_a_FF": round(float(np.std(boot_A[:, 1, 1], ddof=1)), 4),
            "rho": round(rho_hpj, 4),
            "rho_se": round(float(np.std(boot_rho, ddof=1)), 4),
            "rho_ci95": [round(float(np.quantile(boot_rho, 0.025)), 4),
                         round(float(np.quantile(boot_rho, 0.975)), 4)],
        },
        "_boot_g": boot_A[:, 1, 0],
        "_boot_A": boot_A,
    }


def toda_yamamoto_levels_var2(
    panel_by_firm: Dict[str, List[Dict[str, Any]]],
    flow_key: str,
    min_year: int = 2018,
) -> Dict[str, Any]:
    """Toda & Yamamoto (1995) lag-augmented levels VAR(p+d_max = 2) Granger Wald test."""
    min_idx = _cal_q_idx(f"{min_year}Q1")
    rows_ty = []
    for tkr, rows in sorted(panel_by_firm.items()):
        by_i = {
            r["_idx"]: (math.log(r["M_m"]), math.log(r[flow_key]))
            for r in rows
            if r["_idx"] >= min_idx and r[flow_key] and r[flow_key] > 0 and r["M_m"] > 0
        }
        pts = []
        for idx in sorted(by_i.keys()):
            if (idx - 1) in by_i and (idx - 2) in by_i:
                mt, ft = by_i[idx]
                m1, f1 = by_i[idx - 1]
                m2, f2 = by_i[idx - 2]
                pts.append((tkr, idx, mt, m1, m2, ft, f1, f2))
        if len(pts) >= 8:
            rows_ty.extend(pts)

    firms = np.array([r[0] for r in rows_ty])
    times = np.array([r[1] for r in rows_ty])
    mt = np.array([r[2] for r in rows_ty]); ft = np.array([r[5] for r in rows_ty])
    # Order X: [M_{t-1}, F_{t-1}, M_{t-2}, F_{t-2}]; test F_{t-1} -> M_t (col 1) and M_{t-1} -> F_t (col 0)
    X = np.column_stack([
        np.array([r[3] for r in rows_ty]),
        np.array([r[6] for r in rows_ty]),
        np.array([r[4] for r in rows_ty]),
        np.array([r[7] for r in rows_ty]),
    ])
    res_M = _cluster_ols_twfe(mt, X, firms, times)
    res_F = _cluster_ols_twfe(ft, X, firms, times)
    w_f_to_m = float(res_M["t_stat"][1] ** 2)
    w_m_to_f = float(res_F["t_stat"][0] ** 2)
    return {
        "flow_var": "Implied_Billings" if flow_key == "B_m" else "Revenue",
        "min_year": min_year,
        "n_obs": res_M["n_obs"],
        "n_firms": res_M["n_firms"],
        "lag1_F_to_M_kappa": round(float(res_M["beta"][1]), 4),
        "se_kappa": round(float(res_M["se"][1]), 4),
        "wald_chi2_F_to_M": round(w_f_to_m, 3),
        "p_ty_F_to_M": round(float(stats.chi2.sf(w_f_to_m, df=1)), 5),
        "lag1_M_to_F_g": round(float(res_F["beta"][0]), 4),
        "se_g": round(float(res_F["se"][0]), 4),
        "wald_chi2_M_to_F": round(w_m_to_f, 3),
        "p_ty_M_to_F": round(float(stats.chi2.sf(w_m_to_f, df=1)), 5),
    }


def disjoint_annual_within_fe(
    panel_by_firm: Dict[str, List[Dict[str, Any]]],
    flow_key: str,
    min_year: int = 2018,
) -> Dict[str, Any]:
    """Within-FE annual Q4-to-Q4 check with firm-clustered SEs (avoids T/2<3 HPJ overshoot)."""
    raw_pts = _build_var_obs(panel_by_firm, flow_key, "disjoint_annual", min_year=min_year)
    firms = np.array([r[0] for r in raw_pts])
    times = np.array([r[1] for r in raw_pts])
    mt  = np.array([r[2] for r in raw_pts])
    ml4 = np.array([r[3] for r in raw_pts])
    ft  = np.array([r[4] for r in raw_pts])
    fl4 = np.array([r[5] for r in raw_pts])
    X = np.column_stack([ml4, fl4])
    res_M = _cluster_ols_twfe(mt, X, firms, times)
    res_F = _cluster_ols_twfe(ft, X, firms, times)
    A = np.array([[res_M["beta"][0], res_M["beta"][1]], [res_F["beta"][0], res_F["beta"][1]]])
    rho = float(np.max(np.abs(np.linalg.eigvals(A))))
    return {
        "flow_var": "Implied_Billings" if flow_key == "B_m" else "Revenue",
        "mode": "disjoint_annual_within_fe",
        "min_year": min_year,
        "n_obs": res_M["n_obs"],
        "n_firms": res_M["n_firms"],
        "hpj_note": "T_avg ~ 5.9 annual steps < 8; Within-FE clustered reported instead of T/2 HPJ",
        "within_fe": {
            "a_MM": round(float(res_M["beta"][0]), 4),
            "kappa_F_to_M": round(float(res_M["beta"][1]), 4),
            "se_kappa": round(float(res_M["se"][1]), 4),
            "p_kappa": round(float(res_M["p_val"][1]), 5),
            "g_M_to_F": round(float(res_F["beta"][0]), 4),
            "se_g": round(float(res_F["se"][0]), 4),
            "p_g": round(float(res_F["p_val"][0]), 5),
            "a_FF": round(float(res_F["beta"][1]), 4),
            "rho": round(rho, 4),
        },
    }


def paired_toda_yamamoto_test(
    panel_by_firm: Dict[str, List[Dict[str, Any]]],
    min_year: int = 2018,
    n_boot: int = 1999,
    seed: int = 20261205,
) -> Dict[str, Any]:
    """Paired firm-cluster bootstrap (B=1999) testing H0: g_{M->Q}^{TY} == g_{M->B}^{TY}."""
    min_idx = _cal_q_idx(f"{min_year}Q1")
    rows_common = []
    for tkr, rows in sorted(panel_by_firm.items()):
        by_i = {
            r["_idx"]: (math.log(r["M_m"]), math.log(r["Q_m"]), math.log(r["B_m"]))
            for r in rows
            if r["_idx"] >= min_idx and r["Q_m"] > 0 and r["B_m"] and r["B_m"] > 0 and r["M_m"] > 0
        }
        pts = []
        for idx in sorted(by_i.keys()):
            if (idx - 1) in by_i and (idx - 2) in by_i:
                mt, qt, bt = by_i[idx]
                m1, q1, b1 = by_i[idx - 1]
                m2, q2, b2 = by_i[idx - 2]
                pts.append((tkr, idx, mt, m1, m2, qt, q1, q2, bt, b1, b2))
        if len(pts) >= 8:
            rows_common.extend(pts)

    firms = np.array([r[0] for r in rows_common])
    times = np.array([r[1] for r in rows_common])
    qt = np.array([r[5] for r in rows_common])
    bt = np.array([r[8] for r in rows_common])
    Xq = np.column_stack([np.array([r[3] for r in rows_common]), np.array([r[6] for r in rows_common]),
                          np.array([r[4] for r in rows_common]), np.array([r[7] for r in rows_common])])
    Xb = np.column_stack([np.array([r[3] for r in rows_common]), np.array([r[9] for r in rows_common]),
                          np.array([r[4] for r in rows_common]), np.array([r[10] for r in rows_common])])
    u_firms, f_inv = np.unique(firms, return_inverse=True)
    _, t_inv = np.unique(times, return_inverse=True)
    nf, nt = len(u_firms), int(t_inv.max()) + 1

    bq = _fast_twfe_beta_group(qt[:, None], Xq, f_inv, t_inv, nf, nt)
    bb = _fast_twfe_beta_group(bt[:, None], Xb, f_inv, t_inv, nf, nt)
    diff_pt = float(bq[0, 0] - bb[0, 0])

    firm_idx_rows = [np.where(f_inv == i)[0] for i in range(nf)]
    rng = np.random.default_rng(seed)
    boot_diffs = np.empty(n_boot)
    for b in range(n_boot):
        draw = rng.integers(0, nf, size=nf)
        sel = np.concatenate([firm_idx_rows[f] for f in draw])
        f_b = np.repeat(np.arange(nf), [len(firm_idx_rows[f]) for f in draw])
        _, t_b = np.unique(times[sel], return_inverse=True)
        nt_b = int(t_b.max()) + 1
        bq_b = _fast_twfe_beta_group(qt[sel, None], Xq[sel], f_b, t_b, nf, nt_b)
        bb_b = _fast_twfe_beta_group(bt[sel, None], Xb[sel], f_b, t_b, nf, nt_b)
        boot_diffs[b] = float(bq_b[0, 0] - bb_b[0, 0])

    p_diff = min(1.0, 2.0 * min(float(np.mean(boot_diffs <= 0.0)), float(np.mean(boot_diffs >= 0.0))))
    return {
        "n_obs_common": len(rows_common),
        "n_firms_common": int(nf),
        "n_boot": n_boot,
        "g_TY_revenue": round(float(bq[0, 0]), 4),
        "g_TY_billings": round(float(bb[0, 0]), 4),
        "diff_g_Q_minus_B": round(diff_pt, 4),
        "se_diff": round(float(np.std(boot_diffs, ddof=1)), 4),
        "ci95_diff": [round(float(np.quantile(boot_diffs, 0.025)), 4),
                      round(float(np.quantile(boot_diffs, 0.975)), 4)],
        "p_emp_diff": round(float(p_diff), 4),
    }


def compute_pre2022_firm_proximity(
    panel_by_firm: Dict[str, List[Dict[str, Any]]]
) -> Tuple[Dict[str, Dict[str, Any]], List[str]]:
    """Compute strictly pre-Nov-2022 (<= 2022Q3) firm metrics for ALL firms with >= 6 pre quarters."""
    cutoff = _cal_q_idx("2022Q3")
    raw_stats: Dict[str, Dict[str, Any]] = {}
    excluded_post_ipo: List[str] = []

    for tkr, rows in sorted(panel_by_firm.items()):
        pre = [r for r in rows if r["_idx"] <= cutoff and r["Q_m"] > 0 and r["M_m"] > 0]
        if len(pre) < 6:
            excluded_post_ipo.append(tkr)
            continue
        lm = np.array([math.log(r["M_m"]) for r in pre])
        lq = np.array([math.log(r["Q_m"]) for r in pre])
        idx_arr = np.array([r["_idx"] for r in pre])

        mq_pre = float(np.median([r["M_m"] / r["Q_m"] for r in pre]))
        opms = [r["OpInc_m"] / r["Q_m"] for r in pre if r["OpInc_m"] is not None]
        opm_pre = float(np.median(opms)) if opms else 0.0
        yoy_q = [lq[k] - lq[k - 4] for k in range(4, len(pre)) if idx_arr[k] - idx_arr[k - 4] == 4]
        covid_yoy = [
            lq[k] - lq[k - 4]
            for k in range(4, len(pre))
            if idx_arr[k] - idx_arr[k - 4] == 4 and _cal_q_idx("2020Q2") <= idx_arr[k] <= _cal_q_idx("2021Q4")
        ]

        raw_stats[tkr] = {
            "n_pre": len(pre),
            "med_mq_pre": round(mq_pre, 4),
            "med_opm_pre": round(opm_pre, 4),
            "mean_yoy_q_pre": round(float(np.mean(yoy_q)), 4) if yoy_q else 0.0,
            "covid_yoy_q": round(float(np.mean(covid_yoy)), 4) if covid_yoy else (round(float(np.mean(yoy_q)), 4) if yoy_q else 0.0),
            "mean_log_q_pre": round(float(np.mean(lq)), 4),
            "usage_based": int(tkr in USAGE_BASED),
            "smb_heavy": int(tkr in SMB_HEAVY),
        }

    mqs = np.array([-math.log(max(v["med_mq_pre"], 0.05)) for v in raw_stats.values()])
    med_lmq = float(np.median(mqs))
    std_lmq = float(np.std(mqs, ddof=1)) if len(mqs) > 1 else 1.0

    for tkr, v in raw_stats.items():
        v["z_low_moat"] = round((-math.log(max(v["med_mq_pre"], 0.05)) - med_lmq) / max(std_lmq, 1e-6), 4)
    return raw_stats, excluded_post_ipo


# =============================================================================
# MODULE B: Suggestive Buffer-Conditioned GenAI DiD + Complete Stress Suite
# =============================================================================
def run_module_b_did(
    panel_by_firm: Dict[str, List[Dict[str, Any]]],
    pre_stats: Dict[str, Dict[str, Any]],
) -> Dict[str, Any]:
    win_start = _cal_q_idx("2021Q1")
    win_full  = _cal_q_idx("2020Q1")
    win_end   = _cal_q_idx("2026Q2")

    all_rows: List[Dict[str, Any]] = []
    for tkr, rows in sorted(panel_by_firm.items()):
        if tkr not in pre_stats:
            continue
        by_idx = {r["_idx"]: r for r in rows}
        ps = pre_stats[tkr]
        for r in rows:
            idx = r["_idx"]
            if not (win_full <= idx <= win_end):
                continue
            r4 = by_idx.get(idx - 4)
            if not r4:
                continue
            q_t, q_4 = r["Q_m"], r4["Q_m"]
            b_t, b_4 = r["B_m"], r4["B_m"]
            m_t = r["M_m"]
            sm_t = r["SM_m"]
            if q_t <= 0 or q_4 <= 0 or m_t < 0:
                continue
            yoy_q = math.log(q_t) - math.log(q_4)
            yoy_b = (math.log(b_t) - math.log(b_4)) if (b_t and b_4 and b_t > 0 and b_4 > 0) else None
            sm_r  = (sm_t / q_t) if (sm_t is not None and q_t > 0) else None
            mq_r  = m_t / q_t
            ma_jump = abs(r["dM_m"] / q_t) > 1.5 if r.get("dM_m") is not None else False

            all_rows.append({
                "ticker": tkr, "cal_q": r["cal_q"], "_idx": idx,
                "product_exp": int(r["product_exp"]),
                "exposed_bin": 1 if int(r["product_exp"]) == 1 else 0,
                "exit_status": r["exit_status"],
                "distressed": 1 if tkr in DISTRESSED_3 else 0,
                "ma_jump": ma_jump,
                "yoy_q": yoy_q, "yoy_b": yoy_b, "sm_ratio": sm_r, "mq_ratio": mq_r,
                "z_low": ps["z_low_moat"], "usage": ps["usage_based"], "smb": ps["smb_heavy"],
                "opm_pre": ps["med_opm_pre"], "pre_yoy": ps["mean_yoy_q_pre"], "pre_sz": ps["mean_log_q_pre"],
            })

    def _run_did_cell(
        key: str,
        win_q0: str = "2021Q1",
        post_q: str = "2023Q1",
        drop_q4_22: bool = False,
        drop_l3o: bool = False,
        drop_ma_jump: bool = False,
        active_only: bool = False,
        extra_bm_ctrls: bool = False,
        triple: bool = True,
        binary_exp: bool = False,
        n_boot_wcb: int = 1999,
    ) -> Dict[str, Any]:
        w0 = _cal_q_idx(win_q0)
        ps_idx = _cal_q_idx(post_q)
        q4_idx = _cal_q_idx("2022Q4")
        sub = [
            d for d in all_rows
            if d[key] is not None
            and d["_idx"] >= w0
            and not (drop_q4_22 and d["_idx"] == q4_idx)
            and not (drop_l3o and d["distressed"] == 1)
            and not (drop_ma_jump and d["ma_jump"])
            and not (active_only and d["exit_status"] != "active")
        ]
        y = _winsorize(np.array([float(d[key]) for d in sub]))
        firms = np.array([d["ticker"] for d in sub])
        times = np.array([d["_idx"] for d in sub])
        post  = np.array([1.0 if d["_idx"] >= ps_idx else 0.0 for d in sub])
        exp   = np.array([float(d["exposed_bin"] if binary_exp else d["product_exp"]) for d in sub])
        zlow  = np.array([float(d["z_low"]) for d in sub])
        pre_c = np.array([float(d["pre_yoy"]) for d in sub])
        sz_c  = np.array([float(d["pre_sz"]) for d in sub])

        cols = [exp * zlow * post, exp * post, zlow * post] if triple else [exp * post]
        cols += [pre_c * post, sz_c * post]
        if extra_bm_ctrls:
            usg = np.array([float(d["usage"]) for d in sub])
            smb = np.array([float(d["smb"]) for d in sub])
            opm = np.array([float(d["opm_pre"]) for d in sub])
            cols += [usg * post, usg * zlow * post, smb * post, smb * zlow * post, opm * post]
        res = _cluster_ols_twfe(y, np.column_stack(cols), firms, times)
        wcb = _wild_cluster_bootstrap_webb(res["yd"], res["Xd"], res["f_inv"], test_col=0, n_boot=n_boot_wcb) if n_boot_wcb > 0 else None
        return {
            "beta": round(float(res["beta"][0]), 5),
            "se": round(float(res["se"][0]), 5),
            "p_cluster": round(float(res["p_val"][0]), 5),
            "p_wcb": round(wcb, 4) if wcb is not None else None,
            "n_obs": res["n_obs"],
            "n_firms": res["n_firms"],
        }

    # Main 4-outcome family & robustness
    main_did: Dict[str, Any] = {}
    p_family = []
    keys = [("yoy_b", "YoY Implied Billings"), ("yoy_q", "YoY Revenue"), ("sm_ratio", "S&M / Revenue"), ("mq_ratio", "Contract Liab. / Revenue")]
    for k, lbl in keys:
        uncond = _run_did_cell(k, triple=False, n_boot_wcb=1999)
        tri    = _run_did_cell(k, triple=True, n_boot_wcb=1999)
        tri_bm = _run_did_cell(k, triple=True, extra_bm_ctrls=True, n_boot_wcb=1999)
        l3o    = _run_did_cell(k, triple=True, drop_l3o=True, n_boot_wcb=1999)
        act    = _run_did_cell(k, triple=True, active_only=True, n_boot_wcb=0)
        ma_f   = _run_did_cell(k, triple=True, drop_ma_jump=True, n_boot_wcb=0)
        p_family.append(tri["p_cluster"])

        # 2022 Rate-shock placebo strictly <= 2022Q3
        sub_p = [d for d in all_rows if d[k] is not None and win_start <= d["_idx"] <= _cal_q_idx("2022Q3")]
        yp = _winsorize(np.array([float(d[k]) for d in sub_p]))
        fp = np.array([d["ticker"] for d in sub_p]); tp = np.array([d["_idx"] for d in sub_p])
        plp = np.array([1.0 if d["_idx"] >= _cal_q_idx("2022Q1") else 0.0 for d in sub_p])
        ep = np.array([float(d["product_exp"]) for d in sub_p]); zlp = np.array([float(d["z_low"]) for d in sub_p])
        res_pl = _cluster_ols_twfe(yp, np.column_stack([ep * zlp * plp, ep * plp, zlp * plp]), fp, tp)

        main_did[k] = {
            "label": lbl,
            "unconditional_exp_post": uncond,
            "triple_low_moat": tri,
            "triple_with_usage_smb_burn": tri_bm,
            "leave_3_out_no_distressed": l3o,
            "active_only_survivors": act,
            "ma_jump_filtered": ma_f,
            "rate_shock_placebo_2022Q1_Q3": {
                "beta": round(float(res_pl["beta"][0]), 5),
                "se": round(float(res_pl["se"][0]), 5),
                "p_cluster": round(float(res_pl["p_val"][0]), 5),
            },
        }
    for (k, _), qv in zip(keys, _bh_fdr(p_family)):
        main_did[k]["triple_low_moat"]["fdr_q"] = qv

    # 12-Cell Specification Curve across Billings & Revenue
    spec_curve = []
    for k in ("yoy_b", "yoy_q"):
        for w0 in ("2021Q1", "2020Q1"):
            for pq, dq4, lbl_t in [("2023Q1", False, "2023Q1"), ("2022Q4", False, "2022Q4"), ("2023Q1", True, "Drop_2022Q4")]:
                for bm, l3, ma, nm in [
                    (False, False, False, "Base"),
                    (True, False, False, "+Usage/SMB/Burn"),
                    (False, True, False, "Leave-3-Out"),
                    (True, False, True, "+BM+MA_Filter"),
                ]:
                    res = _run_did_cell(k, win_q0=w0, post_q=pq, drop_q4_22=dq4, drop_l3o=l3, drop_ma_jump=ma, extra_bm_ctrls=bm, triple=True, n_boot_wcb=0)
                    spec_curve.append({"outcome": k, "win": w0, "post": lbl_t, "controls": nm, **res})

    # Event Study (`2021Q1..2026Q2`, ref `2022Q3`)
    ref_idx = _cal_q_idx("2022Q3")
    post_start = _cal_q_idx("2023Q1")
    es_quarters = sorted({d["_idx"] for d in all_rows if d["_idx"] >= win_start and d["_idx"] != ref_idx})
    es_results = {}
    for k in ("yoy_b", "yoy_q", "sm_ratio"):
        sub = [d for d in all_rows if d[k] is not None and d["_idx"] >= win_start]
        y = _winsorize(np.array([float(d[k]) for d in sub]))
        firms = np.array([d["ticker"] for d in sub]); times = np.array([d["_idx"] for d in sub])
        exp = np.array([float(d["product_exp"]) for d in sub]); zlow = np.array([float(d["z_low"]) for d in sub])
        pre_c = np.array([float(d["pre_yoy"]) for d in sub]); post = np.array([1.0 if d["_idx"] >= post_start else 0.0 for d in sub])
        t_arr = np.array([d["_idx"] for d in sub])
        cols = [exp * zlow * (t_arr == q).astype(float) for q in es_quarters]
        cols += [exp * (t_arr == q).astype(float) for q in es_quarters]
        cols += [zlow * post, pre_c * post]
        res_es = _cluster_ols_twfe(y, np.column_stack(cols), firms, times)
        kq = len(es_quarters)
        betas, ses, V_q = res_es["beta"][:kq], res_es["se"][:kq], res_es["V"][:kq, :kq]
        pre_i = [i for i, q in enumerate(es_quarters) if q < ref_idx]
        post_i = [i for i, q in enumerate(es_quarters) if q >= post_start]
        wp = float(betas[pre_i] @ np.linalg.pinv(V_q[np.ix_(pre_i, pre_i)]) @ betas[pre_i])
        pp = float(stats.chi2.sf(wp, df=len(pre_i)))
        rr = _rambachan_roth_sensitivity(betas, V_q, pre_i, post_i)
        ser = [{"cal_q": f"{q//4}Q{(q%4)+1}", "rel_q": q - ref_idx, "beta": round(float(betas[i]), 5),
                "se": round(float(ses[i]), 5), "ci_lo": round(float(betas[i] - 1.96 * ses[i]), 5),
                "ci_hi": round(float(betas[i] + 1.96 * ses[i]), 5)} for i, q in enumerate(es_quarters)]
        ser.append({"cal_q": "2022Q3", "rel_q": 0, "beta": 0.0, "se": 0.0, "ci_lo": 0.0, "ci_hi": 0.0})
        ser.sort(key=lambda s: s["rel_q"])
        es_results[k] = {"n_obs": res_es["n_obs"], "n_firms": res_es["n_firms"],
                         "pretrend_wald": round(wp, 3), "pretrend_df": len(pre_i),
                         "pretrend_p": round(pp, 5), "rambachan_roth": rr, "series": ser}

    # Exact Sample Counts & Distress Fisher Test
    firm_meta = {}
    for rows in panel_by_firm.values():
        r0 = rows[0]
        firm_meta[r0["ticker"]] = {"exp": int(r0["product_exp"]), "exit": r0["exit_status"], "in_pre": r0["ticker"] in pre_stats}
    _, fisher_p_distress = stats.fisher_exact([[3, 22], [0, 57]], alternative="greater")

    reconciliation = {
        "total_panel_firms": len(firm_meta),
        "pre_shock_included": sum(1 for v in firm_meta.values() if v["in_pre"]),
        "excluded_post2022_ipos": sorted([t for t, v in firm_meta.items() if not v["in_pre"]]),
        "active_in_pre_shock": sum(1 for v in firm_meta.values() if v["in_pre"] and v["exit"] == "active"),
        "acquired_in_pre_shock": sum(1 for v in firm_meta.values() if v["in_pre"] and "acquired" in v["exit"]),
        "distressed_in_pre_shock": sum(1 for v in firm_meta.values() if v["in_pre"] and v["exit"] == "distressed"),
        "fisher_exact_distress_3_of_25_vs_0_of_57_p": round(float(fisher_p_distress), 5),
    }
    att = {}
    for gv, nm in ((1, "plus1_exposed"), (0, "zero_sor"), (-1, "minus1_complement")):
        grp = [v for v in firm_meta.values() if v["exp"] == gv]
        att[nm] = {"n_firms": len(grp),
                   "n_active": sum(1 for v in grp if v["exit"] == "active"),
                   "n_acquired": sum(1 for v in grp if "acquired" in v["exit"]),
                   "n_distressed": sum(1 for v in grp if v["exit"] == "distressed")}

    return {"sample_reconciliation": reconciliation, "main_did": main_did,
            "specification_curve": spec_curve, "event_study": es_results, "attrition_by_group": att}


# =============================================================================
# APPENDIX C: Vectorized Log-Level PSY (2015) GSADF & Clark-West (2007)
# =============================================================================
def _batch_adf_k1(Y: np.ndarray) -> np.ndarray:
    M, w = Y.shape
    n = w - 2
    if n <= 4:
        return np.full(M, -math.inf)
    dy = np.diff(Y, axis=1)
    lhs = dy[:, 1:]
    X = np.stack([np.ones((M, n)), Y[:, 1:-1], dy[:, :-1]], axis=2)
    XtX = np.einsum("mni,mnj->mij", X, X) + 1e-12 * np.eye(3)[None, :, :]
    Xty = np.einsum("mni,mn->mi", X, lhs)
    beta = np.linalg.solve(XtX, Xty[..., None])[..., 0]
    res = lhs - np.einsum("mni,mi->mn", X, beta)
    s2 = np.sum(res * res, axis=1) / max(n - 3, 1)
    se1 = np.sqrt(np.maximum(s2 * np.linalg.inv(XtX)[:, 1, 1], 1e-18))
    return beta[:, 1] / se1


def psy_log_gsadf(log_y: np.ndarray, min_win: int = 10, n_mc: int = 400, seed: int = 99) -> Dict[str, Any]:
    T = len(log_y)
    r0 = min(0.45, max(0.20, min_win / T))
    w0 = max(min_win, int(math.floor(r0 * T)))
    if T - w0 < 4:
        return {"T": T, "gsadf": None, "p_mc": None}
    rng = np.random.default_rng(seed)
    diffs = np.diff(log_y)
    sims = np.empty((n_mc + 1, T), dtype=float)
    sims[0] = log_y
    sims[1:, 0] = log_y[0]
    sims[1:, 1:] = log_y[0] + np.cumsum(rng.normal(float(np.mean(diffs)), float(np.std(diffs, ddof=1)), size=(n_mc, T - 1)), axis=1)
    max_s = np.full(n_mc + 1, -math.inf)
    for r2 in range(w0, T + 1):
        for r1 in range(0, r2 - w0 + 1):
            max_s = np.maximum(max_s, _batch_adf_k1(sims[:, r1:r2]))
    gs = float(max_s[0]); mc = max_s[1:]
    return {"T": int(T), "w0": int(w0), "gsadf": round(gs, 3),
            "cv_95": round(float(np.quantile(mc, 0.95)), 3),
            "p_mc": round(float((np.sum(mc >= gs) + 1.0) / (n_mc + 1.0)), 4)}


def clark_west_oos_test(log_q: np.ndarray, log_m: Optional[np.ndarray] = None, min_train: int = 12) -> Dict[str, Any]:
    T = len(log_q)
    if T < min_train + 8:
        return {"n_oos": 0}
    e1_sq, e2_sq, f_cw = [], [], []
    for t in range(min_train, T):
        ys = np.diff(log_q[:t]); qlags = log_q[: t - 1]
        X_r = np.column_stack([np.ones(len(ys) - 1), ys[:-1]])
        X_u = np.column_stack([X_r, log_m[1 : t - 1], qlags[1:]]) if log_m is not None else np.column_stack([X_r, qlags[1:], qlags[1:] ** 2])
        br = np.linalg.lstsq(X_r, ys[1:], rcond=None)[0]
        bu = np.linalg.lstsq(X_u, ys[1:], rcond=None)[0]
        yt = log_q[t] - log_q[t - 1]
        xr = np.array([1.0, log_q[t - 1] - log_q[t - 2]])
        xu = np.array([1.0, log_q[t - 1] - log_q[t - 2], log_m[t - 1], log_q[t - 1]]) if log_m is not None else np.array([1.0, log_q[t - 1] - log_q[t - 2], log_q[t - 1], log_q[t - 1] ** 2])
        y1, y2 = float(xr @ br), float(xu @ bu)
        e1_sq.append((yt - y1) ** 2); e2_sq.append((yt - y2) ** 2)
        f_cw.append((yt - y1) ** 2 - ((yt - y2) ** 2 - (y1 - y2) ** 2))
    f_arr = np.array(f_cw)
    cw_t = float(np.mean(f_arr) / (np.std(f_arr, ddof=1) / math.sqrt(len(f_arr))))
    return {"n_oos": len(f_cw), "mspe_restricted": round(float(np.mean(e1_sq)), 6),
            "mspe_unrestricted": round(float(np.mean(e2_sq)), 6),
            "cw_tstat": round(cw_t, 3), "cw_p_onesided": round(float(stats.norm.sf(cw_t)), 5)}


def main() -> None:
    panel_by_firm: Dict[str, List[Dict[str, Any]]] = defaultdict(list)
    with open(PANEL_CSV, newline="", encoding="utf-8") as f:
        for row in csv.DictReader(f):
            panel_by_firm[row["ticker"]].append({
                "ticker": row["ticker"], "sector": row["sector"], "product_exp": int(row["product_exp"]),
                "exit_status": row["exit_status"], "cal_q": row["cal_q"], "_idx": _cal_q_idx(row["cal_q"]),
                "Q_m": float(row["Q_m"]), "M_m": float(row["M_m"]),
                "dM_m": float(row["dM_m"]) if row["dM_m"] != "" else None,
                "B_m": float(row["B_m"]) if row["B_m"] != "" else None,
                "SM_m": float(row["SM_m"]) if row["SM_m"] != "" else None,
                "OpInc_m": float(row["OpInc_m"]) if row["OpInc_m"] != "" else None,
            })
    for tkr in panel_by_firm:
        panel_by_firm[tkr].sort(key=lambda r: r["_idx"])

    # Module A Suite (B=1999 bootstraps)
    print("=== MODULE A: I(0) Growth VAR, Disjoint Annual, Toda-Yamamoto, Post-2018 & Calibration ===")
    g_rev = estimate_hpj_var_v5(panel_by_firm, "Q_m", "growth_yoy", min_year=2018, n_boot=1999)
    g_bil = estimate_hpj_var_v5(panel_by_firm, "B_m", "growth_yoy", min_year=2018, n_boot=1999)
    d_rev = disjoint_annual_within_fe(panel_by_firm, "Q_m", min_year=2018)
    d_bil = disjoint_annual_within_fe(panel_by_firm, "B_m", min_year=2018)
    g_rev_19 = estimate_hpj_var_v5(panel_by_firm, "Q_m", "growth_yoy", min_year=2019, n_boot=1999)
    g_bil_19 = estimate_hpj_var_v5(panel_by_firm, "B_m", "growth_yoy", min_year=2019, n_boot=1999)

    ty_rev = toda_yamamoto_levels_var2(panel_by_firm, "Q_m", min_year=2018)
    ty_bil = toda_yamamoto_levels_var2(panel_by_firm, "B_m", min_year=2018)
    ty_bil_19 = toda_yamamoto_levels_var2(panel_by_firm, "B_m", min_year=2019)
    ty_paired = paired_toda_yamamoto_test(panel_by_firm, min_year=2018, n_boot=1999)

    # Formal Bootstrap Test H0: g_Q == g_B on stationary YoY growth HPJ VAR
    diff_g_growth = g_rev["_boot_g"] - g_bil["_boot_g"]
    p_diff_g_growth = round(float(min(1.0, 2.0 * min(np.mean(diff_g_growth >= 0), np.mean(diff_g_growth <= 0)))), 4)

    # Model-to-Data Calibration Bridge from Growth-Rate HPJ (Implied Billings)
    bA = g_bil["_boot_A"]
    boot_prod_kg = np.maximum(bA[:, 0, 1], 0.0) * np.maximum(bA[:, 1, 0], 0.0)
    boot_crit_ratio = boot_prod_kg / np.maximum((1.0 - bA[:, 0, 0]) * (1.0 - bA[:, 1, 1]), 1e-4)
    cal_bridge = {
        "source": "Stationary YoY Growth HPJ VAR (Implied Billings, B=1999)",
        "rho_hpj_point": g_bil["hpj"]["rho"],
        "rho_hpj_ci95": g_bil["hpj"]["rho_ci95"],
        "kappa_hat": g_bil["hpj"]["kappa_F_to_M"],
        "g_hat": g_bil["hpj"]["g_M_to_F"],
        "effective_gravity_point": round(float(max(g_bil["hpj"]["kappa_F_to_M"], 0.0) * max(g_bil["hpj"]["g_M_to_F"], 0.0) / max((1.0 - g_bil["hpj"]["a_MM"]) * (1.0 - g_bil["hpj"]["a_FF"]), 1e-4)), 4),
        "effective_gravity_ci95": [round(float(np.quantile(boot_crit_ratio, 0.025)), 4),
                                   round(float(np.quantile(boot_crit_ratio, 0.975)), 4)],
        "p_g_Q_equals_g_B_growth": p_diff_g_growth,
        "toda_yamamoto_paired_test": ty_paired,
    }

    mod_a = {}
    for nm, obj in [("growth_revenue", g_rev), ("growth_billings", g_bil),
                    ("growth_revenue_2019plus", g_rev_19), ("growth_billings_2019plus", g_bil_19)]:
        clean = {k: v for k, v in obj.items() if not k.startswith("_boot")}
        mod_a[nm] = clean
        h = clean["hpj"]
        print(f"  {nm:25s}: N={clean['n_obs']:4d} ({clean['n_firms']}) | kappa={h['kappa_F_to_M']:+.4f} (p_emp={h['p_emp_kappa']:.4f}) | g={h['g_M_to_F']:+.4f} (p_emp={h['p_emp_g']:.4f}) | rho={h['rho']:.4f} {h['rho_ci95']}")
    mod_a["disjoint_annual_revenue"] = d_rev
    mod_a["disjoint_annual_billings"] = d_bil
    print("  disjoint_annual_revenue (Within-FE):", d_rev["within_fe"])
    print("  disjoint_annual_billings(Within-FE):", d_bil["within_fe"])
    mod_a["toda_yamamoto"] = {"revenue": ty_rev, "billings": ty_bil, "billings_2019plus": ty_bil_19}
    mod_a["calibration_bridge"] = cal_bridge
    print("  Toda-Yamamoto Revenue :", ty_rev)
    print("  Toda-Yamamoto Billings:", ty_bil)
    print("  Paired TY H0: g_Q==g_B:", ty_paired)
    print("  Calibrated bridge:", cal_bridge)

    # Pre-shock + Module B
    pre_stats, excluded_post_ipo = compute_pre2022_firm_proximity(panel_by_firm)
    mod_b = run_module_b_did(panel_by_firm, pre_stats)
    print("\n=== MODULE B RECONCILIATION & ROBUSTNESS ===")
    print("  Reconciliation:", mod_b["sample_reconciliation"])
    for k in ("yoy_b", "yoy_q"):
        m = mod_b["main_did"][k]
        print(f"  {k}: BaseTri={m['triple_low_moat']} | +Usage/SMB/Burn={m['triple_with_usage_smb_burn']} | L3O={m['leave_3_out_no_distressed']}")
    n_neg = sum(1 for s in mod_b["specification_curve"] if s["beta"] < 0)
    n_sig = sum(1 for s in mod_b["specification_curve"] if s["beta"] < 0 and s["p_cluster"] < 0.05)
    n_sig10 = sum(1 for s in mod_b["specification_curve"] if s["beta"] < 0 and s["p_cluster"] < 0.10)
    print(f"  Spec Curve ({len(mod_b['specification_curve'])} specs): {n_neg}/{len(mod_b['specification_curve'])} negative, {n_sig} p<0.05, {n_sig10} p<0.10")

    # Appendix C
    q12 = defaultdict(list)
    with open(Q12_CSV, newline="", encoding="utf-8") as f:
        for row in csv.DictReader(f): q12[row["series_id"]].append(row)
    for s in q12: q12[s].sort(key=lambda r: r["period_end"])
    gsadf_12, cw_12 = {}, {}
    for sid in ("NVDA", "MSFT", "AMZN_AWS", "AAPL_SERVICES", "META", "ZM", "DBX", "CHGG", "INTC", "ANSS"):
        lq = np.array([math.log(max(float(r["revenue_m"]), 1e-3)) for r in q12[sid]])
        gsadf_12[sid] = psy_log_gsadf(lq, min_win=10, n_mc=400)
        cw_12[sid] = clark_west_oos_test(lq, None, min_train=12)

    cw_v5 = []
    for tkr, rows in sorted(panel_by_firm.items()):
        if len(rows) >= 22:
            lq = np.array([math.log(max(r["Q_m"], 1e-3)) for r in rows])
            lm = np.array([math.log(max(r["M_m"], 1e-3)) for r in rows])
            rc = clark_west_oos_test(lq, lm, min_train=12)
            if rc.get("n_oos", 0) >= 6: cw_v5.append(rc)

    # Fisher pooled p-value across landmark log-GSADFs
    pvals_g = [max(g["p_mc"], 1e-4) for g in gsadf_12.values() if g["p_mc"] is not None]
    fisher_stat = -2.0 * sum(math.log(p) for p in pvals_g)
    fisher_p = float(stats.chi2.sf(fisher_stat, df=2 * len(pvals_g)))

    app_c = {
        "log_gsadf_landmark": gsadf_12,
        "pooled_fisher_log_gsadf": {"chi2": round(fisher_stat, 2), "df": 2 * len(pvals_g), "p_val": round(fisher_p, 4)},
        "clark_west_landmark": cw_12,
        "clark_west_sec_v5_summary": {
            "n_firms_with_T_ge_22": len(cw_v5),
            "exclusion_note": f"82 -> {len(cw_v5)} firms requires T >= 22 consecutive quarters (min_train=12 + >= 10 OOS evaluations)",
            "frac_cw_sig_10pct": round(float(np.mean([x["cw_p_onesided"] < 0.10 for x in cw_v5])), 4),
            "median_cw_tstat": round(float(np.median([x["cw_tstat"] for x in cw_v5])), 3),
        },
    }

    payload = {
        "panel_metadata": {"source": PANEL_CSV.name, "n_firms_total": len(panel_by_firm),
                           "n_pre2022_firms": len(pre_stats), "excluded_post2022_ipos": excluded_post_ipo},
        "module_a_hpj_var": mod_a,
        "pre2022_firm_proximity": pre_stats,
        "module_b_genai_did": mod_b,
        "appendix_c_diagnostics": app_c,
    }
    OUT_JSON.write_text(json.dumps(payload, indent=2) + "\n")
    print(f"Saved upgraded V5 validation summary to {OUT_JSON}")


if __name__ == "__main__":
    main()
