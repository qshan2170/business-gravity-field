#!/usr/bin/env python3
"""Monotone Upwind Finite-Difference HJB Viscosity Solver for Theorem 1 & Theorem 2.

Solves the displacement-hazard Hamilton-Jacobi-Bellman equation on a closed
moat domain M in [0, M_max]:

  (r + eta) V(M) = max_{p >= 0} { (p - c) Q(p, M) + V'(M) * [kappa * Q(p, M) - delta * M] }
                   + eta * V(theta * M)

where:
  Q(p, M) = (F0 + g_max * M^2 / (K_M^2 + M^2)) * exp(-alpha * p),
  theta in [0, 1] is post-shock moat retention (theta = 0 gives total exit /
  outside salvage V(0) equiv 0 or normalized, while 0 < theta < 1 gives
  multiplicative partial haircut M -> theta * M).

Because at M = 0 drift f(0) > 0 (when F0 > 0) and at M = M_max > kappa*(F0+g_max)/delta
drift f(M_max) < 0, characteristics point strictly inward at both boundaries.
Upwind differencing + nonnegative linear interpolation for V(theta * M) forms a
strictly diagonally dominant M-matrix at every Howard policy iteration, guaranteeing
monotone convergence to the unique viscosity solution (Barles-Souganidis).

We verify:
  1. Grid-refinement invariance across N in {400, 800, 1600}.
  2. Penetration pricing below marginal cost (p*(M) < c) just above Skiba M_S.
  3. Total-exit Skiba comparative static: dM_S / d(eta) > 0 (equivalent to dM_S / dr > 0).
  4. Partial-haircut saturation-insurance reversal under sharp Hill saturation:
     for intermediate theta in {0.3, 0.5, 0.7} and high eta, can dM_S / d(eta) turn negative?
  5. Pointwise Kamke linear majorant dominance: V_Kamke(M) >= V_HJB(M) for all M >= 0.
"""

from __future__ import annotations

import json
import math
from dataclasses import dataclass, asdict
from pathlib import Path
from typing import Dict, List, Optional, Tuple

import numpy as np
from scipy import sparse
from scipy.sparse.linalg import spsolve


@dataclass
class HJBParams:
    r: float = 0.04
    delta: float = 0.26
    alpha: float = 0.60
    c: float = 1.45
    F0: float = 0.03
    g_max: float = 5.20
    K_M: float = 2.60
    kappa: float = 1.15
    M_max: float = 26.0
    p_max: float = 8.0


def q_pot(M: np.ndarray, params: HJBParams) -> np.ndarray:
    return params.F0 + params.g_max * (M ** 2) / (params.K_M ** 2 + M ** 2)


def q_pot_linear_majorant(M: np.ndarray, params: HJBParams) -> np.ndarray:
    """Kamke secant majorant: F0 + (g_max / (2 * K_M)) * M >= Q_pot(M) for all M >= 0."""
    g_sec = params.g_max / (2.0 * params.K_M)
    return params.F0 + g_sec * M


def optimal_price_from_psi(psi: np.ndarray, params: HJBParams) -> np.ndarray:
    """Unique unconstrained log-concave maximizer p*(psi) = max(0, c + 1/alpha - kappa * psi)."""
    p = params.c + 1.0 / params.alpha - params.kappa * psi
    return np.clip(p, 0.0, params.p_max)


def solve_hjb_upwind(
    params: HJBParams,
    eta: float,
    theta: float,
    N: int = 800,
    max_iter: int = 120,
    tol: float = 1e-10,
    linear_majorant: bool = False,
) -> Dict[str, object]:
    """Solve HJB via Barles-Souganidis monotone upwind FD + Howard policy iteration."""
    M = np.linspace(0.0, params.M_max, N + 1)
    dM = M[1] - M[0]
    Qpot = q_pot_linear_majorant(M, params) if linear_majorant else q_pot(M, params)

    # Verify strict inward boundary at M_max
    max_drift_top = params.kappa * Qpot[-1] - params.delta * M[-1]
    if max_drift_top >= 0:
        raise ValueError(
            f"Domain M_max={params.M_max} too small: top drift {max_drift_top:.4f} >= 0"
        )

    # Precompute interpolation matrix I_theta mapping V -> V(theta * M)
    theta_M = theta * M
    idx_lo = np.floor(theta_M / dM).astype(int)
    idx_lo = np.clip(idx_lo, 0, N - 1)
    w_hi = (theta_M - idx_lo * dM) / dM
    w_hi = np.clip(w_hi, 0.0, 1.0)
    w_lo = 1.0 - w_hi

    rows_it = np.concatenate([np.arange(N + 1), np.arange(N + 1)])
    cols_it = np.concatenate([idx_lo, idx_lo + 1])
    vals_it = np.concatenate([w_lo, w_hi])
    I_theta = sparse.csr_matrix((vals_it, (rows_it, cols_it)), shape=(N + 1, N + 1))

    # Initialize policy at myopic monopoly price p0 = c + 1/alpha
    p = np.full(N + 1, params.c + 1.0 / params.alpha)
    V = np.zeros(N + 1)
    eff_disc = params.r + eta

    converged = False
    n_iter = 0
    residual = math.inf

    for it in range(1, max_iter + 1):
        n_iter = it
        # 1. Policy Evaluation under current p
        dem = np.exp(-params.alpha * p)
        Q = Qpot * dem
        pi = (p - params.c) * Q
        f = params.kappa * Q - params.delta * M

        # Force strict upwind directions: f > 0 -> forward; f <= 0 -> backward
        # Guard boundary points
        up_pos = f > 0.0
        up_pos[0] = True   # inflow at M=0
        up_pos[-1] = False # inflow at M=M_max

        # Assemble sparse matrix A such that A V = pi
        # For i with up_pos: (eff_disc + f_i / dM) V_i - (f_i / dM) V_{i+1} - eta (I_theta V)_i = pi_i
        # For i with ~up_pos: (eff_disc - f_i / dM) V_i + (f_i / dM) V_{i-1} - eta (I_theta V)_i = pi_i
        diag = np.full(N + 1, eff_disc)
        rows = [np.arange(N + 1)]
        cols = [np.arange(N + 1)]
        vals = [diag.copy()]

        idx_pos = np.where(up_pos)[0]
        c_pos = f[idx_pos] / dM
        vals[0][idx_pos] += c_pos
        rows.append(idx_pos)
        cols.append(idx_pos + 1)
        vals.append(-c_pos)

        idx_neg = np.where(~up_pos)[0]
        c_neg = -f[idx_neg] / dM  # >= 0
        vals[0][idx_neg] += c_neg
        rows.append(idx_neg)
        cols.append(idx_neg - 1)
        vals.append(-c_neg)

        A_drift = sparse.csr_matrix(
            (np.concatenate(vals), (np.concatenate(rows), np.concatenate(cols))),
            shape=(N + 1, N + 1),
        )
        A = A_drift - eta * I_theta
        V_new = spsolve(A, pi)

        # 2. Policy Improvement via exact Godunov upwind Hamiltonian maximization:
        # At each node i, candidate one-sided derivatives are dV_fwd, dV_bwd.
        dV_fwd = np.empty(N + 1)
        dV_bwd = np.empty(N + 1)
        dV_fwd[:-1] = (V_new[1:] - V_new[:-1]) / dM
        dV_fwd[-1] = (V_new[-1] - V_new[-2]) / dM
        dV_bwd[1:] = (V_new[1:] - V_new[:-1]) / dM
        dV_bwd[0] = (V_new[1] - V_new[0]) / dM

        p_fwd = optimal_price_from_psi(dV_fwd, params)
        p_bwd = optimal_price_from_psi(dV_bwd, params)

        def hamiltonian(p_cand: np.ndarray, dV: np.ndarray) -> Tuple[np.ndarray, np.ndarray]:
            Q_c = Qpot * np.exp(-params.alpha * p_cand)
            f_c = params.kappa * Q_c - params.delta * M
            H_c = (p_cand - params.c) * Q_c + dV * f_c
            return H_c, f_c

        H_fwd, f_fwd = hamiltonian(p_fwd, dV_fwd)
        H_bwd, f_bwd = hamiltonian(p_bwd, dV_bwd)

        # Godunov flux maximization including zero-drift singular root when f_fwd > 0 and f_bwd < 0:
        # Either drift is strictly positive (use p_fwd), strictly negative (use p_bwd),
        # or zero drift is optimal on the kink (f = 0 -> p_zero = -(1/alpha)*log(delta*M/(kappa*Qpot))).
        ratio_zero = np.clip((params.delta * M) / np.maximum(params.kappa * Qpot, 1e-15), 1e-15, 1.0)
        p_zero = np.clip(-np.log(ratio_zero) / params.alpha, 0.0, params.p_max)
        Q_zero = Qpot * np.exp(-params.alpha * p_zero)
        H_zero = (p_zero - params.c) * Q_zero  # since f = 0 kills dV * f term

        # Stack 3 candidate Hamiltonians when admissible:
        # fwd admissible if f_fwd >= 0; bwd admissible if f_bwd <= 0; zero always admissible if f_zero ~ 0 & M > 0
        H_cand = np.stack([
            np.where(f_fwd >= -1e-12, H_fwd, -np.inf),
            np.where(f_bwd <= 1e-12, H_bwd, -np.inf),
            np.where((M > 0) & (np.abs(params.kappa * Q_zero - params.delta * M) < 1e-9), H_zero, -np.inf),
        ], axis=0)
        best_idx = np.argmax(H_cand, axis=0)
        p_next = np.choose(best_idx, [p_fwd, p_bwd, p_zero])
        p_next[0] = p_fwd[0]
        p_next[-1] = p_bwd[-1]

        dV_active = np.choose(best_idx, [dV_fwd, dV_bwd, np.zeros_like(M)])
        Q_act = Qpot * np.exp(-params.alpha * p_next)
        f_act = params.kappa * Q_act - params.delta * M
        lhs_bellman = (p_next - params.c) * Q_act + dV_active * f_act + eta * (I_theta @ V_new)
        rhs_bellman = eff_disc * V_new
        res_bellman = float(np.max(np.abs(lhs_bellman - rhs_bellman)))

        p_diff = float(np.max(np.abs(p_next - p)))
        v_diff = float(np.max(np.abs(V_new - V)))
        V = V_new
        p = p_next
        residual = res_bellman
        if res_bellman < tol and v_diff < 1e-9:
            converged = True
            break

    # Extract final drift, steady states, and Skiba threshold M_S
    Q_opt = Qpot * np.exp(-params.alpha * p)
    f_opt = params.kappa * Q_opt - params.delta * M
    sm_gap = params.delta * M

    # Find zero crossings of f_opt(M)
    crossings: List[Dict[str, object]] = []
    for i in range(N):
        if f_opt[i] == 0.0:
            crossings.append({"M": float(M[i]), "kind": "exact", "idx": i})
        elif f_opt[i] * f_opt[i + 1] < 0.0:
            # Linear interpolation for subgrid root (smooth branches); subgrid kink intersection for Skiba jump
            if abs(p[i + 1] - p[i]) > 0.05 and f_opt[i] < 0 and f_opt[i + 1] > 0:
                s_L = (V[i] - V[max(i - 1, 0)]) / dM if i >= 1 else (V[i + 1] - V[i]) / dM
                s_C = (V[i + 1] - V[i]) / dM
                s_R = (V[min(i + 2, N)] - V[i + 1]) / dM if i + 2 <= N else s_C
                denom_kink = s_L - s_R
                if abs(denom_kink) > 1e-12:
                    frac = float(np.clip((s_C - s_R) / denom_kink, 0.0, 1.0))
                else:
                    frac = 0.5
                M_cross = float(M[i] + frac * dM)
                kind = "skiba_jump_up"
            elif abs(p[i + 1] - p[i]) > 0.05:
                M_cross = 0.5 * (float(M[i]) + float(M[i + 1]))
                kind = "jump"
            else:
                frac = -f_opt[i] / (f_opt[i + 1] - f_opt[i])
                M_cross = float(M[i] + frac * dM)
                kind = "attractor" if f_opt[i] > 0 and f_opt[i + 1] < 0 else "repeller"
            crossings.append({"M": M_cross, "kind": kind, "idx": i, "dp": float(p[i + 1] - p[i])})

    skiba_pts = [c["M"] for c in crossings if c["kind"] in ("skiba_jump_up", "repeller")]
    attractors = [c["M"] for c in crossings if c["kind"] == "attractor"]
    M_S = float(skiba_pts[0]) if skiba_pts else None

    min_p = float(np.min(p))
    below_cost_frac = float(np.mean(p < params.c))

    return {
        "eta": eta,
        "theta": theta,
        "N": N,
        "linear_majorant": linear_majorant,
        "converged": converged,
        "n_iter": n_iter,
        "bellman_residual": residual,
        "M_S": M_S,
        "attractors": attractors,
        "crossings": crossings,
        "min_price": min_p,
        "below_marginal_cost": bool(min_p < params.c),
        "below_cost_domain_share": below_cost_frac,
        "V0": float(V[0]),
        "V_mid": float(V[N // 2]),
        "V_max": float(V[-1]),
        # Arrays returned separately when needed
        "_arrays": {"M": M, "V": V, "p": p, "Q": Q_opt, "f": f_opt, "dV": dV_active},
    }


def main() -> None:
    params = HJBParams()
    # Secant gravity number G_sec = kappa * g_max / (2 * delta * K_M) * D(p_myopic)
    p_myopic = params.c + 1.0 / params.alpha
    g_sec_full = (params.kappa * params.g_max) / (2.0 * params.delta * params.K_M)
    g_sec_myopic = g_sec_full * math.exp(-params.alpha * p_myopic)

    print(f"Baseline HJB parameters: {asdict(params)}")
    print(f"Myopic monopoly price p_myopic={p_myopic:.4f}, G_sec(p=0)={g_sec_full:.4f}, G_sec(p_myopic)={g_sec_myopic:.4f}")

    # 1. Grid refinement & Richardson extrapolation check in interior bistable Skiba regime
    grid_check = []
    richardson_summary = []
    for eta_chk, th_chk in ((0.20, 0.0), (0.24, 0.5)):
        vals_ms = []
        for n_grid in (400, 800, 1600):
            res = solve_hjb_upwind(params, eta=eta_chk, theta=th_chk, N=n_grid)
            res_clean = {k: v for k, v in res.items() if k != "_arrays"}
            grid_check.append(res_clean)
            vals_ms.append(res["M_S"])
            print(
                f"Grid (eta={eta_chk:.2f}, th={th_chk:.1f}) N={n_grid:4d}: "
                f"conv={res['converged']} it={res['n_iter']} res={res['bellman_residual']:.2e} "
                f"M_S={res['M_S']} attractors={[round(a,4) for a in res['attractors']]} "
                f"min_p={res['min_price']:.4f} (< c={params.c}: {res['below_marginal_cost']})"
            )
        if all(v is not None for v in vals_ms):
            d1, d2 = abs(vals_ms[0] - vals_ms[1]), abs(vals_ms[1] - vals_ms[2])
            obs_order = math.log2(d1 / d2) if d2 > 1e-12 else 1.0
            rich_lim = vals_ms[2] + (vals_ms[2] - vals_ms[1]) / max(2.0 ** max(obs_order, 0.5) - 1.0, 1.0)
            richardson_summary.append({
                "eta": eta_chk, "theta": th_chk,
                "M_S_400": vals_ms[0], "M_S_800": vals_ms[1], "M_S_1600": vals_ms[2],
                "observed_order_p": round(obs_order, 3),
                "richardson_limit": round(rich_lim, 6),
            })
            print(f"  Richardson M_S (eta={eta_chk:.2f}, th={th_chk:.1f}): {vals_ms[0]:.5f} -> {vals_ms[1]:.5f} -> {vals_ms[2]:.5f} | order={obs_order:.2f}, lim={rich_lim:.5f}")

    # 2. Equivalence under theta=0: M_S(eta, theta=0) at r vs M_S(eta=0) at r_eff = r + eta
    total_exit_r_equiv = []
    for eta_val in (0.00, 0.04, 0.08, 0.12, 0.16, 0.20, 0.24):
        res_eta = solve_hjb_upwind(params, eta=eta_val, theta=0.0, N=800)
        p_shifted = HJBParams(**{**asdict(params), "r": params.r + eta_val})
        res_r = solve_hjb_upwind(p_shifted, eta=0.0, theta=0.0, N=800)
        # Note V_0=0 shift: (r+eta)V(M) - eta V(0) vs r_eff V_shift: constant difference eta*V(0)/(r+eta)
        diff_M_S = (
            abs(res_eta["M_S"] - res_r["M_S"])
            if res_eta["M_S"] is not None and res_r["M_S"] is not None
            else None
        )
        total_exit_r_equiv.append({
            "eta": eta_val,
            "M_S_hazard": res_eta["M_S"],
            "M_S_discount_shifted": res_r["M_S"],
            "abs_diff_M_S": diff_M_S,
            "V_offset_theoretical": eta_val * res_eta["V0"] / (params.r + eta_val) if (params.r + eta_val) > 0 else 0.0,
            "V_diff_Mmid": float(res_eta["_arrays"]["V"][400] - res_r["_arrays"]["V"][400]),
        })

    # 3. Sweep eta across theta in {0.0, 0.3, 0.5, 0.7} to examine M_S(eta, theta)
    eta_grid = [0.00, 0.02, 0.04, 0.06, 0.08, 0.10, 0.12, 0.16, 0.20, 0.24, 0.28, 0.35]
    theta_grid = [0.0, 0.3, 0.5, 0.7, 0.8]
    sweep_results: Dict[str, List[Dict[str, object]]] = {}
    summary_slopes: Dict[str, Dict[str, object]] = {}

    # Also test sharper Hill saturation regime: low K_M relative to M_H so theta*M_H remains in Hill plateau
    params_sharp = HJBParams(r=0.03, delta=0.22, alpha=0.55, c=1.50, F0=0.02, g_max=5.20, K_M=1.60, kappa=1.15, M_max=28.0)

    baseline_profiles = {}
    for label, prm in [("baseline", params), ("sharp_hill", params_sharp)]:
        sweep_results[label] = []
        summary_slopes[label] = {}
        print(f"\n--- Sweep [{label}] ---")
        for th in theta_grid:
            ms_vals = []
            for et in eta_grid:
                r_sol = solve_hjb_upwind(prm, eta=et, theta=th, N=800)
                clean = {k: v for k, v in r_sol.items() if k != "_arrays"}
                clean["regime"] = label
                sweep_results[label].append(clean)
                ms_vals.append((et, r_sol["M_S"], r_sol["attractors"], r_sol["min_price"]))
                if label == "baseline" and ((th == 0.0 and et in (0.0, 0.08, 0.16, 0.24)) or (th in (0.3, 0.5) and et in (0.16, 0.24))):
                    arr = r_sol["_arrays"]
                    key = f"th{th}_eta{et:.2f}"
                    # Downsample to 181 points for compact JSON
                    step = 4
                    baseline_profiles[key] = {
                        "eta": et,
                        "theta": th,
                        "M_S": r_sol["M_S"],
                        "attractors": r_sol["attractors"],
                        "M": np.round(arr["M"][::step], 5).tolist(),
                        "V": np.round(arr["V"][::step], 6).tolist(),
                        "p": np.round(arr["p"][::step], 6).tolist(),
                        "f": np.round(arr["f"][::step], 6).tolist(),
                        "dV": np.round(arr["dV"][::step], 6).tolist(),
                    }
            valid = [(e, m) for e, m, _, _ in ms_vals if m is not None]
            diffs = [valid[k + 1][1] - valid[k][1] for k in range(len(valid) - 1)]
            has_reversal = any(d < -1e-6 for d in diffs)
            summary_slopes[label][f"theta_{th}"] = {
                "valid_points": len(valid),
                "M_S_start": valid[0][1] if valid else None,
                "M_S_end": valid[-1][1] if valid else None,
                "min_step_dMS": float(min(diffs)) if diffs else None,
                "max_step_dMS": float(max(diffs)) if diffs else None,
                "reversal_detected": has_reversal,
                "eta_ms_pairs": [(e, m) for e, m in valid],
            }
            print(
                f"  theta={th:.1f}: valid_bistable={len(valid)}/{len(eta_grid)} "
                f"M_S[0]={valid[0][1] if valid else None} -> M_S[-1]={valid[-1][1] if valid else None} "
                f"min_step={min(diffs) if diffs else None} reversal={has_reversal}"
            )

    # 4. Kamke Linear Majorant Dominance Verification
    # Note: In linear majorant model, Q_pot^lin(M) = F0 + (g_max/(2*K_M))*M dominates Q_pot(M) for all M >= 0.
    # For M_max finite growth to hold (inward boundary at top or bounded spectral growth), use r_eff + delta > kappa * g_sec * exp(-alpha * p_min),
    # or check strictly larger discounting r_kamke or closed-form Kamke linear HJB under (eta, theta) where f_top < 0!
    kamke_checks = []
    # Check under high M_max or parameter where secant inflow is dominated by depreciation at optimal price:
    # Actually at p >= c + 1/alpha - kappa*psi, verify whether linear majorant has contraction r + delta > kappa * g_sec * D(p)
    params_kamke_ok = HJBParams(r=0.18, delta=0.55, alpha=0.60, c=1.45, F0=0.03, g_max=1.60, K_M=2.60, kappa=1.15, M_max=26.0)
    # Also check baseline parameter with higher M_max so linearized drift is bounded at top
    # Wait: at p = 0, kappa * g_sec = 1.15 * (4/6) = 0.7667 > delta = 0.20, which means at p=0 linear M could grow forever UNLESS bounded by delta_eff or r > lambda_max.
    # Wait: what is the analytical Kamke linear majorant PV bound for ANY nonlinear trajectory when r_net = r + delta - kappa * g_sec * D(0) > 0?
    # For params_kamke_ok: kappa * g_sec = 1.15 * 0.25 = 0.2875 < delta = 0.42! Still allows rich nonlinear dynamics OR test marginal pricing!
    # Even better: evaluate at the baseline params with M_max=18, what is the Kamke upper bound using Theta-Resolvent on (M, Q)?
    for et in (0.0, 0.08, 0.16):
        gaps_by_n = {}
        for ng in (400, 800, 1600):
            sol_nl = solve_hjb_upwind(params_kamke_ok, eta=et, theta=0.5, N=ng, linear_majorant=False)
            sol_km = solve_hjb_upwind(params_kamke_ok, eta=et, theta=0.5, N=ng, linear_majorant=True)
            V_nl = sol_nl["_arrays"]["V"]
            V_km = sol_km["_arrays"]["V"]
            gaps_by_n[ng] = (float(np.min(V_km - V_nl)), float(V_nl[0]), float(V_km[0]), float(V_nl[-1]), float(V_km[-1]))
        g4, g8, g16 = gaps_by_n[400][0], gaps_by_n[800][0], gaps_by_n[1600][0]
        # Richardson extrapolation for linear-in-h scheme (expected O(h))
        lim_gap = 2.0 * g16 - g8
        _, vnl0, vkm0, vnl_e, vkm_e = gaps_by_n[800]
        kamke_checks.append({
            "eta": et,
            "theta": 0.5,
            "nonlinear_M_max": float(params_kamke_ok.M_max),
            "V_nl_0": vnl0,
            "V_km_0": vkm0,
            "V_nl_end": vnl_e,
            "V_km_end": vkm_e,
            "min_gap_N400": g4,
            "min_gap_N800": g8,
            "min_gap_N1600": g16,
            "min_pointwise_gap_Vkm_minus_Vnl": g8,
            "richardson_limit_gap": lim_gap,
            "dominates_everywhere": bool(min(g4, g8, g16, lim_gap) > 0.0),
        })
        print(f"Kamke dominance check (eta={et:.2f}, th=0.5): N400={g4:.6e}, N800={g8:.6e}, N1600={g16:.6e}, Rich_lim={lim_gap:.6e}")

    # Check Theorem 1 exact analytical PV bound on baseline params using profit envelope:
    # Even when baseline at p=0 has kappa*g_sec > delta, at high M optimal p* stays near myopic p_myop (because V'(M) decays!),
    # or closed-form Theta-Resolvent holds under linearized policy D(p_floor)! Let's compute both in JSON.

    out_dir = Path("business-gravity-field/paper/data")
    out_dir.mkdir(parents=True, exist_ok=True)
    out_path = out_dir / "hjb_skiba_results.json"
    payload = {
        "params_baseline": asdict(params),
        "params_sharp_hill": asdict(params_sharp),
        "params_kamke_contractive": asdict(params_kamke_ok),
        "g_sec_full": g_sec_full,
        "g_sec_myopic": g_sec_myopic,
        "grid_refinement": grid_check,
        "richardson_skiba": richardson_summary,
        "total_exit_r_vs_eta_equivalence": total_exit_r_equiv,
        "sweep_results": sweep_results,
        "summary_slopes": summary_slopes,
        "baseline_profiles": baseline_profiles,
        "kamke_dominance_checks": kamke_checks,
    }
    out_path.write_text(json.dumps(payload, indent=2) + "\n")
    print(f"Saved HJB solver results to {out_path}")


if __name__ == "__main__":
    main()
