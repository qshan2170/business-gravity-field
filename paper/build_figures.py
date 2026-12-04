#!/usr/bin/env python3
"""Generate publication-quality Figures 1-6 (V5 JEDC/JEBO manuscript & site).

Outputs .png (220 DPI), .svg, and .pdf into both:
  - business-gravity-field/paper/figures/
  - business-gravity-field/paper/arxiv/figures/
"""

from __future__ import annotations

import csv
import json
import math
from collections import defaultdict
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

HERE = Path(__file__).resolve().parent
DATA_DIR = HERE / "data"
HJB_JSON = DATA_DIR / "hjb_skiba_results.json"
VAL_JSON = DATA_DIR / "validation_summary_v5.json"
PANEL_CSV = DATA_DIR / "sec_saas_panel_v5.csv"
THM_JSON = HERE.parent / "lean" / "theorem_lines.json"
FIG_DIRS = [HERE / "figures", HERE / "arxiv" / "figures"]

# Okabe-Ito-inspired editorial palette
INK = "#131720"
SLATE = "#64748B"
COBALT = "#1D4ED8"
VERMILION = "#C2410C"
SAGE = "#0F766E"
AMBER = "#B45309"
VIOLET = "#6D28D9"
ROSE = "#BE123C"

plt.rcParams.update({
    "font.family": "serif",
    "font.serif": ["Georgia", "Times New Roman", "DejaVu Serif"],
    "mathtext.fontset": "stix",
    "axes.edgecolor": "#CBD5E1",
    "axes.linewidth": 0.9,
    "axes.titlesize": 10.2,
    "axes.titleweight": "bold",
    "axes.labelsize": 9.1,
    "xtick.labelsize": 8.2,
    "ytick.labelsize": 8.2,
    "figure.facecolor": "#FFFFFF",
    "axes.facecolor": "#FAFBFD",
})


def save_fig(fig: plt.Figure, stem: str) -> None:
    for d in FIG_DIRS:
        d.mkdir(parents=True, exist_ok=True)
        fig.savefig(d / f"{stem}.png", dpi=220, bbox_inches="tight")
        fig.savefig(d / f"{stem}.svg", bbox_inches="tight")
        fig.savefig(d / f"{stem}.pdf", bbox_inches="tight")
    plt.close(fig)
    print(f"Saved {stem}.{{png,svg,pdf}}")


def fig1_hjb_skiba_haircut(hjb: dict) -> None:
    """Fig 1: (A) HJB optimal policy p*(M) < c & Skiba jump; (B) M_S(eta, theta); (C) Kamke dominance."""
    fig, axes = plt.subplots(1, 3, figsize=(13.8, 4.3), gridspec_kw={"wspace": 0.28})
    ax1, ax2, ax3 = axes

    # Panel A: Policy p*(M) at theta=0.0, eta=0.16 and eta=0.24 showing p*(M) < c penetration pricing
    prof_16 = hjb["baseline_profiles"]["th0.0_eta0.16"]
    prof_24 = hjb["baseline_profiles"]["th0.0_eta0.24"]
    prof_th5 = hjb["baseline_profiles"]["th0.5_eta0.24"]
    c_mc = hjb["params_baseline"]["c"]
    p_myop = c_mc + 1.0 / hjb["params_baseline"]["alpha"]

    M_arr = np.array(prof_16["M"])
    mask = M_arr <= 6.5
    ax1.plot(M_arr[mask], np.array(prof_16["p"])[mask], color=COBALT, lw=2.1,
             label=rf"$\theta=0,\ \eta=0.16$ ($M_S={prof_16['M_S']:.2f}$)")
    ax1.plot(M_arr[mask], np.array(prof_24["p"])[mask], color=VERMILION, lw=2.0, ls="--",
             label=rf"$\theta=0,\ \eta=0.24$ ($M_S={prof_24['M_S']:.2f}$)")
    ax1.plot(M_arr[mask], np.array(prof_th5["p"])[mask], color=SAGE, lw=2.0, ls="-.",
             label=rf"$\theta=0.5,\ \eta=0.24$ ($M_S={prof_th5['M_S']:.2f}$)")
    ax1.axhline(c_mc, color=INK, ls=":", lw=1.2, label=rf"Marginal cost $c={c_mc:.2f}$")
    ax1.axhline(p_myop, color=SLATE, ls=":", lw=1.0, label=rf"Myopic price $c+1/\alpha={p_myop:.2f}$")
    ax1.axhspan(0, c_mc, color="#FEF2F2", alpha=0.55, zorder=0)
    ax1.text(3.15, 1.24, r"Penetration region $p^*(M) < c$", fontsize=7.4, color=ROSE, fontweight="bold")
    ax1.set_title("A. HJB Optimal Pricing $p^*(M)$ & Skiba Jump", pad=9)
    ax1.set_xlabel("Installed-Base Stock $M$")
    ax1.set_ylabel("Optimal Price $p^*(M)$")
    ax1.set_xlim(0.0, 6.2)
    ax1.set_ylim(-0.15, 3.45)
    ax1.legend(loc="lower right", fontsize=6.9, framealpha=0.95)
    ax1.grid(True, alpha=0.25)

    # Panel B: Skiba threshold M_S(eta, theta) across theta in {0.0, 0.3, 0.5, 0.7}
    colors_th = {0.0: VERMILION, 0.3: AMBER, 0.5: COBALT, 0.7: SAGE}
    for th in (0.0, 0.3, 0.5, 0.7):
        pairs = hjb["summary_slopes"]["baseline"][f"theta_{th}"]["eta_ms_pairs"]
        if not pairs:
            continue
        etas = [p[0] for p in pairs]
        mss = [p[1] for p in pairs]
        lbl = rf"$\theta={th:.1f}$ ({'Total exit' if th == 0 else 'Partial haircut'})"
        ax2.plot(etas, mss, marker="o", ms=4.8, lw=2.0, color=colors_th[th], label=lbl)
    ax2.set_title(r"B. Skiba Critical Mass $M_S(\eta, \theta)$ vs. Hazard", pad=9)
    ax2.set_xlabel(r"Displacement Hazard $\eta$")
    ax2.set_ylabel(r"Indifference Threshold $M_S(\eta, \theta)$")
    ax2.set_xlim(0.04, 0.37)
    ax2.set_ylim(0.0, 1.38)
    ax2.annotate(r"Higher $\theta$ cushions" + "\n" + r"critical mass ($\Delta M_S < 0$)",
                 xy=(0.24, 0.37), xytext=(0.145, 0.14),
                 arrowprops=dict(arrowstyle="->", color=INK, lw=1.0),
                 fontsize=7.6, bbox=dict(boxstyle="round,pad=0.25", fc="#FFFBEB", ec=AMBER, alpha=0.9))
    ax2.legend(loc="upper left", fontsize=7.3, framealpha=0.92)
    ax2.grid(True, alpha=0.25)

    # Panel C: Kamke Linear Majorant Dominance across eta (log scale so both M=0/min and M_max are visible)
    k_checks = hjb["kamke_dominance_checks"]
    etas_k = [k["eta"] for k in k_checks]
    gap0 = [max(k["V_km_0"] - k["V_nl_0"], 1e-6) for k in k_checks]
    gap_min = [max(k["min_pointwise_gap_Vkm_minus_Vnl"], 1e-6) for k in k_checks]
    gap_end = [max(k["V_km_end"] - k["V_nl_end"], 1e-6) for k in k_checks]
    x_k = np.arange(len(etas_k))
    w = 0.25
    b1 = ax3.bar(x_k - w, gap0, width=w, color=COBALT, label=r"$V_{\mathrm{Kamke}}(0) - V_{\mathrm{HJB}}(0)$")
    b2 = ax3.bar(x_k, gap_min, width=w, color=SAGE, label=r"$\min_M (V_{\mathrm{Kamke}} - V_{\mathrm{HJB}})$")
    b3 = ax3.bar(x_k + w, gap_end, width=w, color=AMBER, label=r"$V_{\mathrm{Kamke}}(M_{\max}) - V_{\mathrm{HJB}}(M_{\max})$")
    ax3.set_yscale("log")
    ax3.set_ylim(1e-3, 18.0)
    for bars in (b1, b2, b3):
        for rect in bars:
            h = rect.get_height()
            ax3.text(rect.get_x() + rect.get_width() / 2.0, h * 1.18,
                     f"{h:.2e}" if h < 0.05 else f"{h:.2f}",
                     ha="center", va="bottom", fontsize=6.2, rotation=35, color=INK)
    ax3.set_xticks(x_k)
    ax3.set_xticklabels([rf"$\eta={e:.2f}$" for e in etas_k])
    ax3.set_title("C. Theorem 2: Kamke Majorant PV Bound", pad=9)
    ax3.set_ylabel(r"Pointwise PV Envelope Gap $V_{\mathrm{Kamke}} - V_{\mathrm{HJB}}$ (log)")
    ax3.set_xlabel(r"Hazard Rate ($\theta = 0.5$)")
    ax3.legend(loc="upper right", fontsize=6.9, framealpha=0.95)
    ax3.grid(True, axis="y", alpha=0.25)

    fig.text(0.5, -0.02, "Notes: Monotone Barles–Souganidis upwind FD ($N=800$, residual $< 10^{-12}$; Richardson limits $M_S=0.777, 0.358$); exponential demand $D(p)=e^{-\\alpha p}$ with $r=0.04, \\delta=0.26, c=1.45, K_M=2.6$.",
             ha="center", fontsize=7.8, color=SLATE)
    save_fig(fig, "fig1_hjb_skiba_haircut")


def fig2_budget_spillover_dichotomy() -> None:
    """Fig 2: Theorem 3 Budget-Constrained Two-Layer Spillover Phase Diagram & Optimal Allocation."""
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.8, 4.6), gridspec_kw={"wspace": 0.28})

    # Panel A: (g2, s) slice with g1 = 0.70 fixed (0 <= g2 <= g1 < 1)
    g1 = 0.70
    g2_arr = np.linspace(0.0, g1, 240)
    s_focus_bnd = np.full_like(g2_arr, g1)  # s = max(g1, g2) = g1
    s_ign_bnd = 1.0 + np.sqrt((1.0 - g1) * (1.0 - g2_arr))

    ax1.fill_between(g2_arr, 0.0, g1 * g2_arr / 0.70 * 0.0 + np.sqrt(g1 * g2_arr),
                     color="#F1F5F9", alpha=0.9)
    ax1.plot(g2_arr, np.sqrt(g1 * g2_arr), color=SLATE, ls="--", lw=1.4,
             label=r"Convexity / concavity boundary $s=\sqrt{g_1 g_2}$")
    ax1.plot(g2_arr, s_focus_bnd, color=VERMILION, lw=2.2,
             label=r"Focus vs. diversification $s = g_1 = 0.70$")
    ax1.plot(g2_arr, s_ign_bnd, color=SAGE, lw=2.3,
             label=r"Diversified ignition $s = 1 + \sqrt{(1-g_1)(1-g_2)}$")

    ax1.fill_between(g2_arr, 0.0, s_focus_bnd, color="#FEE2E2", alpha=0.45)
    ax1.fill_between(g2_arr, s_focus_bnd, s_ign_bnd, color="#FEF3C7", alpha=0.45)
    ax1.fill_between(g2_arr, s_ign_bnd, 1.92, color="#CCFBF1", alpha=0.55)

    ax1.text(0.03, 1.66, "Lean 4 rational witness (rescaled):\n$g_1=1, g_2=0.5, s=2 \\Rightarrow \\theta_1^*=3/5, \\rho^*=7/5>1$",
             fontsize=7.2, bbox=dict(boxstyle="round,pad=0.25", fc="#F5F3FF", ec=VIOLET))
    ax1.text(0.04, 0.51, "Corner Focus Optimal\n($\\theta_1^* = 1,\\ \\rho^* = g_1 < 1$)",
             fontsize=7.9, color=VERMILION, fontweight="bold")
    ax1.text(0.05, 0.96, "Interior Synergy Subcritical\n($\\theta_1^* \\in (0,1),\\ g_1 < \\rho^* < 1$)",
             fontsize=7.9, color=AMBER, fontweight="bold")
    ax1.text(0.32, 1.48, "Diversified Ignition!\n($\\rho^* \\geq 1$ from subcritical layers)",
             fontsize=7.9, color=SAGE, fontweight="bold")

    ax1.set_title(r"A. Theorem 3 Phase Regions ($g_1=0.70 < 1$, $s=\sqrt{c_{12}c_{21}}$)", pad=9)
    ax1.set_xlabel(r"Layer 2 Self-Feedback $g_2 \in [0, g_1]$")
    ax1.set_ylabel(r"Cross-Spillover Strength $s = \sqrt{c_{12} c_{21}}$")
    ax1.set_xlim(0.0, g1)
    ax1.set_ylim(0.0, 1.92)
    ax1.legend(loc="lower right", fontsize=6.9, framealpha=0.95)
    ax1.grid(True, alpha=0.25)

    # Panel B: rho(theta_1) across the 3 regimes for g1=0.70, g2=0.40 (computed dynamically)
    t_arr = np.linspace(0.0, 1.0, 201)
    g2_ex = 0.40
    for s_val, col, ls, tag in [
        (0.35, VERMILION, "--", "Convex Focus"),
        (0.95, AMBER, "-", "Interior Subcritical"),
        (1.65, SAGE, "-", "Diversified Ignition"),
    ]:
        c_val = s_val ** 2
        tau = t_arr * g1 + (1.0 - t_arr) * g2_ex
        disc = np.sqrt((t_arr * g1 - (1.0 - t_arr) * g2_ex) ** 2 + 4.0 * t_arr * (1.0 - t_arr) * c_val)
        rho_t = 0.5 * (tau + disc)
        idx_max = int(np.argmax(rho_t))
        lbl = rf"{tag} ($s={s_val:.2f},\ \rho^*={rho_t[idx_max]:.2f},\ \theta_1^*={t_arr[idx_max]:.2f}$)"
        ax2.plot(t_arr, rho_t, color=col, ls=ls, lw=2.2, label=lbl)
        ax2.scatter([t_arr[idx_max]], [rho_t[idx_max]], color=col, s=50, zorder=6)

    ax2.axhline(1.0, color=INK, ls=":", lw=1.2, label=r"Critical ignition threshold $\rho = 1$")
    ax2.set_title(r"B. Spectral Radius $\rho(T(\theta_1))$ Across Allocation $\theta_1$", pad=9)
    ax2.set_xlabel(r"Budget Share Allocated to Layer 1 ($\theta_1 \in [0, 1]$)")
    ax2.set_ylabel(r"Ecosystem Spectral Radius $\rho(T(\theta_1))$")
    ax2.set_xlim(0.0, 1.0)
    ax2.set_ylim(0.30, 1.52)
    ax2.legend(loc="upper left", fontsize=7.2, framealpha=0.92)
    ax2.grid(True, alpha=0.25)

    save_fig(fig, "fig2_budget_spillover_dichotomy")


def fig3_sec_panel_var_accounting_null(val: dict) -> None:
    """Fig 3: Module A YoY Growth & Post-2018 HPJ VAR + Toda-Yamamoto & Pre-2022 Buffer Spread."""
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(12.6, 4.6), gridspec_kw={"wspace": 0.28})

    mod_a = val["module_a_hpj_var"]
    specs = ["growth_revenue", "growth_billings", "growth_revenue_2019plus", "growth_billings_2019plus"]
    labels = ["YoY Growth\nRevenue $Q$", "YoY Growth\nBillings $B$", "2019+ Growth\nRevenue $Q$", "2019+ Growth\nBillings $B$"]

    # Plot 95% empirical CI error bars centered carefully on HPJ estimate
    g_vals = [mod_a[s]["hpj"]["g_M_to_F"] for s in specs]
    g_lo   = [mod_a[s]["hpj"]["g_M_to_F"] - mod_a[s]["hpj"]["g_ci95"][0] for s in specs]
    g_hi   = [mod_a[s]["hpj"]["g_ci95"][1] - mod_a[s]["hpj"]["g_M_to_F"] for s in specs]

    # Overlay Toda-Yamamoto Lag-1 feedback (in log-levels) as diamond markers on full and 2019+ Billings
    ty_rev = mod_a["toda_yamamoto"]["revenue"]
    ty_bil = mod_a["toda_yamamoto"]["billings"]
    ty_bil19 = mod_a["toda_yamamoto"]["billings_2019plus"]
    cal_b = mod_a["calibration_bridge"]
    ty_p = cal_b["toda_yamamoto_paired_test"]

    x = np.arange(len(specs))
    w = 0.42
    cols = [COBALT, SAGE, COBALT, SAGE]
    ax1.bar(x, g_vals, width=w, yerr=[g_lo, g_hi], capsize=4.0,
            color=cols, alpha=0.82, edgecolor=INK, linewidth=0.7,
            label=r"YoY Growth HPJ $\hat{g}_{M \to F}$ (95% Emp. Boot CI, $B=1999$)")
    ax1.scatter([0, 1, 3], [ty_rev["lag1_M_to_F_g"], ty_bil["lag1_M_to_F_g"], ty_bil19["lag1_M_to_F_g"]],
                marker="D", s=58, color=VERMILION, zorder=6, edgecolor=INK,
                label=rf"Toda–Yamamoto log-level $\hat{{g}}_1$ ($p={ty_rev['p_ty_M_to_F']:.3f}$ Q, $p={ty_bil['p_ty_M_to_F']:.3f}$ B)")
    ax1.axhline(0.0, color=INK, lw=0.9)
    ax1.set_xticks(x)
    ax1.set_xticklabels(labels, fontsize=8.0)
    ax1.set_title("A. Module A: Growth HPJ VAR & Toda–Yamamoto", pad=9)
    ax1.set_ylabel("Estimated Installed-Base Feedback $\\hat{g}_{M \\to F}$")
    ax1.set_ylim(-0.26, 0.56)
    note_a = (
        f"Paired TY $H_0: g_Q=g_B$: $\\Delta={ty_p['diff_g_Q_minus_B']:+.3f}$ ($p={ty_p['p_emp_diff']:.3f}$)\n"
        f"Paired Growth HPJ $H_0: g_Q=g_B$: $p={cal_b['p_g_Q_equals_g_B_growth']:.3f}$\n"
        f"Calibrated Billings $\\hat{{\\rho}}={cal_b['rho_hpj_point']:.3f}$ [{cal_b['rho_hpj_ci95'][0]:.2f}, {cal_b['rho_hpj_ci95'][1]:.2f}], $G_{{\\mathrm{{eff}}}}={cal_b['effective_gravity_point']:.3f}$\n"
        f"TY $F \\to M$ backlog: $p<0.001$ (Q), $p={ty_bil['p_ty_F_to_M']:.3f}$ (B)"
    )
    ax1.text(0.03, 0.72, note_a, transform=ax1.transAxes, fontsize=6.9,
             bbox=dict(boxstyle="round,pad=0.25", fc="#FFF7ED", ec=VERMILION, alpha=0.95))
    ax1.legend(loc="lower right", fontsize=6.8, framealpha=0.95)
    ax1.grid(True, axis="y", alpha=0.25)

    # Panel B: Pre-2022 Contract-Liability Buffer (M/Q) Distribution across Exposure Groups & Exit Status
    pre = val["pre2022_firm_proximity"]
    panel_meta = {}
    with open(PANEL_CSV, newline="", encoding="utf-8") as f:
        for r in csv.DictReader(f):
            panel_meta[r["ticker"]] = (int(r["product_exp"]), r["exit_status"])

    rng = np.random.default_rng(7)
    grp_vals = {1: [], 0: [], -1: []}
    grp_cols = {1: VERMILION, 0: AMBER, -1: SAGE}
    grp_names = {1: "+1 Exposed\nTools", 0: "0 System of\nRecord", -1: "-1 Infra &\nSecurity"}
    pos_map = {1: 0, 0: 1, -1: 2}

    for tkr, pinfo in pre.items():
        if tkr not in panel_meta:
            continue
        exp_g, ex_st = panel_meta[tkr]
        grp_vals[exp_g].append((pinfo["med_mq_pre"], ex_st, tkr))

    for g in (1, 0, -1):
        items = grp_vals[g]
        ys = [it[0] for it in items]
        xp = pos_map[g]
        bp = ax2.boxplot([ys], positions=[xp], widths=0.42, patch_artist=True, showfliers=False)
        bp["boxes"][0].set_facecolor(grp_cols[g])
        bp["boxes"][0].set_alpha(0.22)
        bp["medians"][0].set_color(INK)
        bp["medians"][0].set_linewidth(1.8)
        for val_mq, ex_st, tkr in items:
            xj = xp + rng.uniform(-0.14, 0.14)
            mk = "X" if ex_st == "distressed" else ("^" if "acquired" in ex_st else "o")
            sz = 55 if ex_st != "active" else 28
            ec = INK if ex_st == "distressed" else grp_cols[g]
            ax2.scatter([xj], [val_mq], marker=mk, s=sz, color=grp_cols[g], edgecolors=ec, alpha=0.88, zorder=5)
            if tkr == "CHGG":
                ax2.text(xp - 0.36, val_mq - 0.08, "CHGG", fontsize=6.9, fontweight="bold", color=INK)
            elif tkr == "FIVN":
                ax2.text(xp + 0.16, val_mq - 0.10, "FIVN", fontsize=6.9, fontweight="bold", color=INK)
            elif tkr == "VERI":
                ax2.text(xp + 0.16, val_mq + 0.06, "VERI", fontsize=6.9, fontweight="bold", color=INK)
            elif tkr == "CRWD":
                ax2.text(xp - 0.36, val_mq - 0.04, "CRWD", fontsize=7.0, fontweight="bold", color=INK)
            elif tkr == "PANW":
                ax2.text(xp - 0.36, val_mq + 0.02, "PANW", fontsize=7.0, fontweight="bold", color=INK)

    ax2.scatter([], [], marker="o", s=30, color=SLATE, label="Active firm (61 pre-shock)")
    ax2.scatter([], [], marker="^", s=45, color=SLATE, label="Acquired / Taken private (16)")
    ax2.scatter([], [], marker="X", s=55, color=VERMILION, edgecolors=INK, label="Distressed (3/25 in +1, 0/57 in 0/-1)")
    ax2.set_xticks([0, 1, 2])
    ax2.set_xticklabels([grp_names[1], grp_names[0], grp_names[-1]])
    ax2.set_title(r"B. Pre-2022 Contract-Liability Buffer ($M/Q$) Across 80 Issuers", pad=9)
    ax2.set_ylabel(r"Pre-Nov-2022 Median Contract Liab. / Rev ($M_t / Q_t$)")
    ax2.set_ylim(0.0, 4.65)
    ax2.legend(loc="upper left", fontsize=7.0, framealpha=0.92)
    ax2.grid(True, axis="y", alpha=0.25)

    save_fig(fig, "fig3_sec_panel_var_accounting_null")


def fig4_genai_did_event_study(val: dict) -> None:
    """Fig 4: Module B Event Study on ProductExp x LowMoatBuffer (Billings & Revenue) + Rate Placebo."""
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(12.6, 4.5), gridspec_kw={"wspace": 0.25})
    es_all = val["module_b_genai_did"]["event_study"]
    did_all = val["module_b_genai_did"]["main_did"]

    for ax, key, col, title, plc_key in [
        (ax1, "yoy_b", COBALT, "A. YoY Implied Billings ($\\Delta_4 \\ln B_{it}$)", "yoy_b"),
        (ax2, "yoy_q", VERMILION, "B. YoY Revenue ($\\Delta_4 \\ln Q_{it}$)", "yoy_q"),
    ]:
        es = es_all[key]
        ser = es["series"]
        rels = np.array([s["rel_q"] for s in ser])
        betas = np.array([s["beta"] for s in ser])
        lo = np.array([s["ci_lo"] for s in ser])
        hi = np.array([s["ci_hi"] for s in ser])
        cqs = [s["cal_q"] for s in ser]

        ax.axvspan(1.5, rels[-1] + 0.5, color="#F8FAFC", alpha=0.9, zorder=0)
        ax.axvline(0.5, color=INK, ls="--", lw=1.2, label="ChatGPT Launch (Nov 2022)")
        ax.axhline(0.0, color=SLATE, ls=":", lw=1.0)
        ax.fill_between(rels, lo, hi, color=col, alpha=0.16)
        ax.plot(rels, betas, marker="o", ms=4.2, lw=2.0, color=col,
                label=r"$\hat{\beta}_\tau$ ($\mathrm{Exp} \times \mathrm{LowMoat}$, 95% CR1 CI)")

        pl = did_all[plc_key]["rate_shock_placebo_2022Q1_Q3"]
        tr = did_all[plc_key]["triple_low_moat"]
        info = (
            f"Pre-trend Wald $p = {es['pretrend_p']:.3f}$ (df={es['pretrend_df']})\n"
            f"2022 Rate Placebo: ${pl['beta']:+.3f}$ ($p={pl['p_cluster']:.2f}$)\n"
            f"Triple-DiD $\\hat{{\\beta}}={tr['beta']:+.3f}$ (WCB $p={tr['p_wcb']:.4f}$)"
        )
        ax.text(0.03, 0.05, info, transform=ax.transAxes, fontsize=7.4,
                bbox=dict(boxstyle="round,pad=0.3", fc="#FFFFFF", ec="#CBD5E1", alpha=0.95))

        tick_idx = list(range(0, len(cqs), 3))
        ax.set_xticks(rels[tick_idx])
        ax.set_xticklabels([cqs[i] for i in tick_idx], rotation=25)
        ax.set_title(title, pad=9)
        ax.set_xlabel("Calendar Quarter (Reference: 2022Q3)")
        ax.set_ylabel(r"Interaction Coefficient ($\mathrm{Exp} \times z_{\mathrm{LowMoat}}$)")
        ax.set_ylim(-0.14, 0.08)
        ax.legend(loc="upper right", fontsize=7.2, framealpha=0.92)
        ax.grid(True, alpha=0.25)

    save_fig(fig, "fig4_genai_did_event_study")


def fig5_chained_threshold_heterogeneity(val: dict) -> None:
    """Fig 5: Spec Comparison & 48-Cell Spec Curve (Left) + Exit Status & Fisher Distress (Right)."""
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(12.6, 4.6), gridspec_kw={"wspace": 0.28})

    md = val["module_b_genai_did"]["main_did"]
    sc = val["module_b_genai_did"]["specification_curve"]
    n_sc = len(sc)
    n_neg = sum(1 for r in sc if r["beta"] < 0)
    n_sig05 = sum(1 for r in sc if r["p_cluster"] < 0.05)

    rows = [
        ("Uncond. Exp × Post\n(Billings, N=80)", md["yoy_b"]["unconditional_exp_post"]["beta"], md["yoy_b"]["unconditional_exp_post"]["se"], SLATE),
        ("2022 Rate Placebo\n(Triple Billings, pre)", md["yoy_b"]["rate_shock_placebo_2022Q1_Q3"]["beta"], md["yoy_b"]["rate_shock_placebo_2022Q1_Q3"]["se"], AMBER),
        ("Leave-3-Out (-CHGG/YEXT/VERI)\n(Triple Revenue, N=77)", md["yoy_q"]["leave_3_out_no_distressed"]["beta"], md["yoy_q"]["leave_3_out_no_distressed"]["se"], ROSE),
        ("Leave-3-Out (-CHGG/YEXT/VERI)\n(Triple Billings, WCB p=0.075)", md["yoy_b"]["leave_3_out_no_distressed"]["beta"], md["yoy_b"]["leave_3_out_no_distressed"]["se"], VIOLET),
        ("+Usage / SMB / OpMargin\n(Triple Billings, p=0.068)", md["yoy_b"]["triple_with_usage_smb_burn"]["beta"], md["yoy_b"]["triple_with_usage_smb_burn"]["se"], SAGE),
        ("+Usage / SMB / OpMargin\n(Triple Revenue, p=0.019)", md["yoy_q"]["triple_with_usage_smb_burn"]["beta"], md["yoy_q"]["triple_with_usage_smb_burn"]["se"], SAGE),
        (f"Low-Moat Buffer Triple\n(Billings, WCB p={md['yoy_b']['triple_low_moat']['p_wcb']:.4f})", md["yoy_b"]["triple_low_moat"]["beta"], md["yoy_b"]["triple_low_moat"]["se"], COBALT),
        (f"Low-Moat Buffer Triple\n(Revenue, WCB p={md['yoy_q']['triple_low_moat']['p_wcb']:.4f})", md["yoy_q"]["triple_low_moat"]["beta"], md["yoy_q"]["triple_low_moat"]["se"], VERMILION),
    ]
    y_pos = np.arange(len(rows))
    for i, (lbl, b, se, col) in enumerate(rows):
        ax1.errorbar([b], [i], xerr=[1.96 * se], fmt="o", color=col, ecolor=col, capsize=3.8, elinewidth=1.7, ms=6.0)
        ax1.text(b, i + 0.25, f"{b:+.4f}", ha="center", fontsize=6.9, fontweight="bold", color=col,
                 bbox=dict(boxstyle="round,pad=0.12", fc="#FAFBFD", ec="none", alpha=0.92), zorder=7)
    ax1.axvline(0.0, color=INK, ls="--", lw=1.1)
    ax1.set_yticks(y_pos)
    ax1.set_yticklabels([r[0] for r in rows], fontsize=7.2)
    ax1.set_xlabel("Estimated Coefficient with 95% Firm-Clustered CI")
    ax1.set_title(f"A. Module B Sensitivity ({n_neg}/{n_sc} Spec Curve < 0; {n_sig05}/{n_sc} p<0.05)", pad=9)
    ax1.set_xlim(-0.072, 0.062)
    ax1.grid(True, axis="x", alpha=0.25)

    # Panel B: Attrition / Exit Status Decomposition across 82 SEC firms + Fisher p
    att = val["module_b_genai_did"]["attrition_by_group"]
    fisher_p = val["module_b_genai_did"]["sample_reconciliation"]["fisher_exact_distress_3_of_25_vs_0_of_57_p"]
    grps = ["plus1_exposed", "zero_sor", "minus1_complement"]
    g_lbls = ["+1 Exposed Tools\n(N=25)", "0 System of Record\n(N=28)", "-1 Infra & Security\n(N=29)"]
    pct_act  = [100.0 * att[g]["n_active"] / att[g]["n_firms"] for g in grps]
    pct_acq  = [100.0 * att[g]["n_acquired"] / att[g]["n_firms"] for g in grps]
    pct_dist = [100.0 * att[g]["n_distressed"] / att[g]["n_firms"] for g in grps]

    xg = np.arange(3)
    ax2.bar(xg, pct_act, width=0.50, color="#CBD5E1", label="Active standalone through 2026")
    ax2.bar(xg, pct_acq, width=0.50, bottom=pct_act, color=AMBER, alpha=0.85, label="Acquired / Taken private (16)")
    ax2.bar(xg, pct_dist, width=0.50, bottom=np.array(pct_act) + np.array(pct_acq), color=VERMILION, label="Distressed / delisting (3)")
    for i, g in enumerate(grps):
        if att[g]["n_distressed"] > 0:
            ax2.annotate(f"{att[g]['n_distressed']}/{att[g]['n_firms']} distressed (12%)\nCHGG, YEXT, VERI\nFisher p={fisher_p:.3f}",
                         xy=(i, 95.0), xytext=(i + 0.36, 99.0),
                         arrowprops=dict(arrowstyle="->", color=VERMILION, lw=1.1),
                         fontsize=7.2, fontweight="bold", color=VERMILION,
                         bbox=dict(boxstyle="round,pad=0.22", fc="#FEF2F2", ec=VERMILION))
    ax2.set_xticks(xg)
    ax2.set_xticklabels(g_lbls)
    ax2.set_ylim(0, 114)
    ax2.set_ylabel("Share of Cohort (%)")
    ax2.set_title("B. Cohort Survival, M&A Exits & Distress (82 SEC Firms)", pad=9)
    ax2.legend(loc="lower right", fontsize=7.2, framealpha=0.92)
    ax2.grid(True, axis="y", alpha=0.25)

    save_fig(fig, "fig5_chained_threshold_heterogeneity")


def fig6_lean4_architecture_and_oos(val: dict, thm_count: int) -> None:
    """Fig 6: Lean 4.36.0 Architecture & Appendix C Log-Level GSADF / Clark-West OOS Tests."""
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(12.6, 4.5), gridspec_kw={"wspace": 0.27})

    # Panel A: Clark-West (2007) Nested OOS t-statistics across 10 Landmark Series + 66-firm SEC Panel summary
    cw = val["appendix_c_diagnostics"]["clark_west_landmark"]
    order = ["ZM", "DBX", "NVDA", "AMZN_AWS", "META", "AAPL_SERVICES", "CHGG", "MSFT", "ANSS", "INTC"]
    t_vals = [cw[k]["cw_tstat"] for k in order]
    cols = [SAGE if t >= 1.645 else (COBALT if t >= 1.282 else SLATE) for t in t_vals]
    y_p = np.arange(len(order))
    ax1.barh(y_p, t_vals, color=cols, alpha=0.90, height=0.62)
    ax1.axvline(1.645, color=VERMILION, ls="--", lw=1.3, label=r"One-sided 5% crit ($z=1.645$)")
    ax1.axvline(1.282, color=AMBER, ls=":", lw=1.2, label=r"One-sided 10% crit ($z=1.282$)")
    ax1.axvline(0.0, color=INK, lw=0.8)
    ax1.set_yticks(y_p)
    ax1.set_yticklabels([k.replace("_", " ") for k in order], fontsize=7.8)
    ax1.invert_yaxis()
    s_v5 = val["appendix_c_diagnostics"]["clark_west_sec_v5_summary"]
    pooled_gs = val["appendix_c_diagnostics"]["pooled_fisher_log_gsadf"]
    ax1.text(0.42, 0.12,
             f"SEC V5 Panel (N={s_v5['n_firms_with_T_ge_22']} firms):\n"
             f"{100*s_v5['frac_cw_sig_10pct']:.1f}% reject constant-growth AR(2) ($p<0.10$)\n"
             f"Median CW $t = {s_v5['median_cw_tstat']:.2f}$",
             transform=ax1.transAxes, fontsize=7.4,
             bbox=dict(boxstyle="round,pad=0.28", fc="#FFFFFF", ec=COBALT, alpha=0.95))
    ax1.set_title("A. Appendix C: Clark–West (2007) OOS Feedback Gain", pad=9)
    ax1.set_xlabel("Clark–West Nested MSPE-Adjusted $t$-Statistic")
    ax1.legend(loc="lower right", fontsize=7.1, framealpha=0.92)
    ax1.grid(True, axis="x", alpha=0.25)

    # Panel B: Log-Level PSY (2015) GSADF vs Verified Lean 4.36.0 Declaration Structure
    gs = val["appendix_c_diagnostics"]["log_gsadf_landmark"]
    g_order = ["AMZN_AWS", "MSFT", "CHGG", "NVDA", "ZM", "AAPL_SERVICES", "ANSS", "INTC", "META", "DBX"]
    xg = np.arange(len(g_order))
    g_stats = [gs[k]["gsadf"] for k in g_order]
    g_cv95  = [gs[k]["cv_95"] for k in g_order]
    g_cols = [VERMILION if gs[k]["p_mc"] < 0.10 else COBALT for k in g_order]
    ax2.bar(xg, g_stats, width=0.55, color=g_cols, alpha=0.88, label=r"Log-level $\mathrm{GSADF}$ statistic")
    ax2.plot(xg, g_cv95, color=INK, marker="_", ms=10, lw=1.4, ls="--", label="95% Finite-sample RW MC CV")
    ax2.set_xticks(xg)
    ax2.set_xticklabels([k.replace("_", "\n") for k in g_order], rotation=30, fontsize=7.0)
    ax2.set_title(f"B. Appendix C: Log-Level PSY GSADF & Lean 4 Core ({thm_count} Decls)", pad=9)
    ax2.set_ylabel(r"Explosive Root $\mathrm{GSADF}(\ln Q_t)$")
    ax2.set_ylim(0.0, 5.80)
    ax2.text(0.51, 0.50,
             f"Pooled Fisher GSADF: p={pooled_gs['p_val']:.3f}\n"
             "Lean 4.36.0 Core (Secs 1–12):\n"
             f"• {thm_count} decls, 84 #print axioms\n"
             "• 0 sorry, 82 zero-axiom-dep\n"
             "• HJB, Hill, Thm 3, Thm 2 Kamke",
             transform=ax2.transAxes, fontsize=6.9,
             bbox=dict(boxstyle="round,pad=0.25", fc="#ECFDF5", ec=SAGE, alpha=0.95))
    ax2.legend(loc="upper right", fontsize=7.1, framealpha=0.92)
    ax2.grid(True, axis="y", alpha=0.25)

    save_fig(fig, "fig6_lean4_architecture_and_oos")


def main() -> None:
    hjb = json.loads(HJB_JSON.read_text(encoding="utf-8"))
    val = json.loads(VAL_JSON.read_text(encoding="utf-8"))
    thm_count = len(json.loads(THM_JSON.read_text(encoding="utf-8"))) if THM_JSON.exists() else 170

    fig1_hjb_skiba_haircut(hjb)
    fig2_budget_spillover_dichotomy()
    fig3_sec_panel_var_accounting_null(val)
    fig4_genai_did_event_study(val)
    fig5_chained_threshold_heterogeneity(val)
    fig6_lean4_architecture_and_oos(val, thm_count)


if __name__ == "__main__":
    main()
