#!/usr/bin/env python3
"""Generate publication-quality figures (Figs 1-5) for the BGF JEBO paper and site.

Outputs .png (220 DPI), .svg, and .pdf into both:
  - business-gravity-field/paper/figures/
  - business-gravity-field/paper/arxiv/figures/
"""

from __future__ import annotations

import csv
import json
from collections import defaultdict
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

HERE = Path(__file__).resolve().parent
DATA_DIR = HERE / "data"
PANEL_CSV = DATA_DIR / "sec_10k_panel.csv"
QTR_CSV = DATA_DIR / "sec_10q_quarterly.csv"
VAL_JSON = DATA_DIR / "validation_summary.json"
FIG_DIRS = [HERE / "figures", HERE / "arxiv" / "figures"]

# Okabe-Ito-inspired editorial palette
INK = "#131720"
SLATE = "#64748B"
COBALT = "#1D4ED8"
VERMILION = "#C2410C"
SAGE = "#0F766E"
AMBER = "#B45309"
VIOLET = "#6D28D9"

plt.rcParams.update({
    "font.family": "serif",
    "font.serif": ["Georgia", "Times New Roman", "DejaVu Serif"],
    "mathtext.fontset": "stix",
    "axes.edgecolor": "#D1D5DB",
    "axes.linewidth": 0.9,
    "axes.titlesize": 10.5,
    "axes.titleweight": "bold",
    "axes.labelsize": 9.3,
    "xtick.labelsize": 8.4,
    "ytick.labelsize": 8.4,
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


def fig1_phase_diagram() -> None:
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.2, 4.5), gridspec_kw={"wspace": 0.27})

    # Panel A: Linear Metzler streamplot + sample trajectories (Subcritical G0=0.25 vs Supercritical G0=2.0)
    m_grid, q_grid = np.meshgrid(np.linspace(0.05, 4.5, 22), np.linspace(0.05, 5.5, 22))
    # Subcritical trajectory overlay: k=1, d=2, gM=1, mu0=2, F0=3 -> M*=1, Q*=2
    u_sub = 1.0 * q_grid - 2.0 * m_grid
    v_sub = 3.0 + 1.0 * m_grid - 2.0 * q_grid
    speed = np.hypot(u_sub, v_sub)
    ax1.streamplot(m_grid, q_grid, u_sub / np.maximum(speed, 1e-6), v_sub / np.maximum(speed, 1e-6),
                   color="#CBD5E1", density=1.15, linewidth=0.8, arrowsize=0.9)

    def rk4(k: float, d: float, gm: float, mu: float, f0: float, t_end: float, dt: float = 0.02):
        m, q = 0.2, 0.2
        ms, qs = [m], [q]
        for _ in range(int(t_end / dt)):
            dm1, dq1 = k * q - d * m, f0 + gm * m - mu * q
            dm2, dq2 = k * (q + 0.5 * dt * dq1) - d * (m + 0.5 * dt * dm1), f0 + gm * (m + 0.5 * dt * dm1) - mu * (q + 0.5 * dt * dq1)
            dm3, dq3 = k * (q + 0.5 * dt * dq2) - d * (m + 0.5 * dt * dm2), f0 + gm * (m + 0.5 * dt * dm2) - mu * (q + 0.5 * dt * dq2)
            dm4, dq4 = k * (q + dt * dq3) - d * (m + dt * dm3), f0 + gm * (m + dt * dm3) - mu * (q + dt * dm3)
            m += dt * (dm1 + 2 * dm2 + 2 * dm3 + dm4) / 6.0
            q += dt * (dq1 + 2 * dq2 + 2 * dq3 + dq4) / 6.0
            ms.append(m); qs.append(q)
            if q > 5.0:
                break
        return np.array(ms), np.array(qs)

    ms1, qs1 = rk4(1.0, 2.0, 1.0, 2.0, 2.0, 6.0)  # G0=0.25 -> (M*, Q*)=(2/3, 4/3)
    ms2, qs2 = rk4(1.2, 0.8, 1.2, 0.9, 1.5, 4.0)  # G0=2.0 -> unbounded
    ax1.plot(ms1, qs1, color=VERMILION, lw=2.3, label=r"Subcritical ($G_0=0.25 < 1$, Sec. 3)")
    ax1.plot(ms2, qs2, color=COBALT, lw=2.3, label=r"Supercritical ($G_0=2.0 > 1$, unforced blowup)")
    ax1.scatter([2.0 / 3.0], [4.0 / 3.0], color=VERMILION, s=65, zorder=6)
    ax1.annotate("Unique linear ceiling\n$(M^*, Q^*) = (2/3, 4/3)$ (C1)",
                 xy=(2.0 / 3.0, 4.0 / 3.0), xytext=(1.35, 0.85), fontsize=8.1, color=VERMILION, fontweight="bold",
                 arrowprops=dict(arrowstyle="->", color=VERMILION, lw=1.2))
    ax1.text(2.55, 2.65, "Supercritical drift\n(no linear equilibrium)", fontsize=8.1, color=COBALT, fontweight="bold")
    ax1.set_xlim(0, 4.5); ax1.set_ylim(0, 5.4)
    ax1.set_xlabel(r"Deposited Ecosystem Mass $M(t)$")
    ax1.set_ylabel(r"Active Revenue / Flow $Q(t)$")
    ax1.set_title("(A) Metzler Phase Portrait: Linear Benchmark")
    ax1.legend(loc="upper left", frameon=True, facecolor="#FFFFFF", edgecolor="#E5E7EB", fontsize=7.8)

    # Panel B: Transcritical / Pitchfork-like Exchange under Congestion (T3 / C2)
    G = np.linspace(0.1, 2.5, 240)
    q_sub = np.zeros_like(G)
    G_sup = G[G >= 1.0]
    q_sup = G_sup - 1.0  # Normalized Q** / (mu0/gamma) = G0 - 1
    ax2.axvspan(0.1, 1.0, color="#FEE2E2", alpha=0.35)
    ax2.axvspan(1.0, 2.5, color="#DBEAFE", alpha=0.35)
    ax2.plot(G[G <= 1.0], q_sub[G <= 1.0], color=VERMILION, lw=2.6, label=r"Stable extinction ($G_0 \leq 1$, $F_0=0$)")
    ax2.plot(G_sup, np.zeros_like(G_sup), color=SLATE, lw=1.6, ls="--", label=r"Unstable origin ($G_0 > 1$, T3)")
    ax2.plot(G_sup, q_sup, color=COBALT, lw=2.7, label=r"Self-sustaining $Q^{**} = \frac{\mu_0}{\gamma}(G_0-1)$ (C2)")
    ax2.scatter([1.0], [0.0], color=INK, s=60, zorder=6)
    ax2.axvline(1.0, color=INK, lw=1.1, ls=":")
    ax2.text(0.55, 0.65, "Subcritical Zone ($G_0 < 1$)\nC1 ceiling $F_0/(\\mu_0(1-G_0))$;\nHigh churn collapses when $F_0=0$",
             ha="center", fontsize=7.8, color=VERMILION,
             bbox=dict(boxstyle="round,pad=0.3", facecolor="#FFFFFF", edgecolor="#FCA5A5"))
    ax2.text(1.75, 1.15, "Supercritical Zone ($G_0 > 1$)\nCongested steady state C2\nbounded by $\\gamma > 0$",
             ha="center", fontsize=7.8, color=COBALT,
             bbox=dict(boxstyle="round,pad=0.3", facecolor="#FFFFFF", edgecolor="#93C5FD"))
    ax2.set_xlim(0.1, 2.5); ax2.set_ylim(-0.08, 2.0)
    ax2.set_xlabel(r"Dimensionless Gravity Number $G_0 = \kappa g_M / (\delta \mu_0)$")
    ax2.set_ylabel(r"Normalized Unforced Branch $Q^{**}/(\mu_0/\gamma)$")
    ax2.set_title("(B) Stability Exchange Under Congestion (T3 / C2)")
    ax2.legend(loc="upper left", frameon=True, facecolor="#FFFFFF", edgecolor="#E5E7EB", fontsize=7.6)

    save_fig(fig, "fig1_phase_diagram")


def fig2_jevons_coase_boundary() -> None:
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.2, 4.4), gridspec_kw={"wspace": 0.28})

    pc = np.linspace(0, 80, 200)
    ax1.plot(pc, pc, color=VERMILION, lw=2.4, label=r"Rigid cost ($\dot{c}=0$): $g_Q = -\dot{p}/(p-c)$")
    # Automated unit cost reduction relaxes gross-margin threshold downward
    c_drop = 22.0
    relaxed = np.maximum(0.0, pc - c_drop)
    ax1.plot(pc, relaxed, color=SAGE, lw=2.2, ls="-.", label=r"Automation ($\dot{c}<0$): relaxed hurdle")
    ax1.fill_between(pc, relaxed, pc, color=SAGE, alpha=0.14, label=r"Unlocked margin expansion ($\dot{\Pi}>0$)")
    ax1.fill_between(pc, 0, relaxed, color="#FEE2E2", alpha=0.35)
    # Numerical example matching discrete dual-layer divergence: -40% p, +50% Q
    ax1.scatter([40], [50], color=VERMILION, s=65, zorder=6)
    ax1.annotate("Margin vs. Revenue Split:\n$-40\\%$ price, $+50\\%$ volume\n$\\Rightarrow$ revenue $0.90\\times < 1$",
                 xy=(40, 50), xytext=(45, 22), fontsize=7.9, color=VERMILION, fontweight="bold",
                 bbox=dict(boxstyle="round,pad=0.25", facecolor="#FFFFFF", edgecolor="#FCA5A5"),
                 arrowprops=dict(arrowstyle="->", color=VERMILION, lw=1.1))
    ax1.set_xlim(0, 80); ax1.set_ylim(0, 92)
    ax1.set_xlabel(r"Price Compression Rate $-\dot{p}/(p-c)$ (%)")
    ax1.set_ylabel(r"Volume Expansion Rate $g_Q = \dot{Q}/Q$ (%)")
    ax1.set_title("(A) Dual-Layer Jevons Gross-Profit Boundary")
    ax1.legend(loc="upper left", frameon=True, facecolor="#FFFFFF", edgecolor="#E5E7EB", fontsize=7.8)

    # Panel B: Coase asymmetry plane (Phi_in, Phi_out)
    phi = np.linspace(0, 10, 200)
    dp = 2.5
    ax2.plot(phi, phi, color=INK, lw=1.8, ls="--", label=r"Symmetric friction $\Phi_{\mathrm{in}}=\Phi_{\mathrm{out}}$ (vulnerable)")
    ax2.plot(phi, phi + dp, color=COBALT, lw=2.4, label=r"Retention wedge $\Phi_{\mathrm{out}} - \Phi_{\mathrm{in}} = \Delta p$")
    ax2.fill_between(phi, phi + dp, 12.5, color=COBALT, alpha=0.15, label=r"Lock-in zone ($p+\Phi_{\mathrm{in}} < p-\Delta p+\Phi_{\mathrm{out}}$)")
    ax2.fill_between(phi, 0, phi + dp, color="#E5E7EB", alpha=0.35)
    ax2.scatter([1.4], [8.6], color=COBALT, s=60, zorder=5)
    ax2.text(1.7, 8.8, r"$\Phi_{\mathrm{in}} \ll \Phi_{\mathrm{out}}$" + "\n(Coase retention moat)", fontsize=8.2, color=COBALT, fontweight="bold")
    ax2.text(7.2, 2.7, "Defection zone:\nrival price cut $\\Delta p$\ncaptures user", fontsize=8.0, color="#374151", ha="center",
             bbox=dict(boxstyle="round,pad=0.2", facecolor="#FFFFFF", edgecolor="#D1D5DB", alpha=0.9))
    ax2.set_xlim(0, 10); ax2.set_ylim(0, 12.5)
    ax2.set_xlabel(r"Internal Collaboration Friction $\Phi_{\mathrm{in}}$")
    ax2.set_ylabel(r"External Reconstruction Friction $\Phi_{\mathrm{out}}$")
    ax2.set_title("(B) Coase Boundary Asymmetry & Retention Wedge")
    ax2.legend(loc="lower right", frameon=True, facecolor="#FFFFFF", edgecolor="#E5E7EB", fontsize=7.6)

    save_fig(fig, "fig2_jevons_coase_boundary")


def fig3_bargaining_deterrence() -> None:
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.2, 4.4), gridspec_kw={"wspace": 0.30})

    # Panel A: BRW / Nash Bargaining Share u* = o_mid + rho * (1 - o_up - o_mid), plotted for benchmark o_mid = 0.05
    o_mid = 0.05
    o_vals = np.linspace(0, 0.95, 120)
    r_vals = np.linspace(0, 1, 120)
    O, R = np.meshgrid(o_vals, r_vals)
    B = o_mid + R * np.maximum(0.0, 1.0 - O - o_mid)
    cf = ax1.contourf(O, R, B, levels=np.linspace(0, 1, 11), cmap="YlGnBu")
    cs = ax1.contour(O, R, B, levels=[0.2, 0.4, 0.6, 0.8], colors="#131720", linewidths=0.8, linestyles=":")
    ax1.clabel(cs, fmt="%.1f", fontsize=7.8)
    cbar = fig.colorbar(cf, ax=ax1, fraction=0.046, pad=0.04)
    cbar.set_label(r"Equilibrium Share $b_{\mathrm{BRW}} = o_{\mathrm{mid}} + \rho(1-o_{\mathrm{up}}-o_{\mathrm{mid}})$", fontsize=8.1)

    ax1.scatter([0.88], [0.82], color=VERMILION, s=65, edgecolor="#FFFFFF", lw=1.2, zorder=6)
    ax1.annotate("Thin AI Wrapper\n($o_{\\mathrm{up}}\\to 0.9 \\Rightarrow b\\to o_{\\mathrm{mid}}$)",
                 xy=(0.88, 0.82), xytext=(0.45, 0.72), fontsize=7.9, color=VERMILION, fontweight="bold",
                 bbox=dict(boxstyle="round,pad=0.25", facecolor="#FFFFFF", edgecolor=VERMILION, lw=0.8),
                 arrowprops=dict(arrowstyle="->", color=VERMILION, lw=1.1))
    ax1.scatter([0.14], [0.88], color=SAGE, s=65, edgecolor="#FFFFFF", lw=1.2, zorder=6)
    ax1.annotate("Stateful Bottleneck Hub\n($o_{\\mathrm{up}}\\ll 1, \\rho\\to 1$)",
                 xy=(0.14, 0.88), xytext=(0.12, 0.43), fontsize=7.9, color=SAGE, fontweight="bold",
                 bbox=dict(boxstyle="round,pad=0.25", facecolor="#FFFFFF", edgecolor=SAGE, lw=0.8),
                 arrowprops=dict(arrowstyle="->", color=SAGE, lw=1.1))
    ax1.text(0.47, 0.06, r"Upstream monopoly ($\rho=0 \Rightarrow b=o_{\mathrm{mid}}$, Thm T4)",
             ha="center", fontsize=7.8, color=INK, fontweight="bold")
    ax1.set_xlim(0, 0.95); ax1.set_ylim(0, 1.0)
    ax1.set_xlabel(r"Upstream Outside Option $o_{\mathrm{up}}$ (Bypass Ratio)")
    ax1.set_ylabel(r"Upstream Competition Weight $\rho$ ($o_{\mathrm{mid}}=0.05$)")
    ax1.set_title(r"(A) BRW Bilateral Profit Share $b_{\mathrm{BRW}}$ (T4 / C5)")

    # Panel B: Deterrence Flip Waterfall (Lean Witness 7D: Pi_fwd=100, Pi_sup=20 -> gain=80; Pre: 60+15+10=85; Post: 10+15+10=35)
    categories = [
        "Pre-Shock\nGross Gain\n" + r"$(\Pi_{\mathrm{fwd}}-\Pi_{\mathrm{sup}})$",
        "Pre-Shock\nDeterrence\n" + r"$(C_{\mathrm{rep}}+C_{\mathrm{sw}}+L)$",
        "Post-Shock\nDeterrence\n" + r"$(C_{\mathrm{rep}}-dC+\dots)$",
    ]
    x_pos = np.arange(3)
    ax2.bar([0], [80], width=0.48, color=INK, label=r"Integration Gain $\Pi_{\mathrm{fwd}}-\Pi_{\mathrm{sup}}=80$")
    ax2.bar([1], [60], width=0.48, color=COBALT, label=r"Replication Cost $C_{\mathrm{rep}}$")
    ax2.bar([1], [15], bottom=[60], width=0.48, color=SAGE, label=r"Switching Cost $C_{\mathrm{switch}}=15$")
    ax2.bar([1], [10], bottom=[75], width=0.48, color=AMBER, label=r"Order Loss $L_{\mathrm{order}}=10$")
    ax2.bar([2], [10], width=0.48, color=COBALT)
    ax2.bar([2], [15], bottom=[10], width=0.48, color=SAGE)
    ax2.bar([2], [10], bottom=[25], width=0.48, color=AMBER)

    ax2.axhline(80, color=VERMILION, ls="--", lw=1.4)
    ax2.text(1, 87.5, "85 >= 80\nDeterred (Thm 5.1)", ha="center", va="bottom", fontsize=8.0, color=SAGE, fontweight="bold")
    ax2.text(2, 37.5, "35 < 80\nIntegration Flip!", ha="center", va="bottom", fontsize=8.0, color=VERMILION, fontweight="bold")
    ax2.annotate("", xy=(2.28, 35), xytext=(2.28, 85), arrowprops=dict(arrowstyle="<->", color=VERMILION, lw=1.3))
    ax2.text(2.33, 60, r"Shock $dC=50$" + "\n(Witness 7D)", va="center", ha="left", fontsize=7.8, color=VERMILION)
    ax2.set_xticks(x_pos); ax2.set_xticklabels(categories, fontsize=8.1)
    ax2.set_xlim(-0.5, 2.88); ax2.set_ylim(0, 130)
    ax2.set_ylabel("Payoff / Cost Index (Lean Witness 7D)")
    ax2.set_title("(B) Complement Shock Flips Vertical Deterrence")
    ax2.legend(loc="upper center", ncol=2, frameon=True, facecolor="#FFFFFF", edgecolor="#E5E7EB", fontsize=7.2)

    save_fig(fig, "fig3_bargaining_deterrence")


def fig4_empirical_sec_validation() -> None:
    """Multi-panel 12-firm SEC EDGAR XBRL validation figure."""
    ann: dict[str, list[dict]] = defaultdict(list)
    with PANEL_CSV.open("r", encoding="utf-8") as fh:
        for row in csv.DictReader(fh):
            ann[row["series_id"]].append(row)
    qtr: dict[str, list[dict]] = defaultdict(list)
    with QTR_CSV.open("r", encoding="utf-8") as fh:
        for row in csv.DictReader(fh):
            qtr[row["series_id"]].append(row)
    val = json.loads(VAL_JSON.read_text(encoding="utf-8"))

    fig, axes = plt.subplots(2, 2, figsize=(11.6, 8.2), gridspec_kw={"hspace": 0.34, "wspace": 0.25})
    axA, axB, axC, axD = axes[0, 0], axes[0, 1], axes[1, 0], axes[1, 1]

    # Panel A: Revenue growth multiples since FY2018 (indexed = 1.0 in first year >= 2018)
    tracks = [
        ("NVDA", COBALT, "-", "NVIDIA ($18.4\\times$, $\\hat{\\phi}=1.11$)"),
        ("AMZN_AWS", SAGE, "-", "Amazon AWS ($5.0\\times$, $\\hat{\\phi}=1.03$)"),
        ("TSM", VIOLET, "--", "TSMC 20-F ($3.7\\times$, Exp AICc)"),
        ("AAPL_SERVICES", "#0284C7", "-.", "Apple Services ($3.1\\times$, $\\hat{\\phi}=1.01$)"),
        ("ZM", AMBER, "-", "Zoom ($7.4\\times$ spike, Logist. $\\Delta$AICc $-28.5$)"),
        ("DBX", "#D97706", "--", "Dropbox ($1.8\\times$ flat, Ceiling $\\$2.79$B)"),
        ("INTC", "#991B1B", ":", "Intel ($0.75\\times$, break 2022Q3)"),
        ("CHGG", VERMILION, "-", "Chegg ($1.17\\times\\to$ $-16.5\\%$/yr, break 2024)"),
    ]
    for sid, col, ls, lbl in tracks:
        rows = sorted([r for r in ann[sid] if int(r["fiscal_year"]) >= 2018], key=lambda r: int(r["fiscal_year"]))
        yrs = np.array([int(r["fiscal_year"]) for r in rows])
        rev = np.array([float(r["revenue_m"]) for r in rows])
        axA.plot(yrs, rev / rev[0], color=col, ls=ls, lw=1.9, marker="o", ms=3.5, label=lbl)
    axA.axhline(1.0, color=SLATE, lw=0.8, ls=":")
    axA.set_yscale("log")
    axA.set_ylim(0.55, 32.0)
    axA.set_xlim(2017.7, 2026.4)
    axA.set_xlabel("Fiscal Year (Audited SEC 10-K / 20-F)")
    axA.set_ylabel("Revenue Multiple (FY2018 Base = 1.0, Log)")
    axA.set_title("(A) Multi-Archetype Audited Revenue Divergence (2018-2026)")
    axA.grid(True, which="major", ls=":", alpha=0.4)
    axA.legend(loc="upper left", frameon=True, facecolor="#FFFFFF", edgecolor="#E5E7EB", fontsize=6.7, ncol=1)

    # Panel B: 4Y CAGR vs Latest Operating Margin across all 12 firms + AWS
    nls = val["annual_nls_aicc"]
    arch_style = {
        "I_Supercritical": (COBALT, "o", "Archetype I: Supercritical (n=7)"),
        "II_Subcritical_Congested": (AMBER, "s", "Archetype II: Congested (n=3)"),
        "III_Structural_Break": (VERMILION, "X", "Archetype III: Break / Shock (n=2)"),
    }
    seen = set()
    for r in nls:
        if r["series_id"] in ("AAPL_SERVICES",):  # cost of sales reported, not op margin
            continue
        col, mk, lbl = arch_style[r["archetype"]]
        x_val = r["cagr_4y_pct"]
        y_val = r["latest_op_margin_pct"]
        if y_val is None:
            continue
        axB.scatter([x_val], [y_val], color=col, marker=mk, s=75, zorder=5, edgecolor="#FFFFFF", lw=0.9,
                    label=(lbl if r["archetype"] not in seen else None))
        seen.add(r["archetype"])
        offsets = {
            "NVDA": (6, -3), "TSM": (7, -2), "MSFT": (-28, 3), "META": (7, -2),
            "AWS": (7, -5), "ASML": (7, 3), "AAPL": (-14, 9), "ANSS": (7, -4),
            "DBX": (-28, -2), "ZM": (-19, -11), "AMZN": (7, -3),
            "INTC": (6, 2), "CHGG": (6, 2),
        }
        lbl_short = r["series_id"].replace("AMZN_AWS", "AWS")
        dx, dy = offsets.get(lbl_short, (6, 2))
        axB.annotate(lbl_short, (x_val, y_val), xytext=(dx, dy),
                     textcoords="offset points", fontsize=7.3, color=col, fontweight="bold")
    axB.axhline(0.0, color=SLATE, lw=0.9, ls="--")
    axB.axvline(0.0, color=SLATE, lw=0.9, ls="--")
    perm = val["exact_permutation_I_vs_II"]["trailing_4y_cagr_pct"]
    axB.text(0.97, 0.05,
             f"Exact Perm Test I vs II (n=7 vs 3, C(10,3)=120):\n"
             f"4Y CAGR diff = +{perm['obs_diff']} pp\n"
             f"MW 2-sided p = {perm['mw_exact_p_two_sided']} (1-sided p = {perm['mw_exact_p_one_sided']})",
             transform=axB.transAxes, ha="right", va="bottom", fontsize=7.3,
             bbox=dict(boxstyle="round,pad=0.3", facecolor="#F8FAFC", edgecolor="#CBD5E1"))
    axB.set_xlim(-22, 78); axB.set_ylim(-40, 82)
    axB.set_xlabel("Trailing 4-Year Revenue CAGR (%)")
    axB.set_ylabel("Latest Fiscal Operating Margin (%)")
    axB.set_title("(B) Regime Separation: Margin vs. Compounding (12 Firms + AWS)")
    axB.legend(loc="upper left", frameon=True, facecolor="#FFFFFF", edgecolor="#E5E7EB", fontsize=7.3)
    axB.grid(True, ls=":", alpha=0.4)

    # Panel C: Dropbox Annualized Quarterly TTM vs Seasonal AR(2) Fieller 95% Ceiling Band
    dbx_rows = sorted(qtr["DBX"], key=lambda r: r["period_end"])
    dbx_rev = np.array([float(r["revenue_m"]) for r in dbx_rows])
    dbx_dates = [r["cal_q"] for r in dbx_rows]
    ttm = np.array([np.sum(dbx_rev[max(0, i - 3): i + 1]) for i in range(3, len(dbx_rev))])
    t_idx = np.arange(len(ttm))
    dbx_ar2 = [x for x in val["quarterly_ar2_fieller"] if x["series_id"] == "DBX"][0]
    ceil = dbx_ar2["ceiling_ann_m"]
    lo_ci, hi_ci = dbx_ar2["fieller_95_low_m"], dbx_ar2["fieller_95_high_m"]

    axC.axhspan(lo_ci, hi_ci, color="#FEF3C7", alpha=0.65, label=f"Fieller 95% CI: [\\${lo_ci:.0f}M, \\${hi_ci:.0f}M]")
    axC.axhline(ceil, color=AMBER, lw=2.0, ls="--", label=f"Seasonal AR(2) Ceiling: \\${ceil:.1f}M/yr ($\\hat{{\\phi}}=0.969$)")
    axC.plot(t_idx, ttm, color=INK, lw=2.2, marker="o", ms=3.2, label=f"Audited Dropbox 4Q TTM (latest \\${ttm[-1]:.1f}M)")
    tick_step = max(1, len(t_idx) // 6)
    axC.set_xticks(t_idx[::tick_step])
    axC.set_xticklabels([dbx_dates[i + 3] for i in t_idx[::tick_step]], rotation=20, fontsize=7.5)
    axC.set_ylim(1000, 3800)
    axC.set_xlabel("Calendar Quarter (Audited 10-Q + Q4 FY-9M)")
    axC.set_ylabel("Annualized Revenue TTM ($ Millions)")
    axC.set_title("(C) Subcritical Ceiling Identification: Dropbox (DBX) AR(2) + Fieller")
    axC.legend(loc="lower right", frameon=True, facecolor="#FFFFFF", edgecolor="#E5E7EB", fontsize=7.2)
    axC.grid(True, ls=":", alpha=0.4)

    # Panel D: Andrews (1993) sup-Wald profiles for Chegg & Intel
    breaks = {b["series_id"]: b for b in val["andrews_structural_breaks"]["archetype_III_family_holm"]}
    for sid, col, mk in [("CHGG", VERMILION, "o"), ("INTC", COBALT, "s")]:
        b = breaks[sid]
        prof = b["wald_profile"]
        x_norm = np.linspace(0.15, 0.85, len(prof))
        wvals = [p["wald"] for p in prof]
        axD.plot(x_norm, wvals, color=col, lw=1.9, marker=mk, ms=3.0,
                 label=f"{sid}: supW={b['sup_wald']:.2f} ({b['break_date']}, Holm p={b['holm_bonferroni_p']:.3f})")
        pk = int(np.argmax(wvals))
        axD.scatter([x_norm[pk]], [wvals[pk]], color=col, s=75, zorder=6, edgecolor="#FFFFFF")
        box_xy = (0.52, 21.5) if sid == "CHGG" else (0.56, 14.5)
        axD.annotate(f"{sid} {b['break_date']}\n$\\phi: {b['pre_break_phi']:.2f}\\to {b['post_break_phi']:.2f}$",
                     xy=(x_norm[pk], wvals[pk]),
                     xytext=box_xy,
                     fontsize=7.3, color=col, fontweight="bold",
                     bbox=dict(boxstyle="round,pad=0.22", facecolor="#FFFFFF", edgecolor=col, alpha=0.95),
                     arrowprops=dict(arrowstyle="->", color=col, lw=1.0))
    axD.axhline(16.45, color=INK, lw=1.3, ls="--", label="Andrews (1993) 1% Crit. Value (16.45)")
    axD.axhline(11.79, color=SLATE, lw=1.0, ls=":", label="Andrews (1993) 5% Crit. Value (11.79)")
    axD.set_xlim(0.13, 0.87); axD.set_ylim(0, 32)
    axD.set_xlabel("Trimmed Sample Fraction $\\tau \\in [0.15, 0.85]$")
    axD.set_ylabel("HC1 Break Wald Statistic $W(\\tau)$")
    axD.set_title("(D) Archetype III Structural Breaks: Andrews sup-Wald (p=2)")
    axD.legend(loc="upper left", frameon=True, facecolor="#FFFFFF", edgecolor="#E5E7EB", fontsize=7.0)
    axD.grid(True, ls=":", alpha=0.4)

    save_fig(fig, "fig4_empirical_sec_validation")


def fig5_ai_supply_chain_endgame() -> None:
    """Two-panel Conditional Revenue Ceiling & Supply-Chain Endgame Taxonomy."""
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.4, 4.5), gridspec_kw={"wspace": 0.27})

    # Panel A: (o_up, G0) Structural Endgame Map (4 clear regime quadrants)
    ax1.axvspan(0.0, 0.35, ymin=0.42, ymax=1.0, color="#DBEAFE", alpha=0.35)
    ax1.axvspan(0.65, 1.0, ymin=0.0, ymax=0.42, color="#FEE2E2", alpha=0.35)
    ax1.axhline(1.0, color=INK, lw=1.4, ls="--")
    ax1.axvline(0.5, color=SLATE, lw=1.0, ls=":")
    ax1.text(0.03, 1.05, r"Supercritical Threshold $G_0 = 1$", fontsize=8.2, fontweight="bold", color=INK)

    archetypes = [
        (0.08, 2.28, COBALT, "D", 0.025, 0.0, "left",
         "Compute & Foundry Bottleneck\n(CUDA, EUV, CoWoS; high $C_{\\mathrm{rep}}$, $G_0>1$)"),
        (0.18, 1.56, SAGE, "o", 0.025, 0.0, "left",
         "Stateful Workflow & Enterprise Cloud\n(AWS, SAP/EDA lock-in; $o_{\\mathrm{up}}\\ll 1, G_0\\geq 1$)"),
        (0.42, 1.84, VIOLET, "s", 0.025, 0.14, "left",
         "Consumer Funnel w/ Cross-Monetization\n(Search/Social Ad Graph; $R_{\\mathrm{extra}}>0$)"),
        ("Thin Stateless AI Wrapper\n(High $o_{\\mathrm{up}}$, low $\\kappa \\Rightarrow b_{\\mathrm{BRW}}\\to o_{\\mathrm{mid}}$)", (0.86, 0.36), (0.64, 0.62), "center", VERMILION, "X"),
        ("Subcritical Mature Utility\n(DBX/ANSYS: high $F_0$ / niche, $G_0<1$)", (0.24, 0.54), (0.24, 0.28), "center", AMBER, "v"),
    ]
    # Standard archetypes rendered directly
    for x, y, col, mk, dx, dy, ha, label in archetypes[:3]:
        ax1.scatter([x], [y], color=col, marker=mk, s=95, zorder=6, edgecolor="#FFFFFF", lw=1.1)
        ax1.text(x + dx, y + dy, label, va="center", ha=ha, fontsize=7.6, color=col, fontweight="bold",
                 bbox=dict(boxstyle="round,pad=0.22", facecolor="#FFFFFF", edgecolor=col, alpha=0.92, lw=0.8))
    for label, pt, xy_t, ha, col, mk in archetypes[3:]:
        ax1.scatter([pt[0]], [pt[1]], color=col, marker=mk, s=95, zorder=6, edgecolor="#FFFFFF", lw=1.1)
        ax1.annotate(label, xy=pt, xytext=xy_t, va="center", ha=ha, fontsize=7.5, color=col, fontweight="bold",
                     bbox=dict(boxstyle="round,pad=0.22", facecolor="#FFFFFF", edgecolor=col, alpha=0.94, lw=0.8),
                     arrowprops=dict(arrowstyle="->", color=col, lw=1.0))
    ax1.set_xlim(0.0, 1.0); ax1.set_ylim(0.0, 2.65)
    ax1.set_xlabel(r"Upstream Outside Option $o_{\mathrm{up}}$ (Bypass Exposure)")
    ax1.set_ylabel(r"Effective Gravity Number $G_0$")
    ax1.set_title("(A) Supply-Chain Endgame Map ($o_{\\mathrm{up}}, G_0$)")
    ax1.grid(True, ls=":", alpha=0.35)

    # Panel B: Conditional Ceiling Curves C1 / C2 / C4 from exact simulator equations
    G_vals = np.linspace(0.1, 2.2, 180)
    delta, mu0, F0 = 0.5, 0.5, 100.0
    # C1 linear ceiling for G0 < 0.92
    G_sub = G_vals[G_vals < 0.90]
    q_c1 = F0 / (mu0 * (1.0 - G_sub))
    ax2.plot(G_sub, q_c1, color=SLATE, lw=1.8, ls=":", label=r"C1 Linear Ceiling $F_0/(\mu_0(1-G_0))$ ($G_0<1$)")

    def cong_root(G0_arr, gamma_val, F_val=F0, mu_val=mu0):
        a = delta * mu0 * (G0_arr - 1.0)
        # Solve delta*gamma*Q^2 - a*Q - delta*F0 = 0 with a adjusted for mu_val:
        a_eff = delta * mu0 * G0_arr - delta * mu_val
        disc = a_eff**2 + 4.0 * delta * gamma_val * (delta * F_val)
        return (a_eff + np.sqrt(disc)) / (2.0 * delta * gamma_val)

    ax2.plot(G_vals, cong_root(G_vals, 0.00020), color=COBALT, lw=2.3, label=r"C2 Baseline Congestion ($\gamma=2\times 10^{-4}$)")
    ax2.plot(G_vals, cong_root(G_vals, 0.00040), color=SAGE, lw=2.1, ls="-.", label=r"C2 Higher Friction ($\gamma=4\times 10^{-4}$)")
    ax2.plot(G_vals, cong_root(G_vals, 0.00020, F_val=F0, mu_val=0.65), color=VERMILION, lw=2.0, ls="--",
             label=r"C4 Rival Drag Shock ($\mu_{\mathrm{rival}}=+0.15$)")
    ax2.axvline(1.0, color=INK, lw=1.1, ls=":")
    ax2.text(0.68, 1280, "C1 $1/(1-G_0)$\nNear-Critical\nBlowup", fontsize=7.6, color=SLATE, ha="right",
             bbox=dict(boxstyle="round,pad=0.18", facecolor="#FFFFFF", edgecolor="#CBD5E1", alpha=0.9))
    ax2.text(1.78, 860, "C2d Compresses\nbelow C1;\nC2c Bounded", fontsize=7.6, color=COBALT, ha="center",
             bbox=dict(boxstyle="round,pad=0.22", facecolor="#FFFFFF", edgecolor="#93C5FD", alpha=0.94))
    ax2.set_xlim(0.1, 2.2); ax2.set_ylim(0, 2600)
    ax2.set_xlabel(r"Gravity Number $G_0 = \kappa g_M / (\delta \mu_0)$")
    ax2.set_ylabel("Conditional Revenue Ceiling $Q^*(G_0)$")
    ax2.set_title("(B) Conditional Ceilings (C1, C2 & C4 Shock Drops)")
    ax2.legend(loc="upper left", frameon=True, facecolor="#FFFFFF", edgecolor="#E5E7EB", fontsize=7.3)
    ax2.grid(True, ls=":", alpha=0.35)

    save_fig(fig, "fig5_ai_supply_chain_endgame")


if __name__ == "__main__":
    fig1_phase_diagram()
    fig2_jevons_coase_boundary()
    fig3_bargaining_deterrence()
    fig4_empirical_sec_validation()
    fig5_ai_supply_chain_endgame()
    print("All 5 publication figures generated cleanly.")
