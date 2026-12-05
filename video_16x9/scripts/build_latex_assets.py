#!/usr/bin/env python3
"""Render crisp transparent 450 DPI English LaTeX PNG assets (display + baseline-calibrated inline) for V5 16:9."""
from __future__ import annotations

import argparse
import io
import json
import re
from pathlib import Path
import numpy as np
from PIL import Image
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

matplotlib.rcParams["mathtext.fontset"] = "stix"
matplotlib.rcParams["font.family"] = "STIXGeneral"

ROOT = Path(__file__).resolve().parents[1]
OUT_DIR = ROOT / "frontend" / "assets" / "tex"
INLINE_DIR = ROOT / "frontend" / "assets" / "tex_inline"
MAIN_JS = ROOT / "frontend" / "js" / "main.js"
TIMELINE_JSON = ROOT / "frontend" / "timeline.json"

OUT_DIR.mkdir(parents=True, exist_ok=True)
INLINE_DIR.mkdir(parents=True, exist_ok=True)

DPI = 450
INLINE_PT = 24.0
INLINE_FIG_W = 9.0
INLINE_FIG_H = 1.6
INLINE_BASE_Y_FRAC = 0.42
INLINE_Y_BASE = (1.0 - INLINE_BASE_Y_FRAC) * INLINE_FIG_H * DPI  # 417.6 px from top
INLINE_EM = INLINE_PT * DPI / 72.0  # 150.0 px

FORMULAS = {
    # Scene 1-2: Dynamic HJB, Lerner-Jevons, Secant Criticality & Skiba
    "f_hjb": (r"(r + \eta)V(M) = \max_{p \geq 0}\{(p-c)Q + V'(M)(\kappa Q - \delta M)\} + \eta V(\theta M)", "#131720", 18),
    "f_lerner": (r"p^* - c + \kappa\psi = \frac{1}{\alpha} \;\Rightarrow\; p^*(M) < c \Leftrightarrow \kappa\psi > \frac{1}{\alpha}", "#1D4E89", 20),
    "f_skiba": (r"\theta = 0 \Rightarrow \frac{\partial M_S}{\partial \eta} > 0; \qquad \theta > 0 \Rightarrow \Delta M_S(\theta) < 0", "#2E6F5E", 20),
    "f_G_def": (r"G_{\mathrm{sec}}(p) = \frac{\kappa g_{\max} D(p)}{2 \delta K_M}", "#1D4E89", 26),
    "f_G_ge1": (r"G_{\mathrm{sec}}(0) = \frac{\kappa g_{\max}}{2 \delta K_M} \geq 1", "#2E6F5E", 24),
    "f_Q_ceil": (r"Q^* = \frac{F_0}{\mu_0 (1 - G_0)}", "#B4432C", 25),
    "f_thm3_mini": (r"s = \sqrt{c_{12} c_{21}} > \max(g_1, g_2)", "#92400E", 22),
    # Scene 3: Theorem 2 Theta-Resolvent, Coase & Deterrence
    "f_coase": (r"\Phi_{\mathrm{in}} < \Phi_{\mathrm{out}}", "#1D4E89", 25),
    "f_resolvent": (r"G_{0,\mathrm{eff}}(\eta,\Theta) = \frac{\kappa g_M}{(r+\delta+\eta(1-\theta_M))(r+\mu_0+\eta(1-\theta_Q))} < 1", "#2E6F5E", 19),
    "f_kamke": (r"\frac{g_{\max} M^2}{K_M^2 + M^2} - \gamma Q^2 \leq \frac{g_{\max}}{2 K_M} M \;\Rightarrow\; V_{\mathrm{HJB}} \leq V_{\mathrm{Kamke}}", "#92400E", 19),
    "f_deter": (r"\Pi_{\mathrm{fwd}} - \Pi_{\mathrm{sup}} \leq C_{\mathrm{rep}} + C_{\mathrm{switch}} + L_{\mathrm{order}}", "#131720", 19),
    "f_b_def": (r"b_{\mathrm{BRW}} = o_{\mathrm{mid}} + \rho\,(1 - o_{\mathrm{up}} - o_{\mathrm{mid}})", "#1D4E89", 23),
    # Symbol Chips
    "sym_kappa": (r"\kappa", "#1D4E89", 28),
    "sym_gM": (r"g_{\max}", "#2E6F5E", 26),
    "sym_delta": (r"\delta", "#B4432C", 28),
    "sym_eta": (r"\eta, \theta", "#92400E", 25),
    "sym_F0": (r"F_0", "#B4432C", 26),
    # Real-World Case Verdicts
    "f_case_bd": (r"R_{\mathrm{extra}} > 0, \;\; M > M_S(\eta, \theta) \Rightarrow \mathrm{Takeoff}", "#92400E", 20),
    "f_case_coding": (r"C_{\mathrm{rep}} \downarrow, \;\; o_{\mathrm{up}} \to 1 \Rightarrow b_{\mathrm{BRW}} \to 0", "#B4432C", 21),
    "f_case_nvda": (r"\dot{c} < 0, \;\; \Phi_{\mathrm{in}} \ll \Phi_{\mathrm{out}} \Rightarrow 32\times\;\mathrm{GP}", "#2E6F5E", 21),
    "f_case_android": (r"dC \downarrow \Rightarrow C_{\mathrm{rep}} \downarrow \;\; (\mathrm{Flip:\; T4})", "#1D4E89", 20),
    "f_case_video": (r"o_{\mathrm{up}} \ll 1, \;\; C_{\mathrm{switch}} + L_{\mathrm{order}} \uparrow, \;\; \rho \to 1", "#2E6F5E", 20),
    # Whole-Picture Case Governing Equations (Scene 4 & Scene 5)
    "f_wp_bd": (r"(r+\eta)V = \max_{p \geq 0}\{(p - c + R_{\mathrm{extra}})Q + V'(\kappa Q - \delta M)\} + \eta V(\theta M)", "#92400E", 17),
    "f_wp_cursor": (r"C_{\mathrm{rep}} + C_{\mathrm{switch}} + L_{\mathrm{order}} < R_{\mathrm{extra}} \;\Rightarrow\; o_{\mathrm{up}} \to 1,\;\; b_{\mathrm{BRW}} \to 0", "#B4432C", 18),
    "f_wp_nvda": (r"p^*-(c-\kappa\psi)=\frac{p^*}{\varepsilon_D},\;\; \dot{c}<0,\;\; \Phi_{\mathrm{out}}\gg\Phi_{\mathrm{in}} \Rightarrow G_{\mathrm{sec}} \gg 1", "#2E6F5E", 18),
    "f_wp_apple": (r"C_{\mathrm{rep}} + C_{\mathrm{switch}} + L_{\mathrm{order}} > R_{\mathrm{extra}} \;\;\mathrm{vs.}\;\; C_{\mathrm{rep}}\!\downarrow\!0 \Rightarrow \mathrm{Flip}", "#1D4E89", 18),
    "f_wp_video": (r"M > M_S(\theta),\;\; C_{\mathrm{switch}} + L_{\mathrm{order}} > R_{\mathrm{extra}} \Rightarrow o_{\mathrm{up}} \ll 1,\;\; b_{\mathrm{BRW}} \uparrow", "#2E6F5E", 18),
    # Scene 6: Theorem 3 Two-Layer Spillover Dichotomy & Unification
    "f_thm3_dichot": (r"s = \sqrt{c_{12}c_{21}} > \max(g_1, g_2) \Leftrightarrow \theta_1^* = \frac{s - g_2}{2s - g_1 - g_2} \in (0, 1)", "#1D4E89", 20),
    "f_eff_net": (r"s \leq g_1 \Rightarrow \theta_1^* = 1 \;\; (\mathrm{Focus\; Beats\; Dilution})", "#B4432C", 20),
    "f_eff_scale": (r"(1 - g_1)(1 - g_2) \leq (s - 1)^2 \Rightarrow \rho^* \geq 1 \;\; (\mathrm{Ignition})", "#2E6F5E", 20),
    "f_eff_matthew": (r"x^3 - r^3 = (x-r)(x^2 + rx + r^2) \;\; (-3r^2 < 0,\; n \geq 3)", "#92400E", 19),
    # Scene 7: Lean 4 & 82-Firm SEC Validation
    "f_rat": (r"\mathrm{BGFOrderedField}\;\mathbb{Q} \quad (\mathrm{177\;Decls,\; 87\;Audited,\; 0\;sorry})", "#1D4E89", 20),
}

# Pure white RGBA inline tokens tinted dynamically by canvas color at draw time
INLINE_TEX = {
    "F0": r"F_0",
    "Qceil_inline": r"Q^* = F_0 / \mu_{\mathrm{eff}}",
    "t": r"t",
    "Qt": r"Q(t)",
    "Q": r"Q",
    "G_gt1": r"G > 1",
    "G_lt1": r"G < 1",
    "G0": r"G_0",
    "MS_et": r"M_S(\eta, \theta)",
    "MS": r"M_S",
    "s": r"s",
    "max_g1g2": r"\max(g_1, g_2)",
    "Mt": r"M(t)",
    "M": r"M",
    "et_pair": r"(\eta, \theta)",
    "Q_exp_def": r"Q = Q_{\mathrm{pot}}(M)\,e^{-\alpha p}",
    "pstar_lt_c": r"p^*(M) < c",
    "kpsi_gt_inva": r"\kappa\psi > 1/\alpha",
    "kpsi": r"\kappa\psi",
    "inva": r"1/\alpha",
    "eta": r"\eta",
    "theta": r"\theta",
    "Theta": r"\Theta",
    "delta": r"\delta",
    "M_eq_KM": r"M = K_M",
    "theta_eq_0": r"\theta = 0",
    "theta_gt_0": r"\theta > 0",
    "r": r"r",
    "p": r"p",
    "c": r"c",
    "r_plus_eta": r"r + \eta",
    "p_ord": r"p \approx 0.85\mathrm{-}0.89",
    "Gsec_ge1": r"G_{\mathrm{sec}} \geq 1",
    "Gsec": r"G_{\mathrm{sec}}",
    "kg_eq0": r"\kappa g = 0",
    "F0_div_mu0": r"F_0 / \mu_0",
    "M_lt_MS": r"M < M_S",
    "M_gt_MS": r"M > M_S",
    "Phi_in": r"\Phi_{\mathrm{in}}",
    "Phi_out": r"\Phi_{\mathrm{out}}",
    "Phi_gap": r"\Phi_{\mathrm{out}} \gg \Phi_{\mathrm{in}}",
    "dp_gt0": r"\Delta p > 0",
    "dp_le_dPhi": r"\Delta p \leq \Phi_{\mathrm{out}} - \Phi_{\mathrm{in}}",
    "thetaM0_Q1": r"\theta_M = 0,\; \theta_Q = 1",
    "G0eff": r"G_{0,\mathrm{eff}}",
    "Crep": r"C_{\mathrm{rep}}",
    "Cswitch": r"C_{\mathrm{switch}}",
    "Lorder": r"L_{\mathrm{order}}",
    "oup": r"o_{\mathrm{up}}",
    "omid": r"o_{\mathrm{mid}}",
    "rho": r"\rho",
    "oup_eq1": r"o_{\mathrm{up}} = 1",
    "oup_ll1": r"o_{\mathrm{up}} \ll 1",
    "oup_to1": r"o_{\mathrm{up}} \to 1",
    "rho_to1": r"\rho \to 1",
    "Crep_to0": r"C_{\mathrm{rep}} \to 0",
    "Rextra_gt0": r"R_{\mathrm{extra}} > 0",
    "rv_plus_Rextra": r"r_v + R_{\mathrm{extra}}",
    "R2_exp": r"R^2_{\mathrm{exp}} = 0.970",
    "dC_lt0": r"dC < 0",
    "theta1_in01": r"\theta_1 \in [0, 1]",
    "s_eq_sqrt": r"s = \sqrt{c_{12} c_{21}}",
    "g1": r"g_1",
    "c_lt_g1g2": r"c < g_1 g_2",
    "rho_t1": r"\rho(\theta_1)",
    "concave_band": r"\sqrt{g_1 g_2} < s \leq g_1",
    "t1star_eq1": r"\theta_1^* = 1",
    "g1g2_lt1": r"g_1, g_2 < 1",
    "s_ge_ign": r"s \geq 1 + \sqrt{(1 - g_1)(1 - g_2)}",
    "rhostar_ge1": r"\rho^* \geq 1",
    "neg3r2": r"-3r^2 < 0",
    "B_eq_QdM": r"B = Q + \Delta M",
    "kappa_0078": r"\hat{\kappa} = +0.078",
    "p_0012": r"p = 0.012",
    "rho_0861": r"\hat{\rho} = 0.861",
    "H0_gQ_gB": r"H_0:\; g_Q = g_B",
    "p_0005": r"p = 0.005",
    "Exp_LowBuf": r"\mathrm{Exp} \times z_{\mathrm{LowBuf}}",
    "p_0009": r"p = 0.009",
    "p_0132": r"p = 0.132",
    "Mbar_le": r"\bar{M}^* \leq 10^{-4}",
    "p_0026": r"p = 0.026",
    "p_025": r"p = 0.25",
    "s_gt_g1": r"s > g_1",
    "ign_rhs": r"1 + \sqrt{(1 - g_1)(1 - g_2)}",
    "sqrt_g1g2": r"\sqrt{g_1 g_2}",
    "pstar_M": r"p^*(M)",
    "c_145": r"c = 1.45",
    "eta_024": r"\eta = 0.24",
    "MS_0917": r"M_S = 0.917",
    "MS_0373": r"M_S = 0.373",
    "theta_0": r"\theta = 0",
    "theta_03": r"\theta = 0.3",
    "theta_05": r"\theta = 0.5",
    "theta_07": r"\theta = 0.7",
    "pstar_0": r"p^* = 0",
    "g2": r"g_2",
    "s_040": r"s = 0.40",
    "s_065": r"s = 0.65",
    "s_095": r"s = 0.95",
    "rho_star": r"\rho^*",
    "n_2": r"n = 2",
    "n_ge3": r"n \geq 3",
    "cdot_lt0": r"\dot{c} < 0",
    "Gsec_gg1": r"G_{\mathrm{sec}} \gg 1",
    "bBRW_to0": r"b_{\mathrm{BRW}} \to 0",
    "Crep_dn": r"C_{\mathrm{rep}} \downarrow 0",
    "kappa": r"\kappa",
    "gM_lt0": r"g_M < 0",
}


def hex_to_rgb(h: str) -> tuple[int, int, int]:
    h = h.lstrip("#")
    return tuple(int(h[i:i + 2], 16) for i in (0, 2, 4))


def render_tex_png(name: str, tex: str, color_hex: str, fontsize: int) -> None:
    fig = plt.figure(figsize=(9.5, 1.8), dpi=DPI, facecolor="black")
    fig.text(0.5, 0.5, f"${tex}$", color="white", fontsize=fontsize, ha="center", va="center")
    buf = io.BytesIO()
    fig.savefig(buf, format="png", dpi=DPI, facecolor="black")
    plt.close(fig)
    buf.seek(0)

    gray = np.array(Image.open(buf).convert("L"))
    ys, xs = np.where(gray > 10)
    if len(xs) == 0 or len(ys) == 0:
        raise RuntimeError(f"Empty render for {name}: {tex}")
    pad = 12
    y0, y1 = max(0, int(ys.min()) - pad), min(gray.shape[0], int(ys.max()) + pad + 1)
    x0, x1 = max(0, int(xs.min()) - pad), min(gray.shape[1], int(xs.max()) + pad + 1)
    alpha = gray[y0:y1, x0:x1]

    r, g, b = hex_to_rgb(color_hex)
    rgba = np.zeros((alpha.shape[0], alpha.shape[1], 4), dtype=np.uint8)
    rgba[..., 0] = r
    rgba[..., 1] = g
    rgba[..., 2] = b
    rgba[..., 3] = alpha
    out = OUT_DIR / f"{name}.png"
    Image.fromarray(rgba, mode="RGBA").save(out)
    print(f"rendered {out.name}: {rgba.shape[1]}x{rgba.shape[0]}")


def render_inline_png(name: str, tex: str) -> dict[str, object]:
    fig = plt.figure(figsize=(INLINE_FIG_W, INLINE_FIG_H), dpi=DPI, facecolor="black")
    ax = fig.add_axes([0, 0, 1, 1], facecolor="black")
    ax.set_axis_off()
    ax.text(
        0.5,
        INLINE_BASE_Y_FRAC,
        f"${tex}$",
        color="white",
        fontsize=INLINE_PT,
        ha="center",
        va="baseline",
        transform=ax.transAxes,
    )
    buf = io.BytesIO()
    fig.savefig(buf, format="png", dpi=DPI, facecolor="black")
    plt.close(fig)
    buf.seek(0)

    gray = np.array(Image.open(buf).convert("L"))
    ys, xs = np.where(gray > 10)
    if len(xs) == 0 or len(ys) == 0:
        raise RuntimeError(f"Empty inline render for {name}: {tex}")
    min_x, max_x = int(xs.min()), int(xs.max())
    min_y, max_y = int(ys.min()), int(ys.max())
    if min_x <= 1 or max_x >= gray.shape[1] - 2 or min_y <= 1 or max_y >= gray.shape[0] - 2:
        raise RuntimeError(f"Clipped inline render for {name}: bbox=({min_x},{min_y},{max_x},{max_y}) inside {gray.shape}")

    pad = 4
    y0, y1 = max(0, min_y - pad), min(gray.shape[0], max_y + pad + 1)
    x0, x1 = max(0, min_x - pad), min(gray.shape[1], max_x + pad + 1)
    alpha = gray[y0:y1, x0:x1]

    rgba = np.zeros((alpha.shape[0], alpha.shape[1], 4), dtype=np.uint8)
    rgba[..., 0] = 255
    rgba[..., 1] = 255
    rgba[..., 2] = 255
    rgba[..., 3] = alpha
    fname = f"{name}.png"
    Image.fromarray(rgba, mode="RGBA").save(INLINE_DIR / fname)
    return {
        "file": fname,
        "w": int(rgba.shape[1]),
        "h": int(rgba.shape[0]),
        "ascent": round(float(INLINE_Y_BASE - y0), 3),
        "descent": round(float(y1 - INLINE_Y_BASE), 3),
        "em": round(float(INLINE_EM), 3),
    }


RAW_MATH_PAT = re.compile(
    r"(M_S|Phi_in|Phi_out|C_rep|C_switch|L_order|o_up|o_mid|mu_eff|mu_0|G_sec|G0_eff|"
    r"R_extra|r_v|theta_1|theta_M|theta_Q|\bg1\b|\bg2\b|\bg_1\b|\bg_2\b|rho\*|p\*\(M\)|"
    r"Q\*|\bF0\b|F_0|K_M|R2_exp|H0:|<=|>=|->|<<|>>|sqrt\()"
)


def audit_frontend() -> None:
    if not MAIN_JS.is_file():
        raise FileNotFoundError(f"Missing {MAIN_JS}")
    js_lines = MAIN_JS.read_text(encoding="utf-8").splitlines()
    used_keys = set()
    str_pat = re.compile(r'("(?:[^"\\]|\\.)*"|\'(?:[^\'\\]|\\.)*\')')
    in_rules_block = False
    residuals: list[str] = []

    for lineno, line in enumerate(js_lines, 1):
        stripped = line.strip()
        if stripped.startswith("//"):
            continue
        if "CAPTION_TEX_RULES" in line:
            in_rules_block = True
        if in_rules_block and stripped == "];":
            in_rules_block = False
            continue
        if in_rules_block:
            continue
        for k in re.findall(r"\{tex:([A-Za-z0-9_]+)\}", line):
            used_keys.add(k)
        for m in str_pat.finditer(line):
            lit = m.group(1)[1:-1]
            if any(skip in lit for skip in ["rgba(", "px ", ".png", ".json", "budget_", "cyclic_", "avc1.", "vp09.", "#", "timeline"]):
                continue
            cleaned = re.sub(r"\{tex:[A-Za-z0-9_]+\}", " ", lit)
            bad = RAW_MATH_PAT.search(cleaned)
            if bad:
                residuals.append(f"L{lineno}: matched {bad.group(1)!r} in {lit!r}")

    missing_keys = sorted(used_keys - set(INLINE_TEX.keys()))
    if missing_keys:
        raise RuntimeError(f"main.js references undefined {{tex:...}} keys: {missing_keys}")
    if residuals:
        raise RuntimeError("Residual plain-text formulas in main.js:\n  " + "\n  ".join(residuals))
    print(f"Audit OK: {len(used_keys)}/{len(INLINE_TEX)} inline keys verified in main.js, 0 residual raw formulas.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--skip-js-check", action="store_true")
    args = parser.parse_args()

    for p in OUT_DIR.glob("*.png"):
        p.unlink()
    for p in INLINE_DIR.glob("*.png"):
        p.unlink()

    for k, (tex, col, fs) in FORMULAS.items():
        render_tex_png(k, tex, col, fs)

    manifest = {}
    for k, tex in INLINE_TEX.items():
        manifest[k] = render_inline_png(k, tex)
    (INLINE_DIR / "manifest.json").write_text(json.dumps(manifest, indent=2) + "\n", encoding="utf-8")
    print(f"Done: {len(FORMULAS)} display PNGs in {OUT_DIR}, {len(manifest)} inline PNGs in {INLINE_DIR}")

    if not args.skip_js_check:
        audit_frontend()
