#!/usr/bin/env python3
"""Render crisp transparent 450 DPI English LaTeX PNG assets for the V5 16:9 academic explainer."""
from pathlib import Path
import numpy as np
from PIL import Image
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

matplotlib.rcParams["mathtext.fontset"] = "stix"
matplotlib.rcParams["font.family"] = "STIXGeneral"

OUT_DIR = Path(__file__).resolve().parents[1] / "frontend" / "assets" / "tex"
OUT_DIR.mkdir(parents=True, exist_ok=True)

FORMULAS = {
    # Scene 1-2: Dynamic HJB, Lerner-Jevons, Secant Criticality & Skiba
    "f_hjb": (r"(r + \eta)V(M) = \max_{p \geq 0}\{(p-c)Q + V'(M)(\kappa Q - \delta M)\} + \eta V(\theta M)", "#131720", 18),
    "f_lerner": (r"p^* - c + \kappa\psi = \frac{1}{\alpha} \;\Rightarrow\; p^*(M) < c \Leftrightarrow \kappa\psi > \frac{1}{\alpha}", "#1D4E89", 20),
    "f_skiba": (r"\theta = 0 \Rightarrow \frac{\partial M_S}{\partial \eta} > 0; \qquad \theta > 0 \Rightarrow \Delta M_S(\theta) < 0", "#2E6F5E", 20),
    "f_G_def": (r"G_{\mathrm{sec}}(p) = \frac{\kappa g_{\max} D(p)}{2 \delta K_M}", "#1D4E89", 26),
    "f_G_ge1": (r"G_{\mathrm{sec}}(0) = \frac{\kappa g_{\max}}{2 \delta K_M} \geq 1", "#2E6F5E", 24),
    "f_Q_ceil": (r"Q^* = \frac{F_0}{\mu_0 (1 - G_0)}", "#B4432C", 25),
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
    # Scene 6: Theorem 3 Two-Layer Spillover Dichotomy & Unification
    "f_thm3_dichot": (r"s = \sqrt{c_{12}c_{21}} > \max(g_1, g_2) \Leftrightarrow \theta_1^* = \frac{s - g_2}{2s - g_1 - g_2} \in (0, 1)", "#1D4E89", 20),
    "f_eff_net": (r"s \leq g_1 \Rightarrow \theta_1^* = 1 \;\; (\mathrm{Focus\; Beats\; Dilution})", "#B4432C", 20),
    "f_eff_scale": (r"(1 - g_1)(1 - g_2) \leq (s - 1)^2 \Rightarrow \rho^* \geq 1 \;\; (\mathrm{Ignition})", "#2E6F5E", 20),
    "f_eff_matthew": (r"x^3 - r^3 = (x-r)(x^2 + rx + r^2) \;\; (-3r^2 < 0,\; n \geq 3)", "#92400E", 19),
    # Scene 7: Lean 4 & 82-Firm SEC Validation
    "f_rat": (r"\mathrm{BGFOrderedField}\;\mathbb{Q} \quad (\mathrm{171\;Decls,\; 84\;Audited,\; 0\;sorry})", "#1D4E89", 20),
}


def hex_to_rgb(h: str) -> tuple[int, int, int]:
    h = h.lstrip("#")
    return tuple(int(h[i:i + 2], 16) for i in (0, 2, 4))


def render_tex_png(name: str, tex: str, color_hex: str, fontsize: int) -> None:
    fig = plt.figure(figsize=(9.5, 1.8), dpi=450)
    fig.patch.set_facecolor("black")
    fig.text(0.5, 0.5, f"${tex}$", color="white", fontsize=fontsize, ha="center", va="center")
    tmp = OUT_DIR / f"_tmp_{name}.png"
    fig.savefig(tmp, dpi=450, facecolor="black")
    plt.close(fig)

    gray = np.array(Image.open(tmp).convert("L"))
    tmp.unlink(missing_ok=True)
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


if __name__ == "__main__":
    for p in OUT_DIR.glob("*.png"):
        p.unlink()
    for k, (tex, col, fs) in FORMULAS.items():
        render_tex_png(k, tex, col, fs)
    print(f"Done: {len(FORMULAS)} LaTeX PNG assets in {OUT_DIR}")
