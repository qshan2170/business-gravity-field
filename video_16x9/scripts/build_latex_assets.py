#!/usr/bin/env python3
"""Render crisp transparent 450 DPI English LaTeX PNG assets for the 16:9 academic explainer (Part I + Part II only)."""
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
    # Core Metzler & Gravity Number
    "f_ode": (r"\dot{M} = \kappa Q - \delta M, \quad \dot{Q} = F_0 + g_M M - \mu_{\mathrm{eff}} Q", "#131720", 22),
    "f_G_def": (r"G = \frac{\kappa g_M}{\delta \mu_{\mathrm{eff}}}", "#1D4E89", 30),
    "f_G_ge1": (r"G = \frac{\kappa g_M}{\delta \mu_{\mathrm{eff}}} \geq 1", "#2E6F5E", 28),
    "f_G_lt1": (r"G < 1", "#B4432C", 26),
    "f_G_eq1": (r"G = 1", "#1D4E89", 24),
    "f_G_gt1": (r"G > 1", "#2E6F5E", 26),
    "f_Q_ceil": (r"Q^* = \frac{F_0}{\mu_{\mathrm{eff}}}", "#B4432C", 26),
    # Axiom II: Coase, Jevons, Deterrence, Nash
    "f_coase": (r"\Phi_{\mathrm{in}} < \Phi_{\mathrm{out}}", "#1D4E89", 25),
    "f_jevons": (r"\frac{\dot{Q}}{Q} > -\frac{\dot{p} - \dot{c}}{p - c}, \quad \dot{c} < 0", "#2E6F5E", 21),
    "f_multilayer": (r"r_v < b < r_v + R_{\mathrm{extra}}", "#92400E", 22),
    "f_deter": (r"\Pi_{\mathrm{fwd}} - \Pi_{\mathrm{sup}} \leq C_{\mathrm{rep}} + C_{\mathrm{switch}} + L_{\mathrm{order}}", "#131720", 19),
    "f_b_def": (r"b_{\mathrm{mid}}^* = (1 - o_{\mathrm{up}})\,\rho", "#1D4E89", 28),
    # Symbol Chips
    "sym_kappa": (r"\kappa", "#1D4E89", 28),
    "sym_gM": (r"g_M", "#2E6F5E", 28),
    "sym_delta": (r"\delta", "#B4432C", 28),
    "sym_mueff": (r"\mu_{\mathrm{eff}}", "#92400E", 25),
    "sym_F0": (r"F_0", "#B4432C", 26),
    "sym_oup": (r"o_{\mathrm{up}}", "#B4432C", 27),
    "sym_rho": (r"\rho", "#1D4E89", 27),
    "sym_bmid": (r"b_{\mathrm{mid}}^*", "#2E6F5E", 27),
    "sym_Crep": (r"C_{\mathrm{rep}}", "#B4432C", 24),
    # Real-World Case Verdicts
    "f_case_bd": (r"R_{\mathrm{extra}} > 0, \;\; \kappa g_M \gg \delta \mu_{\mathrm{eff}} \Rightarrow G \gg 1", "#92400E", 20),
    "f_case_coding": (r"C_{\mathrm{rep}} \downarrow, \;\; o_{\mathrm{up}} \to 1 \Rightarrow b_{\mathrm{mid}}^* \to 0", "#B4432C", 21),
    "f_case_nvda": (r"\dot{c} < 0, \;\; \Phi_{\mathrm{in}} \ll \Phi_{\mathrm{out}} \Rightarrow 32.31\times", "#2E6F5E", 21),
    "f_case_android": (r"dC \downarrow \Rightarrow C_{\mathrm{rep}} \downarrow \;\; (\mathrm{Flip:}\; \mathrm{Prop.\;3.9})", "#1D4E89", 20),
    "f_case_video": (r"o_{\mathrm{up}} \ll 1, \;\; C_{\mathrm{switch}} + L_{\mathrm{order}} \uparrow, \;\; \rho \to 1", "#2E6F5E", 20),
    # Unification of Classical Effects
    "f_eff_net": (r"\kappa > 0, \; g_M > 0 \;\; \mathrm{capped\;if}\;\; G < 1", "#1D4E89", 21),
    "f_eff_scale": (r"\mu_{\mathrm{eff}}' < \mu_{\mathrm{eff}} \;\; (\kappa g_M = 0 \Rightarrow G = 0)", "#92400E", 20),
    "f_eff_matthew": (r"(\beta - \gamma) x_1 x_2 > b \Leftrightarrow \mathrm{Relative\;Share}\uparrow \;\; (\mathrm{T2})", "#2E6F5E", 19),
    # Rational Consistency & SEC Validation
    "f_rat": (r"\mathrm{BGFOrderedField}\;\mathbb{Q} \quad (\mathrm{59\;Thms,\;0\;sorry})", "#1D4E89", 21),
}


def hex_to_rgb(h: str) -> tuple[int, int, int]:
    h = h.lstrip("#")
    return tuple(int(h[i:i + 2], 16) for i in (0, 2, 4))


def render_tex_png(name: str, tex: str, color_hex: str, fontsize: int) -> None:
    fig = plt.figure(figsize=(8.5, 1.8), dpi=450)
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
