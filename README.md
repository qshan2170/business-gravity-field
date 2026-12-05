# Business Gravity Field

**Companion Open-Source Repository for *"Installed-Base Pricing, Critical Mass, and Displacement Risk in Multi-Layer Ecosystems: Analytical Dynamics, Lean 4 Verification, and SEC EDGAR Evidence"***

- **Author:** Qingyuan Shan (Maniphys Inc.) &middot; Correspondence: `shanqingyuan@manifold-s.com`
- **Interactive Monograph Homepage & Video Player:** [https://qshan2170.github.io/business-gravity-field/](https://qshan2170.github.io/business-gravity-field/)
- **Manuscript Formats (23-Page Standard ArXiv Preprint):**
  [Download ArXiv PDF (23 Pages)](paper/business_gravity_field_paper.pdf) &middot;
  [ArXiv Submission Bundle (`arxiv_submission.tar.gz`)](paper/arxiv_submission.tar.gz) &middot;
  [Read Interactive HTML Paper (Live)](https://qshan2170.github.io/business-gravity-field/paper.html) &middot;
  [Local HTML Source](paper/business_gravity_field_paper.html) &middot;
  [LaTeX Source (`main.tex`)](paper/arxiv/main.tex)
- **Standalone Formalization:** Lean `4.36.0` &middot; **177 declarations (`3,891` lines), 87 `#print axioms`-audited theorems** (`0` `sorry`, `0` Mathlib dependencies, `0` `Classical.choice` across all `85` parametric proofs)
- **Empirical Panel:** **82 US-GAAP SEC EDGAR SaaS/cloud issuers (`2,317` firm-quarters, 2018Q1–2026Q3, incl. `19` acquired/distressed exits)** + **Upwind Viscosity HJB Solver** + **Open-Source Conditional Revenue Ceiling Predictor** (`simulator/ceiling_predictor.py`)

---

## 1. Visual Walkthrough & Video Explainer (16:9 English, 1080p)

The standalone 16:9 academic explainer walks through the axiomatic installed-base HJB core (**A0–A7**, **Lemma 1**), viscosity Skiba critical-mass shifts and partial-haircut cushioning (**Theorem 1**), $`\Theta`$-resolvent nonnegativity and Kamke linear majorants (**Theorem 2**), the exact two-layer budget spillover dichotomy vs. $`n \ge 3`$ cyclic oscillations (**Theorem 3**), dynamic BRW middleware rent division, and the 82-firm post-ASC 606 SEC EDGAR empirical panel:

- **Direct Browser Stream (GitHub Pages):** [Watch 1080p Explainer Video &amp; Chapter Player](https://qshan2170.github.io/business-gravity-field/#explainer-video)
- **Repository Video Assets:** [`video_16x9/business_gravity_field_explainer_16x9.mp4`](video_16x9/business_gravity_field_explainer_16x9.mp4) &middot; [English WebVTT Captions](video_16x9/business_gravity_field_explainer_16x9.vtt) &middot; [SRT Subtitles](video_16x9/business_gravity_field_explainer_16x9.srt)

[![Business Gravity Field 16:9 Explainer Preview](video_16x9/poster_16x9.png)](https://qshan2170.github.io/business-gravity-field/#explainer-video)

---

## 2. Core Governing Equations & Key Conclusions

Here, *"business gravity field"* denotes the open-source computational toolkit and a coupled installed-base feedback system over durable customer state $`M_t \ge 0`$ and pricing control $`p_t \ge 0`$ under S-shaped Hill demand feedback, quadratic congestion $`\gamma Q^2`$, and Poisson displacement shocks $`(\eta, \theta)`$ shrinking $`M_\tau = \theta M_{\tau^-}`$ ($`\theta \in [0, 1)`$):

```math
\dot{M}_t = \kappa Q(p_t, M_t) - \delta M_t, \qquad (r+\eta)V(M) = \max_{p \ge 0} \Bigl\{ (p-c)Q(p, M) + V'(M)\bigl[\kappa Q(p, M) - \delta M\bigr] \Bigr\} + \eta V(\theta M)
```

1. **Dynamic Lerner–Jevons Penetration Pricing (`Lemma 1`):** Along any interior optimum, $`\frac{p^* - (c - \kappa\psi)}{p^*} = \frac{1}{\varepsilon_D(p^*, M)}`$. Under exponential demand $`D(p)=e^{-\alpha p}`$, negative-margin penetration pricing ($`p^* < c`$) holds if and only if $`\kappa\psi > 1/\alpha`$ (free-tier corner $`p^*=0`$ when $`\kappa\psi \ge c + 1/\alpha`$), while steady-state shadow value $`\psi^* = \frac{(p^*/\varepsilon_D) Q_M}{r + \delta + \eta}`$ declines strictly in hazard $`\eta`$.
2. **Constrained Viscosity HJB, Skiba Bifurcation & Haircut Cushioning (`Theorem 1`):** For total exit ($`\theta = 0`$), Equation (HJB) reduces algebraically to effective discount rate $`r + \eta`$ up to salvage constant, proving $`\partial M_S / \partial \eta > 0`$ analytically via Dechert–Nishimura–Amir supermodularity and dynamic envelope identities. For partial retention ($`\theta \in (0, 1)`$), higher $`\theta`$ lifts $`V`$ globally ($`\partial V / \partial \theta \ge 0`$), while monotone Barles–Souganidis upwind finite differences with Richardson extrapolation ($`N \in \{400, 800, 1600\}`$, $`p \approx 0.85\text{--}0.89`$) verify strong critical-mass cushioning ($`M_S^\infty = 0.7774`$ at $`\eta=0.20, \theta=0`$ vs. $`M_S^\infty = 0.3578`$ at $`\eta=0.24, \theta=0.5`$) and strict $`\partial M_S / \partial \eta > 0`$ across all calibrated bistable sweeps.
3. **$`\Theta`$-Resolvent & Kamke Linear Majorant (`Theorem 2`):** The discounted hazard-adjusted resolvent $`[rI - A + \eta(I-\Theta)]^{-1}`$ is entrywise nonnegative iff $`G_{0,\mathrm{eff}}(\eta, \Theta) < 1`$; moat-only destruction ($`\theta_M=0, \theta_Q=1`$) retains strictly higher $`G_{0,\mathrm{eff}}`$ than total exit ($`\theta=0`$), and the global Hill-congested bound $`g(M) - \gamma Q^2 \le \frac{g_{\max}}{2 K_M} M`$ enforces $`V_{\mathrm{HJB}}(M_0) \le V_{\mathrm{Kamke}}(M_0)`$ whenever price enters $`\dot{M}_t`$ strictly through $`Q_t`$.
4. **Two-Layer Budget Spillover Dichotomy (`Theorem 3`):** Under all admissible diagonal and symmetric resource scalings ($`D_\theta A`$, $`A D_\theta`$, $`D_\theta^{1/2} A D_\theta^{1/2}`$) with $`0 \le g_2 \le g_1`$ and $`s = \sqrt{c_{12} c_{21}}`$, corner focus ($`\theta_1^* = 1, \rho^* = g_1`$) dominates diversification iff $`s \le g_1`$. For $`s > g_1`$, unique interior split $`\theta_1^* = \frac{s-g_2}{2s-g_1-g_2}`$ strictly raises $`\rho^* > g_1`$, and subcritical layers ($`g_1, g_2 < 1`$) ignite supercritical growth ($`\rho^* \ge 1`$) iff $`(1-g_1)(1-g_2) \le (s-1)^2`$. Whereas $`n=2`$ cooperative systems forbid complex roots, cyclic $`3\times 3`$ networks ($`x^3-r^3`$, discriminant $`-3r^2 < 0`$) mark the exact onset of oscillatory subdominant modes.

| Figure 1 · Upwind Viscosity HJB, Skiba Cushioning & Kamke Majorant | Figure 2 · Theorem 3 Two-Layer Spillover Phase Diagram |
| :---: | :---: |
| ![Upwind HJB Solution and Kamke Majorant](paper/figures/fig1_hjb_skiba_haircut.png) | ![Two-Layer Budget Spillover Dichotomy](paper/figures/fig2_budget_spillover_dichotomy.png) |

### 2.1 Classical Theories as Special Cases & Explicit Non-Subset Scope

**Seven strict limiting cases (`Proposition 1`):** (1) **Static Lerner (1934)** emerges at $`\kappa = 0`$, $`Q_M = 0`$, or $`\eta \to \infty`$ ($`\psi^* \to 0`$, `static_lerner_limit_zero_*`); (2) **Classic Jevons (1865)** volume rebound ($`\varepsilon > 1`$) emerges at constant unit cost $`\dot{c} = 0`$; (3) **Coase (1937) spot limit** emerges at symmetric/zero friction ($`\Phi_{\mathrm{in}} = \Phi_{\mathrm{out}}`$, `retention_asymmetry_necessary`); (4) **Deterministic Skiba (1978)** recovers at $`\eta = 0`$, and total exit $`\theta = 0`$ algebraically shifts $`r \mapsto r + \eta`$; (5) **Network effects & scale economies** stay plateaued at $`F_0 / (\mu_0(1 - G_0))`$ when $`G_0 < 1`$ or collapse to linear scale $`F_0 / \mu_0`$ when $`\kappa g_M = 0`$ ($`r = \eta = 0 \implies G_{0,\mathrm{eff}} = G_0`$, `theta_resolvent_reduces_to_classic_G0`); (6) **Verhulst logistic saturation** $`(\mu_0/\gamma)(G_0 - 1)`$ recovers at $`F_0 = 0, G_0 > 1`$ and **Matthew share divergence** holds iff $`(\beta - \gamma)x_1 x_2 > b`$; (7) **Static Nash (1950) / Coase core & foreclosure deterrence** emerge at $`\kappa = 0`$, $`o_{\mathrm{up}} \to 1`$, or $`C_{\mathrm{rep}} \downarrow 0`$ (`bargaining_collapse_corollaries`, `complement_shock_flips_deterrence`).

**Explicit non-subset boundaries:** General non-cooperative games (mixed-strategy cycles, incomplete-information Bayesian games, Folk theorems; ruled out for cooperative $`2\times 2`$ firms by `metzler_2x2_excludes_oscillatory_linearization`), negative cross-feedback ecologies ($`g_M < 0`$, disproved by `independence_neg_gM_breaks_discriminant`), and macroeconomic general equilibrium are **not** subsets of this theory.

---

## 3. Empirical Validation Across 82 Post-ASC 606 SEC EDGAR Issuers

Constructed directly from SEC EDGAR XBRL `companyfacts` (`2018Q1–2026Q3`, `2,317` quarterly filings across `82` US-GAAP software/cloud issuers including `19` acquired, taken-private, or distressed firms via resolved historical CIKs):

| Figure 3 · Module A: Growth/Toda–Yamamoto Panel VAR & Buffers | Figure 4 · Module B: Quarterly GenAI Event Study |
| :---: | :---: |
| ![Module A Panel VAR and Contract Liability Buffers](paper/figures/fig3_sec_panel_var_accounting_null.png) | ![Quarterly GenAI Event Study](paper/figures/fig4_genai_did_event_study.png) |

| Figure 5 · Module B 48-Spec Sensitivity & Exit Concentration | Figure 6 · Appendix C: Clark–West OOS & Log-Level PSY GSADF |
| :---: | :---: |
| ![Module B Sensitivity Curve and Attrition](paper/figures/fig5_chained_threshold_heterogeneity.png) | ![Clark-West OOS and Log-Level GSADF](paper/figures/fig6_lean4_architecture_and_oos.png) |

- **Module A — Flow-to-Moat Deposition & ASC 606 Amortization Separation:** Constructing Implied Billings $`B_t = Q_t + (M_t - M_{t-1})`$ removes baseline contract-liability amortization. Stationary YoY-growth Half-Panel Jackknife (HPJ) VARs ($`B=1,999`$) recover strong flow-to-moat deposition ($`\hat{\kappa} = +0.0777, p = 0.012`$ in Billings, $`N=1,773`$, 80 firms; $`+0.1805, p = 0.001`$ in Revenue, $`N=1,873`$, 82 firms), unchanged in post-transition `2019Q1+` subsamples. In Toda–Yamamoto VAR(2) log-levels ($`N=2,025`$, 81 common firms), a paired firm-cluster bootstrap rejects equality of Revenue vs. Billings lagged moat feedback ($`g_{\mathrm{TY}}^Q = +0.0997`$ vs. $`g_{\mathrm{TY}}^B = -0.0538`$, $`\Delta = +0.1534`$, $`p = 0.005`$), while the Model-to-Data Bridge places average post-ASC 606 issuers in the globally stable subcritical regime ($`\hat{\rho}_{\mathrm{HPJ}} = 0.861 [0.655, 0.966]`$, $`G_{\mathrm{eff}} = 0.0875 [0.000, 0.321]`$).
- **Module B — Nov 2022 GenAI Shock & Honest Causal Scope:** Over `2021Q1–2026Q2` (`80` issuers with pre-shock coverage; excluding post-Nov-2022 XBRL starters `NCNO`, `TEAM`), unconditional exposure is null ($`\hat{\beta} = -0.0038`$, Webb WCB $`p = 0.764`$). Conditioning on pre-2022 upfront contract-liability depth ($`\mathrm{Exp} \times z_{\mathrm{LowMoat}} \times \mathrm{Post}`$), exposed low-buffer tools decelerate by **-2.81 pp** per SD in Billings (Webb WCB $`p = 0.0090`$, BH $`q = 0.0234`$) and **-2.42 pp** in Revenue (WCB $`p = 0.0305`$, $`q = 0.0234`$), with `48/48` negative estimates across the specification curve (`32/48` $`p<0.05`$) and all three distressed exits (`CHGG`, `YEXT`, `VERI`) concentrated in the $`+1`$ cohort (`3/25` vs. `0/57`, Fisher $`p = 0.0260`$). Because business-model controls (`Usage/SMB/OpMargin`) attenuate Billings ($`p_{\mathrm{WCB}} = 0.132`$) and Rambachan–Roth worst-case bounds break down tightly ($`\bar{M}^* \le 10^{-4}`$), Module B is reported strictly as **suggestive conditional balance-sheet evidence**.
- **Appendix C Diagnostics:** Drift-adjusted log-level PSY GSADF (`B=400`) yields pooled Fisher $`\chi^2 = 23.84`$ ($`\mathrm{df}=20, p=0.2495`$), consistent with aggregate log-level boundedness, while expanding-window Clark–West nested OOS tests reject constant growth in **`53.0%`** of `66` SEC V5 issuers ($`T \ge 22`$) at $`p < 0.10`$ (median $`t = 1.53`$).

---

## 4. Repository Architecture & Contents

| Directory | Contents | Purpose |
| :--- | :--- | :--- |
| [`lean/`](lean/) | [`BusinessGravityField.lean`](lean/BusinessGravityField.lean), [`verify.sh`](lean/verify.sh), [`verification_output.txt`](lean/verification_output.txt), [`theorem_lines.json`](lean/theorem_lines.json) | Standalone Lean `4.36.0` core (`3,891` lines, `177` declarations, `87` `#print axioms`-audited theorems covering `BGFModel`, Propositions, Ceilings `C1–C5`, Lemma `1`, Theorem `2` resolvent/majorant, Proposition `1` limiting reductions, Theorem `3` spillover dichotomy + `3×3` cycles, and constructive `Rat` witnesses). |
| [`paper/`](paper/) | [`arxiv/main.tex`](paper/arxiv/main.tex), [`arxiv/references.bib`](paper/arxiv/references.bib), [`hjb_skiba_solver.py`](paper/hjb_skiba_solver.py), [`data/fetch_sec_panel_v5.py`](paper/data/fetch_sec_panel_v5.py), [`empirical_validation_v5.py`](paper/empirical_validation_v5.py), [`build_figures.py`](paper/build_figures.py), [`verify_latex.py`](paper/verify_latex.py), [`arxiv_submission.tar.gz`](paper/arxiv_submission.tar.gz), [`business_gravity_field_paper.pdf`](paper/business_gravity_field_paper.pdf) | 23-page standard ArXiv manuscript + `anc/` verification bundle, monotone upwind Barles–Souganidis HJB solver (`hjb_skiba_results.json`), 82-firm survivorship-aware SEC EDGAR fetcher & provenance log (`DATA_PROVENANCE_V5.md`), HPJ/TY/DiD econometric pipeline, publication figure generator, and automated Lean-to-LaTeX parity checker. |
| [`simulator/`](simulator/) | [`ceiling_predictor.py`](simulator/ceiling_predictor.py), [`test_ceiling_predictor.py`](simulator/test_ceiling_predictor.py), [`README.md`](simulator/README.md) | Open-source **Conditional Revenue Ceiling & Multi-Layer Allocator** implementing exact rational `Fraction` root certification (`C1–C5`), Theorem 2 $`\Theta`$-resolvent screening (`--eta`), Theorem 3 two-layer allocation (`--two-layer`), ASC 606 Billings waterfall (`--billings-firm`), and SEC AR(2) + Fieller backtests (`9/9` unit tests). |
| [`video_16x9/`](video_16x9/) | [`business_gravity_field_explainer_16x9.mp4`](video_16x9/business_gravity_field_explainer_16x9.mp4), [`script.json`](video_16x9/script.json), [`frontend/`](video_16x9/frontend/), `*.vtt`, `*.srt`, [`poster_16x9.png`](video_16x9/poster_16x9.png) | English 1080p 30fps explainer video, synchronized subtitles, timeline metadata, and Chrome WebCodecs rendering bundle. |
| [`docs/`](docs/) | `index.html`, `paper.html`, `business_gravity_field_paper.pdf`, `styles.css`, `assets/`, `vendor/katex/` | Deployed static GitHub Pages monograph site ([live URL](https://qshan2170.github.io/business-gravity-field/)), generated directly by [`site/build_site.py`](site/build_site.py). |

---

## 5. Reproducing Verification, HJB Solver, Econometrics, Simulator & Paper Locally

```bash
# 1. Verify all 87 audited Lean 4.36.0 theorems (177 total decls) and inspect #print axioms output
bash lean/verify.sh

# 2. Run simulator unit tests & CLI diagnostics (two-layer Theorem 3, hazard resolvent, SEC backtest)
PYTHONPATH=simulator python3 -m unittest discover -s simulator -v
python3 simulator/ceiling_predictor.py --two-layer --g1 0.70 --g2 0.55 --c12 0.90 --c21 0.85
python3 simulator/ceiling_predictor.py --preset ai_wrapper --eta 0.15 --theta-M 0.25 --theta-Q 0.50
python3 simulator/ceiling_predictor.py --billings-firm DOCU

# 3. Recompute upwind HJB Skiba sweeps, SEC EDGAR econometrics, and Figs 1–6
python3 paper/hjb_skiba_solver.py
python3 paper/empirical_validation_v5.py
python3 paper/build_figures.py

# 4. Verify Lean-to-LaTeX parity and rebuild HTML + Tectonic PDF + static homepage
python3 paper/verify_latex.py
python3 paper/build_paper_html_pdf.py
python3 site/build_site.py
```

---

## 6. Declaration of Generative AI, Acknowledgments & Citation

- **Declaration of Generative AI and AI-Assisted Technologies:** During the preparation of this work, the author utilized **Antigravity** and **Gemini 4 Neon** for SEC EDGAR XBRL ingestion pipelines, numerical HJB and Matplotlib scripts, LaTeX formatting, and Lean 4 tactic engineering, and utilized **Claude Opus 5.5 High** for adversarial mathematical, econometric, and citation auditing. The author independently verified every Lean proof, numerical residual, econometric script, historical reference, and SEC filing source.
- **Acknowledgments:** I thank **Antigravity** and **Gemini 4 Neon** for research engineering, numerical verification, and Lean 4 formalization assistance, and acknowledge adversarial theoretical and econometric review rounds conducted with **Claude Opus 5.5 High**.

```bibtex
@article{shan2026businessgravity,
  author      = {Qingyuan Shan},
  institution = {Maniphys Inc.},
  title       = {Installed-Base Pricing, Critical Mass, and Displacement Risk in Multi-Layer Ecosystems: Analytical Dynamics, Lean 4 Verification, and SEC EDGAR Evidence},
  year        = {2026},
  note        = {Mechanized 177-decl / 87-theorem Lean 4.36.0 core, upwind HJB solver, 82-firm SEC EDGAR pipeline, and open-source diagnostics at https://github.com/qshan2170/business-gravity-field}
}
```
