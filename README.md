# Business Gravity Field Theory

**A Metzler Dynamical and Institutional Framework for Ecosystem Lock-In, Conditional Revenue Ceilings, and Formal Verification in Lean 4**

- **Author:** Qingyuan Shan (Maniphys Inc.) &middot; Correspondence: `shanqingyuan@manifold-s.com`
- **Interactive Monograph Homepage & Video Player:** [https://qshan2170.github.io/business-gravity-field/](https://qshan2170.github.io/business-gravity-field/)
- **Manuscript Formats (Elsevier `elsarticle` Preprint, *Journal of Economic Behavior & Organization* Style):**
  [Download Journal PDF (26 Pages)](paper/business_gravity_field_paper.pdf) &middot;
  [Read Interactive HTML Paper (Live)](https://qshan2170.github.io/business-gravity-field/paper.html) &middot;
  [Local HTML Source](paper/business_gravity_field_paper.html) &middot;
  [LaTeX Source (`main.tex`)](paper/arxiv/main.tex)
- **Standalone Formalization:** Lean `4.36.0` &middot; **59 audited domain theorems + constructive `OrderedField Rat` instantiation** (`0` `sorry`, `0` Mathlib dependencies, `0` `native_decide`, `0` `Classical.choice` across parametric proofs)
- **Empirical Panel:** 12 audited SEC EDGAR firms + 2 continuous business segments (`690` continuous quarters, `210` annual 10-K/20-F records) + open-source **Conditional Revenue Ceiling Predictor** (`simulator/ceiling_predictor.py`)

---

## 1. Visual Walkthrough & Video Explainer (16:9 English, 1080p)

The standalone 16:9 academic explainer walks through the axiomatic core (**A0–A7**), the dual-layer Jevons & Coase boundary, conditional revenue ceilings (**C1–C5**), vertical deterrence & BRW middleware rent division (**T4**), the exact game-theory non-subset theorem (**T5**), four industry cases (NVIDIA CUDA, ByteDance, AI coding wrappers, smartphone open-source shock), and the 12-firm SEC EDGAR validation panel:

- **Direct Browser Stream (GitHub Pages):** [Watch 1080p Explainer Video &amp; Chapter Player](https://qshan2170.github.io/business-gravity-field/#explainer-video)
- **Repository Video Assets:** [`video_16x9/business_gravity_field_explainer_16x9.mp4`](video_16x9/business_gravity_field_explainer_16x9.mp4) &middot; [English WebVTT Captions](video_16x9/business_gravity_field_explainer_16x9.vtt) &middot; [SRT Subtitles](video_16x9/business_gravity_field_explainer_16x9.srt)

[![Business Gravity Field Theory 16:9 Explainer Preview](video_16x9/poster_16x9.png)](https://qshan2170.github.io/business-gravity-field/#explainer-video)

---

## 2. Core Governing Equations & Key Conclusions

Here, *"business gravity field"* denotes a coupled planar Metzler positive-feedback system rather than a trade-gravity equation or physical analogy:

$$\dot{M} = \kappa Q - \delta M, \qquad \dot{Q} = F_0 + g_M M - \mu_0 Q - \gamma Q^2, \qquad G_0 \equiv \frac{\kappa g_M}{\delta \mu_0} = R_0^2$$

1. **Threshold Unification (`BGFModel`):** Classic strategic mechanisms occupy strict cross-sections of $G_0 = R_0^2$. Network effects operate on the numerator $\kappa g_M$ yet plateau finitely if churn leaves $G_0 < 1$. Economies of scale compress baseline dissipation $\mu_0$, raising linear revenue ceilings $Q^* = F_0 / \mu_0$ without inducing criticality when $\kappa g_M = 0$. Matthew-effect divergence holds strictly above criticality when $G_0 > 1$ and $\gamma = 0$.
2. **Competition & Exact Epistemic Scope (`T1`–`T5`):** Under quadratic congestion ($\gamma Q^2$) and duopoly rivalry ($\beta Q_1 Q_2$), **Theorem T2** separates anti-Matthew dilution from Lotka–Volterra winner-take-most concentration ($(\beta-\gamma)x_1 x_2 > b$). **Theorem T5** (`metzler_2x2_excludes_oscillatory_linearization`) proves that every $2\times 2$ Metzler Jacobian enforces non-negative discriminant $(\operatorname{tr} J)^2 - 4\det J \ge 0$, formally establishing that **general non-cooperative game theory is not a subset** of our model—Business Gravity Field Theory instead isolates analytically solvable monotone corridors of dynamic differential-game IO and BRW bargaining.
3. **Conditional Revenue Ceilings (`C1`–`C5`):** Every subcritical (`C1`: $Q^* = F_0 / (\mu_0(1-G_0))$) and quadratically congested (`C2`–`C4`) firm admits unique equilibrium brackets strictly monotone in $F_0, \kappa g_M, \mu_0, \delta, \gamma,$ and rival drag $\beta Q_{\mathrm{rival}}$, plus vertical profit split $b_{\mathrm{BRW}} = o_{\mathrm{mid}} + \rho(1 - o_{\mathrm{up}} - o_{\mathrm{mid}})$ (`C5`).
4. **Dual-Layer Jevons & Coase Boundary (`Prop 4.1`–`4.2`):** Retaining customers against rival price cuts $\Delta p$ requires $\Phi_{\mathrm{in}} < \Phi_{\mathrm{out}} - \Delta p$. Simultaneously, automated unit-cost declines ($\dot{c} < 0$) decouple gross-profit expansion from price deflation, while flat costs ($\dot{c} = 0$) erode gross margin under elastic discounting.
5. **Historical Validity & 2026–2030 Predictions (`P1`–`P4`):** Axioms **A0–A5** remain invariant across eras whenever repeated contracting deposits durable state $M(t)$ (from clearinghouses and coal steam expansion to EUV/CUDA stacks), explicitly excluding one-shot spot auctions and statutory price caps. For 2026–2030, the theory predicts wrapper compression toward $b_{\mathrm{BRW}} \to o_{\mathrm{mid}}$ (**P1**), congested single-function SaaS convergence toward stationary Fieller bands (**P2**), persistence of physical/compiler bottlenecks (**P3**), and congestion dilution across undifferentiated agent marketplaces (**P4**).

| Figure 1 · Metzler Phase Diagram & Bifurcation | Figure 2 · Dual-Layer Jevons & Coase Wedge |
| :---: | :---: |
| ![Metzler Phase Diagram](paper/figures/fig1_phase_diagram.png) | ![Dual-Layer Jevons and Coase Wedge](paper/figures/fig2_jevons_coase_boundary.png) |

| Figure 3 · BRW Bargaining Share & Deterrence Flip | Figure 5 · Conditional Ceilings & Endgame Corridor |
| :---: | :---: |
| ![BRW Bargaining and Deterrence Flip](paper/figures/fig3_bargaining_deterrence.png) | ![Conditional Ceilings and AI Supply-Chain Endgame](paper/figures/fig5_ai_supply_chain_endgame.png) |

---

## 3. Empirical Validation Across 12 Audited SEC EDGAR Firms

Using standalone quarterly and annual GAAP disclosures retrieved verbatim from SEC EDGAR XBRL `companyfacts` and `FilingSummary.xml` exhibits (`690` continuous quarters, `210` annual observations; native USD/TWD/EUR without synthetic FX smoothing):

![12-Firm Audited SEC EDGAR Empirical Validation](paper/figures/fig4_empirical_sec_validation.png)

- **Seasonal AR(2) + Newey–West HAC + Exact Fieller (1954) Identification Guards:** Every nonstationary platform and segment in our panel (**NVDA** $\hat{\phi}=1.1079$, **MSFT** $1.0515$, **AAPL\_SERVICES** $1.0144$, **AMZN** $1.0363$, **AMZN\_AWS** $1.0252$, **META** $1.0615$) triggers the automated unit-root guard rather than manufacturing spurious plateaus. Mature stationary **Dropbox (DBX)** ($\hat{\phi}=0.9694 < 1, \max|r|=0.9449$) identifies a tight finite annualized ceiling of **\$2,792.4M/yr** (exact 95% Fieller CI **[\$2,485.1M, \$3,518.5M]**, $+10.2\%$ above \$2,534.5M TTM).
- **Exact $C(10,3)=120$ Permutation Separation (Archetype I vs. II, excl. III):** Trailing 4-year CAGR averages **21.71%** in Archetype I (`n=7`) versus **6.42%** in Archetype II (`n=3`, $+15.29\text{ pp}$, two-sided exact Mann–Whitney $p = 0.0333$); operating margin averages **39.74%** vs. **26.21%** (one-sided MW $p = 0.0583$).
- **Holm-Corrected Andrews (1993) $\sup W$ Structural Breaks:** Detects regime persistence breaks exceeding the 1% asymptotic critical value (`16.45`) in **Chegg (CHGG)** ($\sup W = 27.04$ at `2024-09-30`, $\hat{\phi}: 0.963 \to 0.885$, $p_{\mathrm{Holm}} = 0.029$) and **Intel (INTC)** ($\sup W = 24.85$ at `2022-07-02`, $\hat{\phi}: 0.964 \to 0.437$, $p_{\mathrm{Holm}} = 0.029$).

---

## 4. Repository Architecture & Contents

| Directory | Contents | Purpose |
| :--- | :--- | :--- |
| [`lean/`](lean/) | [`BusinessGravityField.lean`](lean/BusinessGravityField.lean), [`verify.sh`](lean/verify.sh), [`verification_output.txt`](lean/verification_output.txt), [`theorem_lines.json`](lean/theorem_lines.json) | Standalone Lean `4.36.0` mechanization of Axioms **A0–A7**, Propositions `4.1–4.2`, Theorems `4.1` & `T1–T5`, Ceilings `C1–C5`, negative axiom independence, and constructive `Rat` witnesses (60 audited declarations total). |
| [`paper/`](paper/) | [`arxiv/main.tex`](paper/arxiv/main.tex), [`arxiv/references.bib`](paper/arxiv/references.bib), [`data/fetch_sec_edgar.py`](paper/data/fetch_sec_edgar.py), [`empirical_validation.py`](paper/empirical_validation.py), [`build_figures.py`](paper/build_figures.py), [`verify_latex.py`](paper/verify_latex.py), [`business_gravity_field_paper.pdf`](paper/business_gravity_field_paper.pdf), [`business_gravity_field_paper.html`](paper/business_gravity_field_paper.html) | Full Elsevier `elsarticle` (*JEBO* format) manuscript, 12-firm SEC EDGAR XBRL fetcher & provenance log (`DATA_PROVENANCE.md`), econometric pipeline, vector figure generator, HTML/PDF build toolchain, and automated Lean-to-LaTeX parity checker. |
| [`simulator/`](simulator/) | [`ceiling_predictor.py`](simulator/ceiling_predictor.py), [`test_ceiling_predictor.py`](simulator/test_ceiling_predictor.py), [`README.md`](simulator/README.md) | Open-source **Conditional Revenue Ceiling Predictor** combining exact IEEE/rational bracketed root certification (`Fraction` bisection implementing **C1–C5**) with empirical SEC EDGAR AR(2) + Fieller rolling backtests (`DBX` 15/15 quarterly origins). |
| [`video_16x9/`](video_16x9/) | [`business_gravity_field_explainer_16x9.mp4`](video_16x9/business_gravity_field_explainer_16x9.mp4), [`script.json`](video_16x9/script.json), [`frontend/`](video_16x9/frontend/), `*.vtt`, `*.srt`, [`poster_16x9.png`](video_16x9/poster_16x9.png) | English 1080p 30fps explainer video, synchronized subtitles, timeline metadata, and Chrome WebCodecs rendering bundle. |
| [`docs/`](docs/) | `index.html`, `paper.html`, `business_gravity_field_paper.pdf`, `styles.css`, `assets/`, `vendor/katex/` | Deployed static GitHub Pages monograph site (`https://qshan2170.github.io/business-gravity-field/`), generated directly by [`site/build_site.py`](site/build_site.py). |

---

## 5. Reproducing Verification, Econometrics, Simulator & Paper Locally

```bash
# 1. Verify all 60 Lean 4.36.0 declarations and inspect #print axioms output (requires lean >= 4.36.0)
bash lean/verify.sh

# 2. Run unit tests & CLI demos for the open-source Conditional Revenue Ceiling Predictor
PYTHONPATH=simulator python3 -m unittest discover -s simulator -v
python3 simulator/ceiling_predictor.py --preset ai_wrapper
python3 simulator/ceiling_predictor.py --firm DBX --backtest

# 3. Refresh SEC EDGAR panel (optional network fetch) & recompute econometrics + Figs 1–5
# python3 paper/data/fetch_sec_edgar.py
python3 paper/empirical_validation.py
python3 paper/build_figures.py

# 4. Verify 1-to-1 Lean/LaTeX/SEC parity and rebuild HTML + 26-page JEBO PDF + static homepage
python3 paper/verify_latex.py
python3 paper/build_paper_html_pdf.py
node paper/render_pdf.mjs
python3 site/build_site.py
```

---

## 6. Declaration of Generative AI, Acknowledgments & Citation

- **Declaration of Generative AI and AI-Assisted Technologies:** During the preparation of this work, the author utilized **Antigravity** and **Gemini 4 Neon** as engineering and writing-assistance tools to automate SEC EDGAR XBRL ingestion pipelines, construct Matplotlib figure scripts, format LaTeX tables, and assist with Lean 4 tactic engineering, and utilized **Claude Opus 5.5 High** for adversarial mathematical, econometric, and citation auditing. After using these tools, the author independently reviewed, executed, and verified every Lean proof, econometric computation, historical claim, and SEC filing source, and takes full responsibility for the content of the published work.
- **Acknowledgments:** The author gratefully acknowledges **Antigravity** and **Gemini 4 Neon** for technical assistance in Lean 4 proof mechanization, SEC data engineering, and site infrastructure, as well as **Claude Opus 5.5 High** for adversarial referee review spanning Axioms **A0–A7**, Theorem **T5**, Fieller interval guards, and Andrews structural break econometrics.

```bibtex
@article{shan2026businessgravity,
  author      = {Qingyuan Shan},
  institution = {Maniphys Inc.},
  title       = {Business Gravity Field Theory: A Metzler Dynamical and Institutional Framework for Ecosystem Lock-In, Conditional Revenue Ceilings, and Formal Verification in Lean 4},
  year        = {2026},
  note        = {Mechanized proofs in Lean 4.36.0, audited 12-firm SEC EDGAR pipeline, and open-source ceiling predictor at https://github.com/qshan2170/business-gravity-field}
}
```
