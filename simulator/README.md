# Conditional Revenue Ceiling & Multi-Layer Allocator (`simulator`)

Open-source CLI and Python library translating **Business Gravity Field** theorems (**C1–C5**, **Lemma 1**, **Theorems 1–3**, **T1–T5**) into exact rational structural certificates, hazard-adjusted resolvent screens, two-layer budget allocation boundaries, and reduced-form SEC EDGAR diagnostics.

## Components

- **Exact `fractions.Fraction` Structural Engine**: Evaluates $G_0 = (\kappa g_M)/(\delta \mu_0)$, linear subcritical ceilings (**C1**), near-criticality $1/(1-G_0)$ warnings, certified rational bisection brackets `[lo, hi]` satisfying $f(\text{lo}) < 0 < f(\text{hi})$ (**C2**), competitive shock reductions (**C4**), duopoly invasion threshold $Q_{1,\text{crit}}$ (**T1**), and asymmetric BRW bottleneck bargaining splits $b_{\text{BRW}}$ (**T4 / C5**).
- **V5 Theorem 1/2/3 Diagnostics**:
  - `--two-layer` (`--g1`, `--g2`, `--c12`, `--c21`): Evaluates **Theorem 3** exact spillover threshold $s = \sqrt{c_{12} c_{21}}$ vs.\ $\max(g_1, g_2)$, unique interior budget optimum $(\theta_1^*, \rho^*)$, and subcritical diversified ignition criterion $(1-g_1)(1-g_2) \le (s-1)^2$.
  - `--eta`, `--theta-M`, `--theta-Q`: Evaluates **Theorem 2** $\Theta$-haircut resolvent $G_{0,\mathrm{eff}}(\eta, \Theta)$ and effective displacement-hazard damping alongside **C1–C5** structural presets.
  - `--billings-firm`: Evaluates **Module A/B** SEC V5 post-ASC 606 Implied Billings $B_t = Q_t + \Delta M_t$ waterfall and pre-2022 contract-liability buffer depth $M/Q$ directly on `../paper/data/sec_saas_panel_v5.csv`.
- **Reduced-Form SEC EDGAR Estimator & Causal Backtest**: Fits seasonal AR(2) with Newey-West HAC (`L=4`) covariance and exact Fieller (1954) 95% intervals directly from `../paper/data/sec_10q_quarterly.csv`, enforcing unit-root and Fieller-denominator existence guards (`No identifiable finite ceiling`).

## Quick Start

```bash
# 1. Theorem 3 two-layer budget spillover dichotomy (--two-layer)
python3 simulator/ceiling_predictor.py --two-layer --g1 0.70 --g2 0.55 --c12 0.90 --c21 0.85

# 2. Structural preset with Theorem 1/2 Poisson displacement hazard & partial retention
python3 simulator/ceiling_predictor.py --preset ai_wrapper --eta 0.15 --theta-M 0.25 --theta-Q 0.50

# 3. Module A/B post-ASC 606 Implied Billings waterfall & M/Q buffer (82-firm SEC V5 panel)
python3 simulator/ceiling_predictor.py --billings-firm DOCU

# 4. Legacy SEC EDGAR quarterly AR(2) + Fieller ceiling & causal rolling backtest
python3 simulator/ceiling_predictor.py --firm DBX --backtest
python3 simulator/ceiling_predictor.py --firm NVDA --json

# 5. Run verified test suite (9/9 unit tests)
PYTHONPATH=simulator python3 -m unittest discover -s simulator -v
```
