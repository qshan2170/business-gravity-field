# Conditional Revenue Ceiling Predictor (`simulator`)

Open-source CLI and Python library translating **Business Gravity Field Theory** theorems (**C1–C5**, **T1–T5**) into reproducible structural scenario certificates and causal reduced-form SEC EDGAR projections.

## Components

- **Exact `fractions.Fraction` Structural Engine**: Evaluates $G_0 = (\kappa g_M)/(\delta \mu_0)$, linear subcritical ceilings (**C1**), near-criticality $1/(1-G_0)$ warnings, certified rational bisection brackets `[lo, hi]` satisfying $f(\text{lo}) < 0 < f(\text{hi})$ (**C2**), competitive shock reductions (**C4**), duopoly invasion threshold $Q_{1,\text{crit}}$ (**T1**), and asymmetric BRW bottleneck bargaining splits $b_{\text{BRW}}$ (**T4 / C5**).
- **Reduced-Form SEC EDGAR Estimator & Causal Backtest**: Fits seasonal AR(2) with Newey-West HAC (`L=4`) covariance and exact Fieller (1954) 95% intervals directly from `../paper/data/sec_10q_quarterly.csv`, enforcing unit-root and Fieller-denominator existence guards (`No identifiable finite ceiling`).

## Quick Start

```bash
# Run built-in presets (ai_wrapper, supercritical_platform, congested_saas, near_critical)
python3 ceiling_predictor.py --preset ai_wrapper

# Estimate SEC EDGAR quarterly AR(2) + Fieller ceiling and causal rolling backtest
python3 ceiling_predictor.py --firm DBX --backtest

# Check unit-root guard on supercritical compounder
python3 ceiling_predictor.py --firm NVDA --json

# Custom parameters
python3 ceiling_predictor.py --kappa 0.5 --delta 0.5 --F0 200 --gM 0.6 --mu0 0.5 --gamma 0.0002

# Run test suite
python3 -m unittest discover -v
```
