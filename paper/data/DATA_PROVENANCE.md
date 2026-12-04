# SEC EDGAR Data Provenance (`sec_10k_panel.csv` & `sec_10q_quarterly.csv`)

All financial figures in this repository are retrieved directly from official **SEC EDGAR** XBRL `companyfacts` JSON endpoints (`https://data.sec.gov/api/xbrl/companyfacts/CIK{cik}.json`) and audited `10-K` / `10-Q` / `20-F` HTML R-report schedules (`FilingSummary.xml`). Zero figures are hand-transcribed or forward-projected.

## 1. Universe & Scope Notes (12 Consolidated Firms + 2 Continuous Segments)

| Series ID | Ticker | SEC CIK | Filing Standard | Currency | Archetype | Sample Scope & M&A / Classification Notes |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| `NVDA` | NVDA | `0001045810` | 10-K / 10-Q | USD | I_Supercritical | Mellanox acquisition closed Apr 2020 (FY21 Q1); CUDA/NVLink platform flywheel. |
| `MSFT` | MSFT | `0000789019` | 10-K / 10-Q | USD | I_Supercritical | Activision Blizzard closed Oct 2023 (FY24 Q2); Q1 FY27 reorganized segments to Agents & Infra. |
| `AAPL` | AAPL | `0000320193` | 10-K / 10-Q | USD | I_Supercritical | Consolidated FY ends late Sep; Services Net sales disaggregated cleanly since FY19. |
| `AMZN` | AMZN | `0001018724` | 10-K / 10-Q | USD | I_Supercritical | AWS segment breaks out cloud infra margin separately from retail flywheel. |
| `META` | META | `0001326801` | 10-K / 10-Q | USD | I_Supercritical | Gross profit computed from Revenue minus CostOfRevenue where GrossProfit tag omitted. |
| `TSM` | TSM | `0001046179` | 20-F | TWD | I_Supercritical | 20-F IFRS filer (native TWD + audited SEC USD convenience translation); FY25 supplemented from 20-F R4.htm. |
| `ASML` | ASML | `0000937966` | 20-F | EUR | I_Supercritical | 20-F US GAAP filer in EUR; monopoly EUV lithography bottleneck. |
| `INTC` | INTC | `0000050863` | 10-K / 10-Q | USD | III_Structural_Break | Post-2021 foundry losses & server CPU erosion; Mobileye IPO 2022 / Altera 2025 restructuring. |
| `ZM` | ZM | `0001585521` | 10-K / 10-Q | USD | II_Subcritical_Congested | FY ends Jan 31; rapid pandemic surge followed by congested plateau (high gamma / bundled Teams rival). |
| `DBX` | DBX | `0001467623` | 10-K / 10-Q | USD | II_Subcritical_Congested | Mature SaaS synchronization utility plateauing near $2.5B/yr under OS bundling. |
| `CHGG` | CHGG | `0001364954` | 10-K / 10-Q | USD | III_Structural_Break | Zero-cost LLM complement shock (Nov 2022) flipped study-help deterrence and broke growth trajectory. |
| `ANSS` | ANSS | `0001013462` | 10-K / 10-Q | USD | II_Subcritical_Congested | Engineering multiphysics SaaS benchmark; series terminates Q1 2025 prior to Synopsys merger closing (Jul 2025). |
| `AAPL_SERVICES` | AAPL | `0000320193` | 10-K / 10-Q R3 | USD | I_Supercritical | Audited Apple Services net sales & gross margin directly from Consolidated Statements of Operations. |
| `AMZN_AWS` | AMZN | `0001018724` | 10-K / 10-Q Segment | USD | I_Supercritical | Audited Amazon Web Services net sales & operating income from Segment Information schedules. |

## 2. XBRL Tag Hierarchy & Accounting Harmonization

- **Revenue stitching (ASC 606 transition)**: Queries prioritize `us-gaap:RevenueFromContractWithCustomerExcludingAssessedTax`, then `us-gaap:Revenues`, `us-gaap:SalesRevenueNet`, `us-gaap:SalesRevenueGoodsNet`, and `ifrs-full:Revenue`, keeping the most recently filed audited value per period end date.
- **Margin & R&D harmonization**: `GrossProfit` (or `Revenues - CostOfRevenue` for Meta), `OperatingIncomeLoss` (`ifrs-full:ProfitLossFromOperatingActivities` for TSMC), and `ResearchAndDevelopmentExpense`.
- **TSMC FY2025 20-F**: TSMC's FY2025 Form 20-F (`0001628280-26-025362`, filed `2026-04-16`) had not yet populated the aggregate `companyfacts` endpoint as of retrieval; FY2025 consolidated TWD (`NT$3,809,054.3M`) and audited convenience USD (`$121,423.5M`) are parsed directly from Exhibit `R4.htm` in that filing.
- **Microsoft Segment Boundary Note**: In Q1 FY2027 (`2026-09-30`), Microsoft replaced its `Intelligent Cloud` segment with `Agents and Infra`. Rather than splice across incompatible segment definitions, Microsoft's primary econometric time series uses consolidated GAAP revenue continuously through FY2027 Q1 (`n=71`+ quarters), with Intelligent Cloud cited through FY2026 (`$137,791M`, `0001193125-26-323660`).

## 3. Standalone ~90-Day Quarterly Construction

SEC `10-K` filings frequently omit standalone Q4 3-month duration facts in XBRL. Where no direct 75–115 day Q4 observation exists in `companyfacts` or segment R-tables, standalone Q4 is computed algebraically as `FY (10-K) - 9M YTD (Q3 10-Q)`, tagged `derived_fy_minus_9m`, and stamped with both accession numbers.
