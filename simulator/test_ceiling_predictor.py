#!/usr/bin/env python3
"""Unit and theoretical-invariant tests for ceiling_predictor.py."""

from __future__ import annotations

import unittest
from fractions import Fraction

from ceiling_predictor import (
    PRESETS,
    StructuralScenario,
    eval_congested_poly,
    evaluate_structural_scenario,
    load_firm_quarterly,
    estimate_ar2_fieller_from_series,
    rolling_origin_backtest,
)
import numpy as np


class TestBGFStructuralInvariants(unittest.TestCase):
    def test_all_presets_valid_certificates(self) -> None:
        for name, sc in PRESETS.items():
            res = evaluate_structural_scenario(sc)
            c2 = res["C2_congested_certificate"]
            if c2 is not None:
                self.assertTrue(c2["certificate_verified"], f"Preset {name} certificate failed")
                lo = Fraction(c2["bracket_lo_frac"])
                hi = Fraction(c2["bracket_hi_frac"])
                a = sc.kappa * sc.gM - sc.delta * sc.mu0
                self.assertLess(eval_congested_poly(lo, sc.delta, sc.gamma, a, sc.F0), 0)
                self.assertGreater(eval_congested_poly(hi, sc.delta, sc.gamma, a, sc.F0), 0)

    def test_c1_sensitivity_ratio_identity(self) -> None:
        F0 = Fraction(100)
        mu0 = Fraction(1, 2)
        G1 = Fraction(1, 2)
        G2 = Fraction(9, 10)
        q1 = F0 / (mu0 * (1 - G1))
        q2 = F0 / (mu0 * (1 - G2))
        self.assertEqual(q2 / q1, (1 - G1) / (1 - G2))
        res = evaluate_structural_scenario(PRESETS["near_critical"])
        self.assertIsNotNone(res["near_critical_warning"])

    def test_c2_monotone_comparative_statics(self) -> None:
        base = PRESETS["supercritical_platform"]
        higher_F0 = StructuralScenario(
            name="higher_F0",
            kappa=base.kappa, delta=base.delta, F0=base.F0 + 50,
            gM=base.gM, mu0=base.mu0, gamma=base.gamma,
        )
        lower_gamma = StructuralScenario(
            name="lower_gamma",
            kappa=base.kappa, delta=base.delta, F0=base.F0,
            gM=base.gM, mu0=base.mu0, gamma=base.gamma / 2,
        )
        r_base = evaluate_structural_scenario(base)["C2_congested_certificate"]["ceiling_point"]
        r_hiF = evaluate_structural_scenario(higher_F0)["C2_congested_certificate"]["ceiling_point"]
        r_loG = evaluate_structural_scenario(lower_gamma)["C2_congested_certificate"]["ceiling_point"]
        self.assertGreater(r_hiF, r_base)
        self.assertGreater(r_loG, r_base)

    def test_c2c_and_c2d_brackets(self) -> None:
        sup = evaluate_structural_scenario(PRESETS["supercritical_platform"])["C2_congested_certificate"]
        self.assertGreater(sup["ceiling_point"], sup["c2c_unforced_floor"])
        self.assertLessEqual(sup["ceiling_point"], sup["c2c_buffer_upper"])

        sub = evaluate_structural_scenario(PRESETS["congested_saas"])["C2_congested_certificate"]
        self.assertTrue(sub["c2d_subcritical_compressed_below_c1"])

    def test_c4_competitive_shocks_reduce_ceiling(self) -> None:
        base = PRESETS["congested_saas"]
        res = evaluate_structural_scenario(base, rival_mu_shock=Fraction(1, 5), quality_F0_drop=Fraction(100))
        q_base = res["C2_congested_certificate"]["ceiling_point"]
        self.assertLess(res["C4_shocked_ceilings"]["rival_drag_ceiling"], q_base)
        self.assertLess(res["C4_shocked_ceilings"]["quality_drop_ceiling"], q_base)

    def test_t4_c5_brw_bargaining_bounds_and_collapse(self) -> None:
        sc = StructuralScenario(
            name="boundary_collapse",
            kappa=Fraction(1, 4), delta=Fraction(1, 2), F0=Fraction(100),
            gM=Fraction(1, 5), mu0=Fraction(2, 5),
            o_up=Fraction(7, 10), o_mid=Fraction(3, 10), rho_brw=Fraction(1, 2),
        )
        res = evaluate_structural_scenario(sc)
        self.assertAlmostEqual(res["T4_C5_bargaining"]["u_brw"], 0.3)

        sc2 = PRESETS["ai_wrapper"]
        res2 = evaluate_structural_scenario(sc2)
        b = res2["T4_C5_bargaining"]
        self.assertGreaterEqual(b["u_brw"], b["o_mid"])
        self.assertLessEqual(b["u_brw"], 1.0 - b["o_up"])
        self.assertGreaterEqual(b["u_nash"], 0.0)
        self.assertLessEqual(b["u_nash"], 1.0)


class TestSECEmpiricalPipeline(unittest.TestCase):
    def test_dropbox_identifiable_and_nvidia_nonstationary_guard(self) -> None:
        dbx_rows = load_firm_quarterly("DBX")
        dbx_y = np.array([float(r["revenue_m"]) for r in dbx_rows])
        dbx_q = np.array([int(r["cal_q"][-1]) for r in dbx_rows])
        dbx_est = estimate_ar2_fieller_from_series(dbx_y, dbx_q)
        self.assertEqual(dbx_est["ceiling_status"], "Identified finite ceiling")
        self.assertGreater(dbx_est["ceiling_ann_m"], dbx_est["latest_ttm_m"])
        self.assertLess(dbx_est["fieller_95_low_m"], dbx_est["ceiling_ann_m"])
        self.assertGreater(dbx_est["fieller_95_high_m"], dbx_est["ceiling_ann_m"])

        bt = rolling_origin_backtest(dbx_rows)
        self.assertGreater(bt["origins_evaluated"], 5)

        nvda_rows = load_firm_quarterly("NVDA")
        nvda_y = np.array([float(r["revenue_m"]) for r in nvda_rows])
        nvda_q = np.array([int(r["cal_q"][-1]) for r in nvda_rows])
        nvda_est = estimate_ar2_fieller_from_series(nvda_y, nvda_q)
        self.assertEqual(nvda_est["ceiling_status"], "No identifiable finite ceiling")
        self.assertEqual(nvda_est["guard_reason"], "nonstationary_or_unit_root")


if __name__ == "__main__":
    unittest.main()
