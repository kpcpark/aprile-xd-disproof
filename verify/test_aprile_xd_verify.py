"""Deterministic pytest verification suite for AprileXd (Cargese 2022 xd(P, k) Conjecture)."""

from __future__ import annotations

from fractions import Fraction
import json
from pathlib import Path
import subprocess
import sys

import pytest
import sympy as sp

VERIFY_DIR = Path(__file__).resolve().parent
sys.path.insert(0, str(VERIFY_DIR))

from aprile_xd_verify import (
    SEED,
    run_all_aprile_xd_verifications,
)

VERIFY_PATH = VERIFY_DIR / "aprile_xd_verify.py"
REQ_PATH = VERIFY_DIR / "requirements.txt"
RUNNER_PATH = VERIFY_DIR / "run_verify.py"


@pytest.fixture(scope="module")
def report() -> dict:
    return run_all_aprile_xd_verifications(SEED)


def test_top_level_contract_and_zero_error(report: dict) -> None:
    assert report["seed"] == SEED
    assert report["all_passed"] is True
    assert report["exact_zero_error"] is True
    assert report["max_abs_error"] == "0"
    for key in (
        "section_1_thm1_and_padding",
        "section_2_thm2_positive_criteria",
        "section_3_pn_sidon_lens_hyperplanes",
        "section_4_rigidity_b_exclusion_kernel",
        "section_5_asymptotic_bootstrap_thm4",
    ):
        assert key in report


def test_section_1_theorem1_non_normalized_and_padding(report: dict) -> None:
    s1 = report["section_1_thm1_and_padding"]
    assert s1["max_abs_error"] == "0"
    assert s1["delta3"]["xd_extra"] == 0 and s1["square"]["xd_extra"] == 0
    assert s1["prism_hexagon"]["xd_total"] == 3 and s1["prism_hexagon"]["xd_extra"] == 1
    assert s1["cube3"]["xd_extra"] == 0
    assert s1["octahedron"]["r6_xd_extra"] == 2 and s1["octahedron"]["r8_xd_extra"] == 0
    assert s1["non_normalized"]["shifted_hexagon"]["zero_in_P"] is False
    assert s1["non_normalized"]["shifted_hexagon"]["exact_bijection_verified"] is True
    assert s1["non_normalized"]["shifted_3cube"]["exact_bijection_verified"] is True
    assert s1["padding_lemma"]["prism_hex_r5_to_k6"]["gap_preserved"] is True
    assert s1["padding_lemma"]["split4d_N3_r20_to_k25"]["gap_preserved"] is True
    assert s1["padding_lemma"]["split4d_N3_r20_to_k25"]["max_abs_error"] == "0"


def test_section_2_theorem2_and_simplicial_gp(report: dict) -> None:
    s2 = report["section_2_thm2_positive_criteria"]
    assert s2["codim1_connected_prism"]["c_G"] == 1
    assert s2["codim1_connected_prism"]["dim_ker_T"] == 1
    assert s2["codim1_disconnected_split4d_N4"]["V_cap_L_size"] == 8
    assert s2["codim1_disconnected_split4d_N4"]["c_G"] == 2
    assert s2["codim1_disconnected_split4d_N4"]["dim_ker_T"] == 2
    assert s2["codim1_disconnected_split4d_N4"]["xd_extra"] == 1
    assert s2["codim1_disconnected_split4d_N4"]["z_zero_on_V_cap_L"] is True

    gp = s2["simplicial_gp_d2_e4"]
    assert gp["d"] == 2 and gp["e"] == 4
    assert gp["V_cap_L_empty"] is True
    assert gp["tri_face_vertex_counts"] == [3, 3, 3, 3, 3]
    assert gp["edge_tau_vertex_counts"] == [4, 4, 4, 4, 4]
    assert gp["gp_dim_F_cap_L_checks"] == 11
    assert gp["zero_col_free"] is True and gp["spanning_tree_uniqueness"] is True
    assert gp["dim_ker_T"] == 2 and gp["dim_ker_cap_colU"] == 2
    assert gp["max_abs_error"] == "0"


def test_section_3_pn_builds_hyperplanes_and_sidon(report: dict) -> None:
    s3 = report["section_3_pn_sidon_lens_hyperplanes"]
    assert s3["max_abs_error"] == "0"
    for N in (2, 3, 4):
        b = s3["locked_split_4d_builds"][f"N_{N}"]
        assert b["r"] == 4 * N + 8 and b["m"] == 2 * N * N + 8
        assert b["rkS"] == 4 and b["rkU"] == 5 and b["xd_extra"] == 1
        assert b["rkT"] == 4 * N + 6 and b["r_minus_rkT"] == 2
        assert b["cap_zero_slack_count"] == 2 * N * N
        assert b["min_B_slack"] == "2031/1040"
        assert b["linear_bounds_all"] is True
        assert b["strict_hyperplanes"]["Po_strict_hyperplanes"] == 2 * N * N + 8
        assert b["strict_hyperplanes"]["Qo_strict_hyperplanes"] == 4 * N + 8
        assert b["max_off_support_lp"] < 1e-11
        assert b["max_abs_error"] == "0"

    ts, s0, s1, t2, s2, t3, s3_sym = sp.symbols("ts s0 s1 t2 s2 t3 s3")
    det_211 = sp.Matrix([[1, t, s, -(t ** 2 + s ** 2)] for t, s in [(ts, s0), (ts, s1), (t2, s2), (t3, s3_sym)]]).det()
    assert sp.factor(sp.Poly(det_211, ts).LC()) == sp.factor((s0 - s1) * (t2 - t3))
    assert s3["sympy_sidon_211_leading_coeff"] == "(s0 - s1)*(t2 - t3)"
    assert s3["cap_5x5_coplanar_trivial_vs_nontrivial"] == [150, 0]

    for N, k_cl in ((8, 2), (12, 3)):
        cl = s3[f"clustered_sidon_N{N}"]
        assert cl["left_cluster_count"] >= k_cl and cl["right_cluster_count"] >= k_cl
        assert cl["sidon_verified"] is True and cl["nontrivial_coplanar_4tuples"] == 0


def test_section_4_rigidity_lens_and_b_exclusion(report: dict) -> None:
    s4 = report["section_4_rigidity_b_exclusion_kernel"]
    assert s4["max_abs_error"] == "0"
    assert s4["chord_crossing_identity"] is True
    assert s4["k33_vandermonde_identity"] is True
    assert s4["rect_2x2_height_locking"] is True
    assert s4["lens_disjointness_same_side_coeff"] == "rho*(rho - 1)/40"
    assert s4["lens_disjointness_cross_side_coeff"] == "rho*(rho + 1)/40"
    assert s4["free_z_rigidity_solution"] == "{b: 1, c: a, c20: 0, c21: 0, c22: z}"
    assert s4["W0W1_amgm_exact"] is True
    assert Fraction(s4["sigma_neg_width"]) > Fraction(11, 5)
    assert s4["sigma_pos_x2_strictly_lt_0071"] is True
    assert s4["lp_global_hits"] == 36 and s4["lp_non_global_hits"] == 0
    assert s4["B_lp_hits"] == 0 and s4["d4_cont_B_cases_2_55"] == 16
    assert s4["B_exact_cont_margin"] == "2/55"


def test_kernel_pullback_minus_a_regression(report: dict) -> None:
    m1 = report["section_4_rigidity_b_exclusion_kernel"]["minus_a_kernel_pullback"]
    assert m1["symbolic_T_tilde_z_zero"] is True
    assert m1["symbolic_pullback_I2_restriction"] is True
    assert m1["B_weight_is_minus_a"] is True
    checks = m1["concrete_a_checks"]
    assert [c["a"] for c in checks] == ["1/7", "1/2", "1", "3", "17/5"]
    for c in checks:
        assert c["neg_a_zero"] is True
        if c["a"] != "1":
            assert c["neg_inv_a_residual"] != "0"
        else:
            assert c["neg_inv_a_residual"] == "0"


def test_section_5_asymptotic_bootstrap_free_join_and_thm4(report: dict) -> None:
    s5 = report["section_5_asymptotic_bootstrap_thm4"]
    assert s5["max_abs_error"] == "0"
    assert s5["N0"] == 1_000_000 and s5["s"] == 500 and s5["r_max"] == 4_000_508
    assert s5["err_side"] == "207290322528/5"
    assert s5["miss_max_lt_N0_over_4"] is True
    for key in ("rR_eq_m_plus_s_plus_10", "rR_eq_2m_plus_s_plus_10"):
        assert s5["convex_quadratic_endpoint_proofs"][key]["f_at_1_negative"] is True
        assert s5["convex_quadratic_endpoint_proofs"][key]["f_at_ceil_2miss_max_negative"] is True
    for t_key, dim_exp in (("t_2", 7), ("t_3", 11)):
        fj = s5["free_join_N2_checks"][t_key]
        assert fj["dim_Pt"] == dim_exp
        assert fj["equals_blockDiag_exact"] is True
        assert fj["max_abs_error"] == "0"
    assert s5["thm4_affine_minorant_verified"] is True
    assert Fraction(s5["thm4_gap_slope"]) == Fraction(500, 4_000_508)
    assert s5["thm4_gap_slope_gt_1e_4"] is True


def test_standalone_verify_bundle_and_runner_cli() -> None:
    assert VERIFY_PATH.is_file()
    assert REQ_PATH.is_file()
    assert RUNNER_PATH.is_file()
    verify_lines = len(VERIFY_PATH.read_text(encoding="utf-8").splitlines())
    assert 1000 < verify_lines < 2000

    proc = subprocess.run(
        [sys.executable, str(RUNNER_PATH)],
        capture_output=True,
        text=True,
        check=False,
        timeout=120,
    )
    assert proc.returncode == 0, proc.stderr
    payload = json.loads(proc.stdout)
    assert payload["seed"] == SEED
    assert payload["all_passed"] is True
    assert payload["exact_zero_error"] is True
    assert payload["max_abs_error"] == "0"
    assert Fraction(payload["thm4_gap_slope"]) == Fraction(500, 4_000_508)
    assert payload["thm4_gap_slope_gt_1e_4"] is True
