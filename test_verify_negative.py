"""Adversarial negative-control and directed-rounding regression suite for verify.py
(runs under python3 -B -O).

Injects 29 targeted mathematical and Lean-certificate perturbations across all 6 verification
suites (plus a directed-rounding & ambient-precision regression check) and verifies that every
single fault is caught with `VerificationError`. Zero third-party dependencies, zero bare `assert`s.
"""

from decimal import Decimal, getcontext
from fractions import Fraction
from pathlib import Path
import verify


class NegativeTestFailure(Exception):
    """Raised if an injected mathematical fault fails to trigger VerificationError."""


def expect_reject(name, fn, expected_substr=""):
    try:
        fn()
    except verify.VerificationError as exc:
        if expected_substr and expected_substr not in str(exc):
            raise NegativeTestFailure(
                f"[{name}] Rejected with unexpected message: {exc!r} (expected substring {expected_substr!r})"
            )
        return str(exc)
    raise NegativeTestFailure(f"[{name}] Injected fault was NOT rejected!")


def run_negative_suite():
    lean_root = Path(__file__).resolve().parent / "lean" / "ExactHydrohedron"
    diff_lean_src = (lean_root / "DiffusionDual.lean").read_text(encoding="utf-8")
    sound_lean_src = (lean_root / "SoundDual.lean").read_text(encoding="utf-8")

    tests = [
        # Suite 1: Diffusion primal-dual & small-D pinch
        ("01_wrong_uncond_b4_ref", lambda: verify.check_suite_1_diffusion_primal_dual({"b4_uncond_ref": 1.1883569}), "Unconditional b4_max mismatch"),
        ("02_wrong_pinch_x1_075", lambda: verify.check_suite_1_diffusion_primal_dual({"pinch_x1": 0.75}), "Pinch quadratic"),
        ("03_wrong_pinch_x1_085", lambda: verify.check_suite_1_diffusion_primal_dual({"pinch_x1": 0.85}), "Pinch quadratic"),
        ("04_impossible_gap_tol", lambda: verify.check_suite_1_diffusion_primal_dual({"gap_tol": -1.0}), "Duality gap"),
        ("05_out_of_domain_lam", lambda: verify.solve_diff_1atom(-5.0), "Failed to bracket"),

        # Suite 2: Exact rational certificates + mechanical Lean-integer AST correspondence
        ("06_bad_pi_enclosure_lo", lambda: verify.check_suite_2_exact_rational_certs({"pi_lo": Fraction(315, 100), "pi_hi": Fraction(316, 100)}), "pi not inside"),
        ("07_bad_pi_enclosure_hi", lambda: verify.check_suite_2_exact_rational_certs({"pi_lo": Fraction(313, 100), "pi_hi": Fraction(314, 100)}), "pi not inside"),
        ("08_inverted_pi_bounds", lambda: verify.check_suite_2_exact_rational_certs({"pi_lo": Fraction(315, 100), "pi_hi": Fraction(314, 100)}), "Invalid pi enclosure"),
        ("09_weak_hssw_witness_r", lambda: verify.check_suite_2_exact_rational_certs({"hssw_witness_r": Fraction(1, 2)}), "HSSW instability witness margin"),
        ("10_bad_diff_uncond_r0", lambda: verify.check_suite_2_exact_rational_certs({"diff_uncond_r0": Fraction(1, 2)}), "Unconditional diff rational cert failed"),
        ("11_bad_sound_cert_cs090", lambda: verify.check_suite_2_exact_rational_certs({
            "sound_rational_cases": [(Fraction(9, 10), Fraction(1, 2), Fraction(3, 4), 7)]
        }), "Sound rational cert failed"),
        ("12_bad_sound_cert_low_M", lambda: verify.check_suite_2_exact_rational_certs({
            "sound_rational_cases": [(Fraction(4, 5), Fraction(9, 10), Fraction(16, 25), 0)]
        }), "Sound rational cert failed"),
        ("13_mutated_lean_sound_090_int", lambda: verify.check_suite_2_exact_rational_certs({
            "sound_lean_src": sound_lean_src.replace("115029 * 82", "115028 * 82", 1)
        }), "Lean-to-Fraction correspondence mismatch in sound_1atom_strict_cs_090"),
        ("14_mutated_lean_sound_080_int", lambda: verify.check_suite_2_exact_rational_certs({
            "sound_lean_src": sound_lean_src.replace("let U2 : Int := 340801 * 340801", "let U2 : Int := 340800 * 340801", 1)
        }), "Lean-to-Fraction correspondence mismatch in sound_1atom_strict_cs_080"),
        ("15_mutated_lean_diff_uncond_int", lambda: verify.check_suite_2_exact_rational_certs({
            "diff_lean_src": diff_lean_src.replace("let tx_n : Int := 17480761", "let tx_n : Int := 17480760", 1)
        }), "Lean-to-Fraction correspondence mismatch in unconditional_diff_b4_strictly_below_hssw"),

        # Suite 3: Bottom-edge sharpness
        ("16_bottom_edge_alpha_gt_2_3", lambda: verify.check_suite_3_bottom_edge({"alpha_max": 0.70}), "Positive b2"),
        ("17_bottom_edge_alpha_1", lambda: verify.check_suite_3_bottom_edge({"alpha_max": 1.0}), "Positive b2"),

        # Suite 4: Sound quartic & global Stieltjes bound
        ("18_too_tight_c2_factor", lambda: verify.check_suite_4_sound_quartic_and_global_bound({"c2_factor": 4.0}), "Global Stieltjes bound failed"),
        ("19_negative_c2_factor", lambda: verify.check_suite_4_sound_quartic_and_global_bound({"c2_factor": -1.0}), "Global Stieltjes bound failed"),

        # Suite 5: Physical models
        ("20_acausal_mis_v_gt_1", lambda: verify.check_suite_5_physical_benchmarks({"v_mc_max": 1.05}), "Acausal MIS velocity"),
        ("21_wrong_rta_sound_radius", lambda: verify.check_suite_5_physical_benchmarks({"rta_sound_r_ref": 4.5313912}), "RTA sound complex-k radius mismatch"),
        ("22_wrong_boosted_mc_radius", lambda: verify.check_suite_5_physical_benchmarks({"boosted_mc_r_scale": 0.5}), "Boosted MC branch radius mismatch"),

        # Suite 6: Certified continuum sound dual/primal brackets, speed binding, & Table 2/3 outward rounding
        ("23_tampered_dual_r0_zero", lambda: verify.check_suite_6_certified_sound_brackets_and_a3_touch({"dual_r0_scale": 0}), "must have B > 0 and r0 > 0"),
        ("24_tampered_primal_cs_infeasible", lambda: verify.check_suite_6_certified_sound_brackets_and_a3_touch({"primal_cs_shift": "0.01"}), "infeasible c_s"),
        ("25_tampered_primal_mass_shortfall", lambda: verify.check_suite_6_certified_sound_brackets_and_a3_touch({"primal_mass_shortfall": "1e-12"}), "exact unit-mass check failed"),
        ("26_inward_rounded_table2_ub", lambda: verify.check_suite_6_certified_sound_brackets_and_a3_touch({"table2_ub_override": {"0.95": "0.452959"}}), "Table 2 printed UB not outward-rounded"),
        ("27_tampered_json_cs_substitution", lambda: verify.check_suite_6_certified_sound_brackets_and_a3_touch({"dual_cs_override": {"0.999": "0.99901"}}), "cs mismatch"),
        ("28_tampered_dual_atom_weight", lambda: verify.check_suite_6_certified_sound_brackets_and_a3_touch({"dual_atom_scale": "0.99"}), "Dual continuum enclosure failed"),
        ("29_inward_rounded_table3_diff_ub", lambda: verify.check_suite_6_certified_sound_brackets_and_a3_touch({"table3_diff_ub_override": {"3x3 SH (0.10,0.99,0.02)": "0.0843"}}), "Table 3 diffusion UB not outward-rounded"),
    ]

    for name, fn, substr in tests:
        expect_reject(name, fn, substr)

    # Regression check 30: directed-rounding ROUND_FLOOR/ROUND_CEILING, negative-quotient denominator, & prec=12 invariance
    old_prec = getcontext().prec
    try:
        getcontext().prec = 12
        lo15, hi15 = verify._dec_ln_point_bounds(Decimal("1.5"))
        neg_up = verify._CTX_UP.divide(Decimal(-1), Decimal(3))
        neg_dn = verify._CTX_DN.divide(Decimal(-1), Decimal(3))
        # Negative quotient -64/(15*pi_lo): denominator must round DOWN (_CTX_DN) so negative quotient is bounded from below
        den_dn = verify._CTX_DN.multiply(Decimal(15), verify._PI_LO)
        b4_lo = verify._CTX_DN.divide(Decimal(-64), den_dn)
    finally:
        getcontext().prec = old_prec
    ex_lo = 2 * verify.atanh_poly_lb(Fraction(1, 5), 35)
    ex_hi = ex_lo + Fraction(2, 73 * (5 ** 73)) * Fraction(25, 24)
    if not (lo15 <= verify._frac_to_dec_bounds(ex_lo)[0] and verify._frac_to_dec_bounds(ex_hi)[1] <= hi15):
        raise NegativeTestFailure(f"[30_directed_rounding] ln(1.5) enclosure broken under prec=12: [{lo15}, {hi15}]")
    if not (neg_up > Decimal("-0.33333333333333333333333333333333333333333333333334") and neg_dn < Decimal("-0.33333333333333333333333333333333333333333333333333")):
        raise NegativeTestFailure(f"[30_directed_rounding] negative ROUND_FLOOR/ROUND_CEILING check failed: {neg_dn}, {neg_up}")
    if not (b4_lo >= Decimal("-1.3582") and b4_lo <= Decimal("-1.358122")):
        raise NegativeTestFailure(f"[30_directed_rounding] negative-quotient lower bound check failed: {b4_lo}")

    print(f"test_verify_negative.py: ALL {len(tests)}/{len(tests)} injected faults rejected + directed-rounding regression passed under python3 -B -O.")


if __name__ == "__main__":
    run_negative_suite()
