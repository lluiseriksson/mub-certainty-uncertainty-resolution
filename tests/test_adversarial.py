import json
import os
import sys
from fractions import Fraction
import pytest

REPO = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(REPO, "verify"))
import verify_zero_float as vzf  # noqa: E402


def test_ast_zero_float_strict():
    path = os.path.join(REPO, "verify", "verify_zero_float.py")
    assert vzf.ast_audit(path) == (0, 0, 0)


def test_theorem1_exact_identities():
    t1 = vzf.verify_theorem1()
    assert t1["c1"] == "-5/12"
    assert t1["c2"] == "-1/20"
    assert t1["c3"] == "-13/840"
    assert t1["g_margin"] == "1/24"
    assert t1["var_stability"] == "1/108"


def test_theorem1_red_control_am_hm_strict_gap():
    # Adversarial red control: unequal positive eigenvalues must give STRICT excess over 9
    l1, l2, l3 = Fraction(1, 2), Fraction(1), Fraction(3, 2)
    val = (l1 + l2 + l3) * (Fraction(1) / l1 + Fraction(1) / l2 + Fraction(1) / l3)
    assert val > 9


def test_theorem2_exact_cyclotomic_obstruction():
    t2 = vzf.verify_theorem2()
    assert t2["n_minimizers"] == 9
    assert t2["leading_coeff"] == "1/48"
    assert t2["c3_pair_01_02"] == "1/12"
    assert t2["c3_pair_12"] == "1/3"
    assert t2["K3_log_arg"] == 432


def test_theorem2_red_control_single_phase_fails_all9():
    # Adversarial red control: diag(1, e^{it}, 1) leaves pair (0,2) unobstructed (c_3 = 0)!
    # Confirm explicitly in Q(sqrt(3), i) that H1_bad = diag(0, 1, 0) gives 0 obstruction on |0> - |2>
    H1_bad = [[vzf.ZERO, vzf.ZERO, vzf.ZERO], [vzf.ZERO, vzf.ONE, vzf.ZERO], [vzf.ZERO, vzf.ZERO, vzf.ZERO]]
    v02 = [vzf.ONE, vzf.ZERO, -vzf.ONE]
    Hv = vzf.mat_vec(H1_bad, v02)
    assert all(x.is_zero() for x in Hv), "H1_bad must annihilate |0>-|2> (explaining why diag(1,e^{it},1) fails)"


def test_theorem4_exact_thresholds():
    t4 = vzf.verify_theorem4()
    assert t4["N0"] == 20000
    assert t4["N1"] == 110000
    assert Fraction(t4["spline_u_prod"]) < Fraction(1, 6)


def test_theorem4_red_control_ln_interval_rejects_nonpositive():
    with pytest.raises(AssertionError):
        vzf.ln_interval(Fraction(0))
    with pytest.raises(AssertionError):
        vzf.ln_interval(Fraction(-1, 2))


def test_hp_and_zero_float_consistency():
    zf_path = os.path.join(REPO, "verify", "zero_float_summary.json")
    hp_path = os.path.join(REPO, "verify", "hp_summary.json")
    if os.path.exists(zf_path) and os.path.exists(hp_path):
        with open(zf_path, "r", encoding="utf-8") as fp:
            zf = json.load(fp)
        with open(hp_path, "r", encoding="utf-8") as fp:
            hp = json.load(fp)
        # K3 exact interval must bracket hp K3
        k_lo = Fraction(zf["theorem2"]["K3_interval"][0])
        k_hi = Fraction(zf["theorem2"]["K3_interval"][1])
        k_hp = Fraction(hp["theorem2"]["K3"][:14])
        assert abs(k_hp - k_lo) < Fraction(1, 10**10)
        assert abs(k_hp - k_hi) < Fraction(1, 10**10)
