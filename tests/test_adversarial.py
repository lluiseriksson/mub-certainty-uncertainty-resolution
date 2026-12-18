import json
import os
import sys
from fractions import Fraction
import numpy as np
import pytest

REPO = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(REPO, "verify"))
import verify_zero_float as vzf  # noqa: E402
import hp_check as hpc  # noqa: E402


def test_ast_zero_float_strict():
    path = os.path.join(REPO, "verify", "verify_zero_float.py")
    assert vzf.ast_audit(path) == (0, 0, 0)


def test_directed_outward_rounding_containment():
    # Exact test of outward floor/ceil on positive, negative, and boundary rationals
    for q in [Fraction(21546099877542815, 10**18), Fraction(-1234567, 10**6), Fraction(54609257, 10**4)]:
        lo_s = vzf.frac_to_dec_floor(q, 6)
        hi_s = vzf.frac_to_dec_ceil(q, 6)
        assert Fraction(lo_s) <= q <= Fraction(hi_s)
        assert Fraction(hi_s) - Fraction(lo_s) <= Fraction(1, 10**6)


def test_theorem1_exact_identities():
    t1 = vzf.verify_theorem1()
    assert t1["c1"] == "-5/12"
    assert t1["c2"] == "-1/20"
    assert t1["c3"] == "-13/840"
    assert t1["g_margin"] == "1/24"
    assert t1["lb_stability"] == "1/9"
    assert t1["ub_stability"] == "1/45"
    assert t1["width_stability"] == "2/15"
    assert t1["var_stability"] == "1/108"


def test_theorem1_red_control_am_hm_strict_gap():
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
    # Adversarial red control: diag(1, e^{it}, 1) annihilates |0>-|2>
    H1_bad = [[vzf.ZERO, vzf.ZERO, vzf.ZERO], [vzf.ZERO, vzf.ONE, vzf.ZERO], [vzf.ZERO, vzf.ZERO, vzf.ZERO]]
    v02 = [vzf.ONE, vzf.ZERO, -vzf.ONE]
    Hv = vzf.mat_vec(H1_bad, v02)
    assert all(x.is_zero() for x in Hv)


def test_theorem3_mub9_exact_witness_and_red_control():
    t3 = vzf.verify_theorem3_mub9()
    assert t3["n_bases"] == 10
    assert t3["total_zeros"] == 40
    # Adversarial red control: flipping one entry of witness breaks flatness
    mubs, v9_bad = vzf.build_mub9_and_witness()
    v9_bad[0] = -v9_bad[0]
    flat_all = True
    expected = [Fraction(0)] * 4 + [Fraction(1, 5)] * 5
    for m in range(10):
        u = vzf.mat_vec(mubs[m], v9_bad)
        probs = [x.norm2_rational() / 5 for x in u]
        if sorted(probs) != expected:
            flat_all = False
            break
    assert not flat_all, "Sign-flipped witness must not remain flat in all 10 bases"


def test_theorem4_exact_thresholds():
    t4 = vzf.verify_theorem4()
    assert t4["N0"] == 20000
    assert t4["N1"] == 110000
    assert Fraction(t4["spline_u_prod"]) < Fraction(1, 6)
    assert Fraction(t4["N0_margin_lo"]) >= Fraction(546092, 100)
    assert Fraction(t4["N1_margin_lo"]) >= Fraction(120640, 100)


def test_theorem4_red_control_ln_interval_rejects_nonpositive():
    with pytest.raises(AssertionError):
        vzf.ln_interval(Fraction(0))
    with pytest.raises(AssertionError):
        vzf.ln_interval(Fraction(-1, 2))


def test_analytic_gradient_matches_finite_difference():
    rng = np.random.default_rng(123)
    p = 5
    bases = [np.eye(p, dtype=complex)]
    for _ in range(p):
        Z = rng.normal(size=(p, p)) + 1j * rng.normal(size=(p, p))
        Q, R = np.linalg.qr(Z)
        d = np.diag(R)
        bases.append(Q * (d / np.abs(d)))
    x = rng.normal(size=2 * p)
    val, grad = hpc.avg_S_and_grad_np(x, bases)
    eps = 1e-7
    fd = np.zeros_like(x)
    for i in range(len(x)):
        xp = x.copy()
        xm = x.copy()
        xp[i] += eps
        xm[i] -= eps
        fp, _ = hpc.avg_S_and_grad_np(xp, bases)
        fm, _ = hpc.avg_S_and_grad_np(xm, bases)
        fd[i] = (fp - fm) / (2 * eps)
    assert np.linalg.norm(grad - fd) / max(1.0, np.linalg.norm(fd)) < 1e-7


def test_hp_and_zero_float_exact_containment():
    zf_path = os.path.join(REPO, "verify", "zero_float_summary.json")
    hp_path = os.path.join(REPO, "verify", "hp_summary.json")
    if os.path.exists(zf_path) and os.path.exists(hp_path):
        with open(zf_path, "r", encoding="utf-8") as fp:
            zf = json.load(fp)
        with open(hp_path, "r", encoding="utf-8") as fp:
            hp = json.load(fp)
        # Strict outward interval containment for K3, gamma, 1 - gamma
        k_lo = Fraction(zf["theorem2"]["K3_interval"][0])
        k_hi = Fraction(zf["theorem2"]["K3_interval"][1])
        k_hp = Fraction(hp["theorem2"]["K3"])
        assert k_lo <= k_hp <= k_hi, f"K3 not contained: {k_lo} <= {k_hp} <= {k_hi}"

        g_lo = Fraction(zf["theorem4"]["gamma_interval"][0])
        g_hi = Fraction(zf["theorem4"]["gamma_interval"][1])
        g_hp = Fraction(hp["theorem4"]["gamma"])
        assert g_lo <= g_hp <= g_hi

        omg_lo = Fraction(zf["theorem4"]["one_minus_gamma_interval"][0])
        omg_hi = Fraction(zf["theorem4"]["one_minus_gamma_interval"][1])
        omg_hp = Fraction(hp["theorem4"]["one_minus_gamma"])
        assert omg_lo <= omg_hp <= omg_hi

        # Strict lower bound containment for N0 and N1 margins
        assert Fraction(zf["theorem4"]["N0_margin_lo"]) <= Fraction(hp["theorem4"]["N0_margin"])
        assert Fraction(zf["theorem4"]["N1_margin_lo"]) <= Fraction(hp["theorem4"]["N1_margin"])
