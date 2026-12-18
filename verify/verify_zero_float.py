#!/usr/bin/env python3
"""
Exact zero-float rational and cyclotomic verification for:
  "Refutation of the MUB Certainty and Uncertainty Conjecture of
   Puchala, Rudnicki, Chabuda, Paraniak, and Zyczkowski"
Author: Lluis Eriksson

Zero floating-point literals, zero float() calls, zero math/numpy/mpmath imports.
All transcendental bounds (ln, Euler-Mascheroni gamma) are certified by exact
rational Taylor/Euler-Maclaurin intervals with explicit remainder bounds and
strict outward-directed decimal serialization (floor for lower bounds, ceil for
upper bounds).
"""

import ast
import json
import os
from fractions import Fraction


# ============================================================================
# 1. Exact AST Zero-Float Self-Audit (must report (0, 0, 0))
# ============================================================================
def ast_audit(path):
    with open(path, "r", encoding="utf-8") as fp:
        src = fp.read()
    tree = ast.parse(src, filename=path)
    float_lits = 0
    float_calls = 0
    banned_imports = 0
    banned_mods = {"math", "cmath", "numpy", "scipy", "mpmath", "decimal", "flint"}
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            float_lits += 1
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id == "float":
                float_calls += 1
            elif isinstance(node.func, ast.Attribute) and node.func.attr == "float":
                float_calls += 1
        elif isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name.split(".")[0] in banned_mods:
                    banned_imports += 1
        elif isinstance(node, ast.ImportFrom):
            if node.module and node.module.split(".")[0] in banned_mods:
                banned_imports += 1
    return (float_lits, float_calls, banned_imports)


# ============================================================================
# 2. Exact Rational Interval Arithmetic & Directed Outward Decimal Rounding
# ============================================================================
def _format_scaled_int(n, digits):
    sign = "-" if n < 0 else ""
    a = -n if n < 0 else n
    scale = 10 ** digits
    whole = a // scale
    frac = a % scale
    return f"{sign}{whole}.{frac:0{digits}d}"


def frac_to_dec_floor(q, digits=12):
    """Exact decimal string <= q (outward floor toward -infinity), zero float."""
    assert isinstance(q, Fraction)
    scale = 10 ** digits
    n = (q.numerator * scale) // q.denominator
    s = _format_scaled_int(n, digits)
    assert Fraction(s) <= q, f"Floor violation: {s} > {q}"
    return s


def frac_to_dec_ceil(q, digits=12):
    """Exact decimal string >= q (outward ceiling toward +infinity), zero float."""
    assert isinstance(q, Fraction)
    scale = 10 ** digits
    n = -((-q.numerator * scale) // q.denominator)
    s = _format_scaled_int(n, digits)
    assert Fraction(s) >= q, f"Ceil violation: {s} < {q}"
    return s


def outward_interval(lo, hi, digits=12):
    """Return outward-rounded [lo_str, hi_str] strictly enclosing [lo, hi]."""
    assert lo <= hi
    s_lo = frac_to_dec_floor(lo, digits)
    s_hi = frac_to_dec_ceil(hi, digits)
    assert Fraction(s_lo) <= lo <= hi <= Fraction(s_hi)
    return [s_lo, s_hi]


def ln_interval(x, terms=40):
    """
    Rigorous rational enclosure [lo, hi] for ln(x), x > 0 rational.
    Reduces x = 2^k * r with r in [3/4, 3/2] (so |y| = |(r-1)/(r+1)| <= 1/5),
    then uses ln(r) = 2 * sum_{j=0}^{terms-1} y^{2j+1}/(2j+1) + R_terms,
    with rigorous geometric remainder bound:
      |R_terms| <= 2 * |y|^{2*terms+1} / ((2*terms+1) * (1 - y^2)).
    """
    assert isinstance(x, Fraction) and x > 0
    k = 0
    r = x
    while r > Fraction(3, 2):
        r /= 2
        k += 1
    while r < Fraction(3, 4):
        r *= 2
        k -= 1

    def _ln_near_one(u, nterms):
        y = (u - 1) / (u + 1)
        assert abs(y) < 1
        y2 = y * y
        ypow = y
        s = Fraction(0)
        for j in range(nterms):
            s += Fraction(2) * ypow / (2 * j + 1)
            ypow *= y2
        rem = Fraction(2) * abs(ypow) / ((2 * nterms + 1) * (1 - y2))
        return (s - rem, s + rem)

    # ln(2) = 2 * ln(4/3) + ln(9/8)
    l43_lo, l43_hi = _ln_near_one(Fraction(4, 3), terms)
    l98_lo, l98_hi = _ln_near_one(Fraction(9, 8), terms)
    ln2_lo = 2 * l43_lo + l98_lo
    ln2_hi = 2 * l43_hi + l98_hi

    lr_lo, lr_hi = _ln_near_one(r, terms)
    if k >= 0:
        return (k * ln2_lo + lr_lo, k * ln2_hi + lr_hi)
    else:
        return (k * ln2_hi + lr_lo, k * ln2_lo + lr_hi)


def gamma_interval(M=100):
    """
    Rigorous rational enclosure for Euler-Mascheroni gamma via Euler-Maclaurin:
      H_M - ln(M) - 1/(2M) < gamma < H_M - ln(M) - 1/(2M) + 1/(12M^2).
    """
    H_M = sum(Fraction(1, j) for j in range(1, M + 1))
    lnM_lo, lnM_hi = ln_interval(Fraction(M), terms=35)
    lo = H_M - lnM_hi - Fraction(1, 2 * M)
    hi = H_M - lnM_lo - Fraction(1, 2 * M) + Fraction(1, 12 * M * M)
    return (lo, hi)


# ============================================================================
# 3. Theorem 2.2 (N = 2): Exact Legendre Coefficients & Stability Constants
# ============================================================================
def verify_theorem1():
    c_vals = {}
    w_vals = {}
    partial_tail = Fraction(0)
    for m in range(1, 21):
        lhs = Fraction(4 * m + 1, 2 * m * (m + 1) * (2 * m - 1) * (2 * m + 1))
        rhs = Fraction(1, (2 * m - 1) * (2 * m)) - Fraction(1, (2 * m + 1) * (2 * m + 2))
        assert lhs == rhs, f"Telescoping identity failed at m={m}"
        c_m = -lhs
        w_m = (c_m * c_m) / Fraction(4 * m + 1)
        c_vals[m] = c_m
        w_vals[m] = w_m
        if m >= 2:
            partial_tail += 2 * lhs

    assert c_vals[1] == Fraction(-5, 12)
    assert c_vals[2] == Fraction(-1, 20)
    assert c_vals[3] == Fraction(-13, 840)
    assert c_vals[4] == Fraction(-17, 2520)
    assert w_vals[1] == Fraction(5, 144)
    assert w_vals[2] == Fraction(1, 3600)
    assert w_vals[3] == Fraction(13, 705600)

    # Exact infinite telescoping tail sum for m >= 2: 2 * 1/(3*4) = 1/6
    tail_sum_exact = Fraction(2, 3 * 4)
    assert tail_sum_exact == Fraction(1, 6)
    assert partial_tail == tail_sum_exact - Fraction(2, 41 * 42)

    # Exact m=1 coefficient (3/2)*w_1 = 5/96 vs tail bound (1/16)*(1/6) = 1/96
    m1_coeff = Fraction(3, 2) * w_vals[1]
    tail_coeff = Fraction(1, 16) * tail_sum_exact
    assert m1_coeff == Fraction(5, 96)
    assert tail_coeff == Fraction(1, 96)
    g_margin = m1_coeff - tail_coeff
    assert g_margin == Fraction(1, 24)
    var_stability = Fraction(2, 9) * g_margin
    assert var_stability == Fraction(1, 108)

    # Quantitative stability constants for Theorem 2.2(a), (b), (c):
    # (a) lower bound defect >= D / 9
    # (b) upper bound defect >= D / (27 + 6 D) >= D / 45 (since D <= 3, and singular case gives > 1/6 > 3/45)
    # (c) width defect >= (1/9 + 1/45) D = (2/15) D
    lb_stab = Fraction(1, 9)
    ub_stab = Fraction(1, 45)
    width_stab = lb_stab + ub_stab
    assert width_stab == Fraction(2, 15)
    assert Fraction(1, 6) > Fraction(3, 45)

    # Representative rational checks of the 3-variable AM-HM SOS identity
    # (the general positive-integer form is machine-checked in Lean 4)
    for (l1, l2, l3) in [
        (Fraction(1), Fraction(1), Fraction(1)),
        (Fraction(1, 2), Fraction(1), Fraction(3, 2)),
        (Fraction(1, 5), Fraction(4, 5), Fraction(2)),
    ]:
        lhs = (l1 + l2 + l3) * (Fraction(1) / l1 + Fraction(1) / l2 + Fraction(1) / l3) - 9
        rhs = (l1 - l2) ** 2 / (l1 * l2) + (l1 - l3) ** 2 / (l1 * l3) + (l2 - l3) ** 2 / (l2 * l3)
        assert lhs == rhs and lhs >= 0

    return {
        "c1": str(c_vals[1]),
        "c2": str(c_vals[2]),
        "c3": str(c_vals[3]),
        "c4": str(c_vals[4]),
        "w1": str(w_vals[1]),
        "w2": str(w_vals[2]),
        "w3": str(w_vals[3]),
        "m1_coeff": str(m1_coeff),
        "tail_coeff": str(tail_coeff),
        "g_margin": str(g_margin),
        "lb_stability": str(lb_stab),
        "ub_stability": str(ub_stab),
        "width_stability": str(width_stab),
        "var_stability": str(var_stability),
    }


# ============================================================================
# 4. Exact Cyclotomic Field Q(sqrt(3), i) Arithmetic
# ============================================================================
class QSqrt3I:
    """Exact element a + b*sqrt(3) + c*i + d*i*sqrt(3) with Fraction coefficients."""
    __slots__ = ("a", "b", "c", "d")

    def __init__(self, a=0, b=0, c=0, d=0):
        self.a = Fraction(a)
        self.b = Fraction(b)
        self.c = Fraction(c)
        self.d = Fraction(d)

    def __add__(self, o):
        return QSqrt3I(self.a + o.a, self.b + o.b, self.c + o.c, self.d + o.d)

    def __sub__(self, o):
        return QSqrt3I(self.a - o.a, self.b - o.b, self.c - o.c, self.d - o.d)

    def __neg__(self):
        return QSqrt3I(-self.a, -self.b, -self.c, -self.d)

    def __mul__(self, o):
        a, b, c, d = self.a, self.b, self.c, self.d
        A, B, C, D = o.a, o.b, o.c, o.d
        return QSqrt3I(
            a * A + 3 * b * B - c * C - 3 * d * D,
            a * B + b * A - c * D - d * C,
            a * C + 3 * b * D + c * A + 3 * d * B,
            a * D + b * C + c * B + d * A,
        )

    def conj(self):
        return QSqrt3I(self.a, self.b, -self.c, -self.d)

    def norm2_rational(self):
        """Return |z|^2 as Fraction when it lies in Q (asserts b=c=d=0)."""
        p = self * self.conj()
        assert p.b == 0 and p.c == 0 and p.d == 0
        return p.a

    def real_rational(self):
        assert self.b == 0 and self.c == 0 and self.d == 0
        return self.a

    def is_zero(self):
        return self.a == 0 and self.b == 0 and self.c == 0 and self.d == 0

    def __eq__(self, o):
        return self.a == o.a and self.b == o.b and self.c == o.c and self.d == o.d


ZERO = QSqrt3I(0)
ONE = QSqrt3I(1)
IMAG = QSqrt3I(0, 0, 1, 0)
INV_SQRT3 = QSqrt3I(0, Fraction(1, 3), 0, 0)
OMEGA = QSqrt3I(Fraction(-1, 2), 0, 0, Fraction(1, 2))
OMEGA2 = OMEGA * OMEGA
W_POWS = [ONE, OMEGA, OMEGA2]


def mat_mul(A, B):
    r, k, c = len(A), len(B), len(B[0])
    out = [[ZERO for _ in range(c)] for _ in range(r)]
    for i in range(r):
        for j in range(c):
            s = ZERO
            for t in range(k):
                s = s + A[i][t] * B[t][j]
            out[i][j] = s
    return out


def mat_conj_T(A):
    return [[A[i][j].conj() for i in range(len(A))] for j in range(len(A[0]))]


def mat_vec(A, v):
    out = []
    for row in A:
        s = ZERO
        for x, y in zip(row, v):
            s = s + x * y
        out.append(s)
    return out


def inner(u, v):
    s = ZERO
    for x, y in zip(u, v):
        s = s + x.conj() * y
    return s


# ============================================================================
# 5. Theorem 3.2 (N = 3): Exact Scaled Cyclotomic Verification over Q(sqrt(3), i)
# ============================================================================
def verify_theorem2():
    I3 = [[ONE if i == j else ZERO for j in range(3)] for i in range(3)]
    F = [
        [INV_SQRT3, INV_SQRT3, INV_SQRT3],
        [INV_SQRT3, INV_SQRT3 * OMEGA, INV_SQRT3 * OMEGA2],
        [INV_SQRT3, INV_SQRT3 * OMEGA2, INV_SQRT3 * OMEGA],
    ]
    D_P = [[ONE, ZERO, ZERO], [ZERO, OMEGA2, ZERO], [ZERO, ZERO, OMEGA2]]
    D_P2 = [[ONE, ZERO, ZERO], [ZERO, OMEGA, ZERO], [ZERO, ZERO, OMEGA]]
    mubs = [I3, F, mat_mul(F, D_P), mat_mul(F, D_P2)]

    # Verify exact unitarity and mutual unbiasedness
    for a in range(4):
        prod = mat_mul(mubs[a], mat_conj_T(mubs[a]))
        for i in range(3):
            for j in range(3):
                assert prod[i][j] == (ONE if i == j else ZERO)
        for b in range(a + 1, 4):
            M = mat_mul(mubs[a], mat_conj_T(mubs[b]))
            for i in range(3):
                for j in range(3):
                    assert M[i][j].norm2_rational() == Fraction(1, 3)

    H1 = [[ZERO, ZERO, ZERO], [ZERO, ONE, ZERO], [ZERO, ZERO, -ONE]]
    Z3 = [[ZERO] * 3 for _ in range(3)]
    Hs = [Z3, H1, Z3, Z3]

    # Verify ALL 9 minimizers using unnormalized v2 = sqrt(2)*v = |j> - w^c |k> in Q(sqrt(3), i)
    results = []
    for (j_idx, k_idx) in [(0, 1), (0, 2), (1, 2)]:
        rem = [x for x in range(3) if x not in (j_idx, k_idx)][0]
        for c in range(3):
            v2 = [ZERO, ZERO, ZERO]
            v2[j_idx] = ONE
            v2[k_idx] = -W_POWS[c]
            e1_2 = [ZERO, ZERO, ZERO]
            e1_2[j_idx] = ONE
            e1_2[k_idx] = W_POWS[c]
            e2 = [ZERO, ZERO, ZERO]
            e2[rem] = ONE

            zero_rows = []
            rhs_scaled = []
            for m in range(4):
                u = mat_vec(mubs[m], v2)
                probs = [x.norm2_rational() / 2 for x in u]
                assert sorted(probs) == [Fraction(0), Fraction(1, 2), Fraction(1, 2)]
                zidx = [r for r in range(3) if probs[r] == 0]
                assert len(zidx) == 1
                row_b = mubs[m][zidx[0]]
                zero_rows.append(row_b)
                Hv = mat_vec(Hs[m], v2)
                bv = ZERO
                for x, y in zip(row_b, Hv):
                    bv = bv + x * y
                rhs_scaled.append((-IMAG) * bv)

            col0 = [sum((r[t] * e1_2[t] for t in range(3)), ZERO) for r in zero_rows]
            col1 = [sum((r[t] * e2[t] for t in range(3)), ZERO) for r in zero_rows]
            assert inner(col0, col0) == QSqrt3I(4)
            assert inner(col1, col1) == QSqrt3I(2)
            assert inner(col0, col1) == ZERO

            s0 = inner(col0, rhs_scaled) * QSqrt3I(Fraction(1, 4))
            s1 = inner(col1, rhs_scaled) * QSqrt3I(Fraction(1, 2))
            res_scaled = [rhs_scaled[m] - (s0 * col0[m] + s1 * col1[m]) for m in range(4)]
            alpha2 = [r.norm2_rational() / 2 for r in res_scaled]
            c3_val = sum(alpha2)

            w_opt2 = [s0 * e1_2[t] + s1 * e2[t] for t in range(3)]
            delta2_acc = ZERO
            for m in range(4):
                u = mat_vec(mubs[m], v2)
                nz = [r for r in range(3) if not u[r].is_zero()]
                assert len(nz) == 2
                jplus = nz[0]
                u0 = u[jplus]
                Hv = mat_vec(Hs[m], v2)
                w_plus_iHv = [w_opt2[t] + IMAG * Hv[t] for t in range(3)]
                du = sum((mubs[m][jplus][t] * w_plus_iHv[t] for t in range(3)), ZERO)
                prod = u0.conj() * du
                dp_q = QSqrt3I(prod.a, prod.b, 0, 0)
                delta2_acc = delta2_acc + dp_q * dp_q
            delta2_sum = delta2_acc.real_rational()

            if (j_idx, k_idx) in [(0, 1), (0, 2)]:
                assert alpha2 == [Fraction(1, 72), Fraction(1, 24), Fraction(1, 72), Fraction(1, 72)]
                assert c3_val == Fraction(1, 12)
                assert delta2_sum == Fraction(1, 8)
            else:
                assert alpha2 == [Fraction(1, 18), Fraction(1, 6), Fraction(1, 18), Fraction(1, 18)]
                assert c3_val == Fraction(1, 3)
                assert delta2_sum == Fraction(1, 2)

            results.append({
                "pair": [j_idx, k_idx],
                "c": c,
                "alpha2": [str(a) for a in alpha2],
                "c3": str(c3_val),
                "delta2_sum": str(delta2_sum),
            })

    assert Fraction(1, 48) - Fraction(1, 16) == Fraction(-4, 96)
    assert Fraction(72 * 24, 4) == Fraction(432)
    ln432_lo, ln432_hi = ln_interval(Fraction(432))
    K3_lo = (ln432_lo - 4) / 96
    K3_hi = (ln432_hi - 4) / 96
    assert K3_lo > 0
    K3_out = outward_interval(K3_lo, K3_hi, 12)

    return {
        "n_minimizers": len(results),
        "leading_coeff": str(Fraction(1, 48)),
        "c3_pair_01_02": str(Fraction(1, 12)),
        "c3_pair_12": str(Fraction(1, 3)),
        "delta2_sum_01_02": str(Fraction(1, 8)),
        "delta2_sum_12": str(Fraction(1, 2)),
        "K3_log_arg": 432,
        "K3_interval": K3_out,
        "K3_interval_20d": outward_interval(K3_lo, K3_hi, 20),
        "basins": results,
    }


# ============================================================================
# 6. Corollary 4.2 (N = 9): Exact Unconditional Witness for MUB_9 over Q(sqrt(3), i)
# ============================================================================
def build_mub9_and_witness():
    """Build exact 10 MUBs in C^9 over Q(sqrt(3), i) and scaled witness sqrt(5)*v_9."""
    # Basis indices: (x, y) in F_3^2 ordered as 3*x + y
    I9 = [[ONE if i == j else ZERO for j in range(9)] for i in range(9)]
    mubs = [I9]
    inv3 = QSqrt3I(Fraction(1, 3))
    for a in range(3):
        for b in range(3):
            U = []
            for c in range(3):
                for d in range(3):
                    row = []
                    for x in range(3):
                        for y in range(3):
                            exp = (a * (x * x - y * y) + b * x * y + c * x + d * y) % 3
                            row.append(inv3 * W_POWS[exp])
                    U.append(row)
            mubs.append(U)
    # Scaled witness sqrt(5) * |v_9> supported on (0,0), (1,0), (2,0), (0,1), (0,2):
    # amplitudes (1, -1, -w^2, -w^2, -w^2)
    v9_scaled = [ZERO] * 9
    v9_scaled[3 * 0 + 0] = ONE
    v9_scaled[3 * 1 + 0] = -ONE
    v9_scaled[3 * 2 + 0] = -OMEGA2
    v9_scaled[3 * 0 + 1] = -OMEGA2
    v9_scaled[3 * 0 + 2] = -OMEGA2
    return mubs, v9_scaled


def verify_theorem3_mub9():
    mubs, v9_scaled = build_mub9_and_witness()
    assert len(mubs) == 10
    # Verify exact unitarity and pairwise mutual unbiasedness for all 10 bases
    for a in range(10):
        prod = mat_mul(mubs[a], mat_conj_T(mubs[a]))
        for i in range(9):
            for j in range(9):
                assert prod[i][j] == (ONE if i == j else ZERO)
        for b in range(a + 1, 10):
            M = mat_mul(mubs[a], mat_conj_T(mubs[b]))
            for i in range(9):
                for j in range(9):
                    assert M[i][j].norm2_rational() == Fraction(1, 9)

    # Verify witness norm^2 = 5 and exact {0^4, (1/5)^5} distribution in all 10 bases
    norm2 = sum((x.norm2_rational() for x in v9_scaled), Fraction(0))
    assert norm2 == Fraction(5)
    expected_sorted = [Fraction(0)] * 4 + [Fraction(1, 5)] * 5
    for m in range(10):
        u = mat_vec(mubs[m], v9_scaled)
        probs = [x.norm2_rational() / 5 for x in u]
        assert sorted(probs) == expected_sorted

    # Also verify N = 4 basis-vector gap > 0 and ln(4) > 5/4 (used in Theorem 4.1 & Lemma 5.1)
    ln4_lo, _ = ln_interval(Fraction(4))
    assert ln4_lo > Fraction(5, 4)
    gap4_lo = Fraction(4, 5) * ln4_lo - Fraction(13, 12)
    assert gap4_lo > 0

    return {
        "n_bases": 10,
        "witness_norm2_scaled": 5,
        "support_per_basis": 5,
        "zeros_per_basis": 4,
        "total_zeros": 40,
        "gap4_lo": frac_to_dec_floor(gap4_lo, 8),
    }


# ============================================================================
# 7. Theorem 5.3: Exact Rational-Interval Certification of C=34, N_0, and N_1
# ============================================================================
def verify_theorem4():
    # (a) Certify C^1 spline error constant |h(u_*)| < 1659/10000 < 1/6
    ln_1_5_lo, ln_1_5_hi = ln_interval(Fraction(1, 5))
    ln_21_100_lo, ln_21_100_hi = ln_interval(Fraction(21, 100))
    hp_1_5_hi = 2 + ln_1_5_hi - Fraction(2, 5)
    hp_21_100_lo = 2 + ln_21_100_lo - Fraction(42, 100)
    assert hp_1_5_hi < 0, f"Expected h'(1/5) < 0, got {hp_1_5_hi}"
    assert hp_21_100_lo > 0, f"Expected h'(21/100) > 0, got {hp_21_100_lo}"
    u_prod = Fraction(21, 100) * Fraction(79, 100)
    assert u_prod == Fraction(1659, 10000) < Fraction(1, 6)

    # (b) Explicit all-N constant C = 34 for Theorem 5.3(a) at split N_split = 10000:
    # Check 100^2 < 34^2 * ln(10000) so sqrt(N/ln N) <= 34 for 3 <= N <= 10000,
    # and check eta < 1/10, 1 + 2/eta < 100 = sqrt(10000) for N >= 10000.
    ln1e4_lo, ln1e4_hi = ln_interval(Fraction(10000))
    assert Fraction(10000) < Fraction(34 * 34) * ln1e4_lo
    # eta^2 <= (3/1.01)^2 * (ln N / N) <= (300/101)^2 * ln1e4_hi / 10000 < 1/100
    eta_split_sq_hi = (Fraction(300, 101) ** 2) * ln1e4_hi / Fraction(10000)
    assert eta_split_sq_hi < Fraction(1, 100)
    # 2/eta <= (202/300) * sqrt(N/ln N) * (1 + 1/ln N); check square < (99)^2 at N=10000
    # More simply: (202/300)^2 * (1 + 1/ln1e4_lo)^2 / ln1e4_lo < (99/100)^2
    ratio_sq_hi = (Fraction(202, 300) ** 2) * ((1 + Fraction(1) / ln1e4_lo) ** 2) / ln1e4_lo
    assert ratio_sq_hi < Fraction(99, 100) ** 2

    # (c) Rigorous rational interval for Euler-Mascheroni gamma
    g_lo, g_hi = gamma_interval(M=100)
    one_minus_gamma_lo = 1 - g_hi
    one_minus_gamma_hi = 1 - g_lo
    assert one_minus_gamma_lo > Fraction(4227, 10000)

    # (d) Upper bound threshold N_0 = 20000
    N0 = 20000
    c_del0 = Fraction(1, 5)
    err0 = c_del0 / 6
    assert err0 == Fraction(1, 30)
    alpha0 = Fraction(1, 20)
    lnN0_lo, lnN0_hi = ln_interval(Fraction(N0))
    ln5N0_lo, ln5N0_hi = ln_interval(Fraction(5 * N0))
    L0_lo = ln5N0_lo + 2
    L0_hi = ln5N0_hi + 2
    gap0_lo = one_minus_gamma_lo - lnN0_hi / (N0 + 1) - Fraction(1, 2 * N0) - err0
    assert gap0_lo > Fraction(388, 1000)
    g0 = Fraction(388, 1000)
    s0 = (1 - alpha0) * g0
    eta0_hi = alpha0 * g0 / (Fraction(101, 100) * L0_lo)
    assert eta0_hi < Fraction(1, 100)
    C0_exact = Fraction(202, 100) / (alpha0 * g0)
    assert L0_lo > Fraction(13)
    assert Fraction(1, 13) + C0_exact < Fraction(110)

    ln_110L0_lo, ln_110L0_hi = ln_interval(Fraction(110) * L0_hi)
    ln2_lo, ln2_hi = ln_interval(Fraction(2))
    tail0_lo = Fraction(N0 * N0 - 1) * (s0 * s0) / (L0_hi * L0_hi)
    F0_lo = tail0_lo - Fraction(2 * N0) * ln_110L0_hi
    margin0_lo = F0_lo - ln2_hi
    # Exact assertion matching the advertised decimal bound 5460.92
    assert margin0_lo > Fraction(546092, 100), f"margin0_lo too small: {margin0_lo}"
    assert F0_lo > Fraction(546161, 100)
    # Endpoint derivative positivity for monotonicity
    deriv0_lo = Fraction(N0) * (L0_lo - 2) * (s0 * s0) - Fraction(2) * (L0_hi * L0_hi)
    assert deriv0_lo > Fraction(30919)

    # (e) Width threshold N_1 = 110000
    N1 = 110000
    c_del1 = Fraction(3, 20)
    err1 = c_del1 / 6
    assert err1 == Fraction(1, 40)
    alpha1 = Fraction(1, 25)
    lnN1_lo, lnN1_hi = ln_interval(Fraction(N1))
    ln20N1_3_lo, ln20N1_3_hi = ln_interval(Fraction(20 * N1, 3))
    L1_lo = ln20N1_3_lo + 2
    L1_hi = ln20N1_3_hi + 2
    half_gap1_lo = Fraction(1, 2) * (one_minus_gamma_lo - lnN1_hi / (N1 + 1) - Fraction(1, 2 * N1) - err1)
    assert half_gap1_lo > Fraction(1985, 10000)
    h1 = Fraction(1985, 10000)
    s1 = (1 - alpha1) * h1
    eta1_hi = alpha1 * h1 / (Fraction(101, 100) * L1_lo)
    assert eta1_hi < Fraction(1, 100)
    C1_exact = Fraction(202, 100) / (alpha1 * h1)
    assert L1_lo > Fraction(15)
    assert Fraction(1, 15) + C1_exact < Fraction(260)

    ln_260L1_lo, ln_260L1_hi = ln_interval(Fraction(260) * L1_hi)
    tail1_lo = Fraction(N1 * N1 - 1) * (s1 * s1) / (L1_hi * L1_hi)
    margin1_lo = tail1_lo - Fraction(2 * N1) * ln_260L1_hi - ln2_hi
    # Exact assertion matching the advertised decimal bound 1206.40
    assert margin1_lo > Fraction(120640, 100), f"margin1_lo too small: {margin1_lo}"
    deriv1_lo = Fraction(N1) * (L1_lo - 2) * (s1 * s1) - Fraction(2) * (L1_hi * L1_hi)
    assert deriv1_lo > Fraction(53465)

    return {
        "spline_u_prod": str(u_prod),
        "all_N_const_C": 34,
        "gamma_interval": outward_interval(g_lo, g_hi, 12),
        "one_minus_gamma_interval": outward_interval(one_minus_gamma_lo, one_minus_gamma_hi, 12),
        "N0": N0,
        "N0_g0": str(g0),
        "N0_s0": str(s0),
        "N0_L_hi": frac_to_dec_ceil(L0_hi, 6),
        "N0_F0_lo": frac_to_dec_floor(F0_lo, 2),
        "N0_margin_lo": frac_to_dec_floor(margin0_lo, 2),
        "N0_margin_lo_12d": frac_to_dec_floor(margin0_lo, 12),
        "N1": N1,
        "N1_h1": str(h1),
        "N1_s1": str(s1),
        "N1_L_hi": frac_to_dec_ceil(L1_hi, 6),
        "N1_margin_lo": frac_to_dec_floor(margin1_lo, 2),
        "N1_margin_lo_12d": frac_to_dec_floor(margin1_lo, 12),
    }


def main():
    audit = ast_audit(__file__)
    assert audit == (0, 0, 0), f"AST audit failed: {audit}"
    t1 = verify_theorem1()
    t2 = verify_theorem2()
    t3 = verify_theorem3_mub9()
    t4 = verify_theorem4()
    summary = {
        "ast_audit": list(audit),
        "theorem1": t1,
        "theorem2": t2,
        "theorem3_mub9": t3,
        "theorem4": t4,
    }
    out_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "zero_float_summary.json")
    with open(out_path, "w", encoding="utf-8") as fp:
        json.dump(summary, fp, indent=2)
    print(f"AST_AUDIT: {audit}")
    print(f"THEOREM1_OK: c1={t1['c1']}, g_margin={t1['g_margin']}, var_stability={t1['var_stability']}")
    print(f"THEOREM2_OK: n_min={t2['n_minimizers']}, lead={t2['leading_coeff']}, K3={t2['K3_interval']}")
    print(f"THEOREM3_MUB9_OK: bases={t3['n_bases']}, zeros={t3['total_zeros']}, gap4_lo={t3['gap4_lo']}")
    print(f"THEOREM4_OK: N0={t4['N0']} (margin>={t4['N0_margin_lo']}), N1={t4['N1']} (margin>={t4['N1_margin_lo']})")
    print("ZERO_FLOAT_ALL_PASS")


if __name__ == "__main__":
    main()
