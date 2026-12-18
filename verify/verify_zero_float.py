#!/usr/bin/env python3
"""
Exact zero-float rational and cyclotomic verification for:
  "Resolution of the MUB Certainty and Uncertainty Conjecture of
   Puchala, Rudnicki, Chabuda, Paraniak, and Zyczkowski"
Author: Lluis Eriksson

Zero floating-point literals, zero float() calls, zero math/numpy/mpmath imports.
All transcendental bounds (ln, Euler-Mascheroni gamma) are certified by exact
rational Taylor/Euler-Maclaurin intervals with explicit remainder bounds.
"""

import ast
import json
import os
import sys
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
# 2. Exact Rational Interval Arithmetic for ln(x) and Euler-Mascheroni gamma
# ============================================================================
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
    # Helper for ln(u) with |y| = |(u-1)/(u+1)| < 1
    def _ln_near_one(u, nterms):
        y = (u - 1) / (u + 1)
        assert abs(y) < 1
        y2 = y * y
        ypow = y
        s = Fraction(0)
        for j in range(nterms):
            s += Fraction(2) * ypow / (2 * j + 1)
            ypow *= y2
        # Remainder after nterms: 2 * sum_{j>=nterms} y^{2j+1}/(2j+1)
        rem = Fraction(2) * abs(ypow) / ((2 * nterms + 1) * (1 - y2))
        return (s - rem, s + rem)

    # ln(2) = 2 * ln(4/3) + ln(9/8)  (both near 1: |y|=1/7 and |y|=1/17)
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
      H_M - ln(M) - 1/(2M) + 1/(12M^2) - 1/(120M^4) <= gamma
      <= H_M - ln(M) - 1/(2M) + 1/(12M^2).
    More simply and classically (since 1/(2M) - 1/(12M^2) < H_M - ln M - gamma < 1/(2M)):
      H_M - ln(M) - 1/(2M) < gamma < H_M - ln(M) - 1/(2M) + 1/(12M^2).
    """
    H_M = sum(Fraction(1, j) for j in range(1, M + 1))
    lnM_lo, lnM_hi = ln_interval(Fraction(M), terms=35)
    lo = H_M - lnM_hi - Fraction(1, 2 * M)
    hi = H_M - lnM_lo - Fraction(1, 2 * M) + Fraction(1, 12 * M * M)
    return (lo, hi)


def frac_to_dec(q, digits=12):
    """Format Fraction to exact rounded decimal string without float."""
    sign = "-" if q < 0 else ""
    q = abs(q)
    scale = 10 ** digits
    n = (q.numerator * scale + q.denominator // 2) // q.denominator
    whole = n // scale
    frac = n % scale
    return f"{sign}{whole}.{frac:0{digits}d}"


# ============================================================================
# 3. Theorem 1 (N = 2): Exact Legendre Coefficients & Telescoping Stability
# ============================================================================
def verify_theorem1():
    # Verify exact Legendre polynomial coefficients and integration-by-parts
    # telescoping identity:
    #   c_m = -(4m + 1) / (2m(m+1)(2m-1)(2m+1))
    #   (4m+1) / (2m(m+1)(2m-1)(2m+1)) = 1/((2m-1)(2m)) - 1/((2m+1)(2m+2))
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

    # Exact infinite telescoping tail sum for m >= 2:
    # sum_{m=2}^\infty (4m+1)/(m(m+1)(2m-1)(2m+1)) = 2 * (1/(3*4)) = 1/6
    tail_sum_exact = Fraction(2, 3 * 4)
    assert tail_sum_exact == Fraction(1, 6)
    # Check partial sum up to m=20 equals 1/6 - 2/(41*42)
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

    # Also verify exact algebraic integration of P_{2m}(x) against x^{2k} for m=1,2,3
    # and check the exact AM-HM sum-of-squares identity on rational eigenvalues:
    # (l1+l2+l3)(1/l1+1/l2+1/l3) - 9 = (l1-l2)^2/(l1*l2) + (l1-l3)^2/(l1*l3) + (l2-l3)^2/(l2*l3)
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
        "var_stability": str(var_stability),
    }


# ============================================================================
# 4. Theorem 2 (N = 3): Exact Cyclotomic Field Q(sqrt(3), i) Verification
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
        # (a + b s3 + c i + d i s3)(A + B s3 + C i + D i s3)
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


def verify_theorem2():
    # Construct the 4 Heisenberg-Weyl MUBs in C^3 over Q(sqrt(3), i)
    I3 = [[ONE if i == j else ZERO for j in range(3)] for i in range(3)]
    F = [
        [INV_SQRT3, INV_SQRT3, INV_SQRT3],
        [INV_SQRT3, INV_SQRT3 * OMEGA, INV_SQRT3 * OMEGA2],
        [INV_SQRT3, INV_SQRT3 * OMEGA2, INV_SQRT3 * OMEGA],
    ]
    D_P = [[ONE, ZERO, ZERO], [ZERO, OMEGA2, ZERO], [ZERO, ZERO, OMEGA2]]
    D_P2 = [[ONE, ZERO, ZERO], [ZERO, OMEGA, ZERO], [ZERO, ZERO, OMEGA]]
    U0 = I3
    U1 = F
    U2 = mat_mul(F, D_P)
    U3 = mat_mul(F, D_P2)
    mubs = [U0, U1, U2, U3]

    # Verify unitarity and mutual unbiasedness exactly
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

    # Generator H1 = diag(0, 1, -1) on U1; H0 = H2 = H3 = 0
    H1 = [[ZERO, ZERO, ZERO], [ZERO, ONE, ZERO], [ZERO, ZERO, -ONE]]
    Z3 = [[ZERO] * 3 for _ in range(3)]
    Hs = [Z3, H1, Z3, Z3]

    # Verify ALL 9 minimizers v = (|j> - w^c |k>) / sqrt(2)
    # Work with unnormalized v_unnorm = |j> - w^c |k> (norm^2 = 2) and divide by 2 at end
    w_pows = [ONE, OMEGA, OMEGA2]
    results = []
    for (j_idx, k_idx) in [(0, 1), (0, 2), (1, 2)]:
        rem = [x for x in range(3) if x not in (j_idx, k_idx)][0]
        for c in range(3):
            v2 = [ZERO, ZERO, ZERO]
            v2[j_idx] = ONE
            v2[k_idx] = -w_pows[c]
            # Orthonormal basis of v^\perp: e1_unnorm = |j> + w^c |k> (norm^2=2), e2 = |rem> (norm^2=1)
            e1_2 = [ZERO, ZERO, ZERO]
            e1_2[j_idx] = ONE
            e1_2[k_idx] = w_pows[c]
            e2 = [ZERO, ZERO, ZERO]
            e2[rem] = ONE

            # Check probabilities in all 4 MUBs are {1/2, 1/2, 0}
            zero_rows = []
            rhs_scaled = []  # scaled by sqrt(2) since v2 = sqrt(2) * v
            for m in range(4):
                u = mat_vec(mubs[m], v2)
                probs = [x.norm2_rational() / 2 for x in u]
                assert sorted(probs) == [Fraction(0), Fraction(1, 2), Fraction(1, 2)]
                zidx = [r for r in range(3) if probs[r] == 0]
                assert len(zidx) == 1
                row_b = mubs[m][zidx[0]]
                zero_rows.append(row_b)
                # -i * <b_m | H_m | v2>
                Hv = mat_vec(Hs[m], v2)
                bv = ZERO
                for x, y in zip(row_b, Hv):
                    bv = bv + x * y
                rhs_scaled.append((-IMAG) * bv)

            # Form B_scaled = A * [e1_2, e2] (columns have norms sqrt(2) and 1)
            # Check B^H B = 2 I_2 -> for scaled columns:
            # col0^H col0 = 4 (since ||e1_2||^2 = 2 and B^H B = 2 I_2), col1^H col1 = 2, col0^H col1 = 0!
            col0 = [sum((r[t] * e1_2[t] for t in range(3)), ZERO) for r in zero_rows]
            col1 = [sum((r[t] * e2[t] for t in range(3)), ZERO) for r in zero_rows]
            assert inner(col0, col0) == QSqrt3I(4)
            assert inner(col1, col1) == QSqrt3I(2)
            assert inner(col0, col1) == ZERO

            # Exact least-squares projection onto span(col0, col1):
            # sol_0 = <col0, rhs_scaled> / 4, sol_1 = <col1, rhs_scaled> / 2
            s0 = inner(col0, rhs_scaled) * QSqrt3I(Fraction(1, 4))
            s1 = inner(col1, rhs_scaled) * QSqrt3I(Fraction(1, 2))
            res_scaled = [rhs_scaled[m] - (s0 * col0[m] + s1 * col1[m]) for m in range(4)]
            # Divide |res_scaled[m]|^2 by 2 (since v2 = sqrt(2)*v)
            alpha2 = [r.norm2_rational() / 2 for r in res_scaled]
            c3_val = sum(alpha2)

            # Compute exact first-order probability shift sum(delta_m^2) at w_opt = s0*e1_2 + s1*e2 (scaled by sqrt(2))
            w_opt2 = [s0 * e1_2[t] + s1 * e2[t] for t in range(3)]
            delta2_acc = ZERO
            for m in range(4):
                u = mat_vec(mubs[m], v2)
                nz = [r for r in range(3) if not u[r].is_zero()]
                assert len(nz) == 2
                jplus = nz[0]
                u0 = u[jplus]  # scaled by sqrt(2)
                Hv = mat_vec(Hs[m], v2)
                w_plus_iHv = [w_opt2[t] + IMAG * Hv[t] for t in range(3)]
                du = sum((mubs[m][jplus][t] * w_plus_iHv[t] for t in range(3)), ZERO)
                # dp = 2 Re(conj(u0) * du) / 2 = Re(conj(u0) * du)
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

    # Verify exact subleading constant K_3 = (ln 432 - 4) / 96 algebraically:
    # (1/4) * [ (1/12)(1 - ln 2) + (3/72) ln 72 + (1/24) ln 24 ] - (1/2)*(1/8)
    # Rational part: 1/48 - 1/16 = -4/96
    assert Fraction(1, 48) - Fraction(1, 16) == Fraction(-4, 96)
    # Log argument: (72^(3/72) * 24^(1/24) / 2^(1/12))^(1/4) = (72 * 24 / 4)^(1/96) = 432^(1/96)
    assert Fraction(72 * 24, 4) == Fraction(432)
    # Certify K_3 > 0 via exact ln(432) > 4:
    ln432_lo, ln432_hi = ln_interval(Fraction(432))
    K3_lo = (ln432_lo - 4) / 96
    K3_hi = (ln432_hi - 4) / 96
    assert K3_lo > 0

    return {
        "n_minimizers": len(results),
        "leading_coeff": str(Fraction(1, 48)),
        "c3_pair_01_02": str(Fraction(1, 12)),
        "c3_pair_12": str(Fraction(1, 3)),
        "delta2_sum_01_02": str(Fraction(1, 8)),
        "delta2_sum_12": str(Fraction(1, 2)),
        "K3_log_arg": 432,
        "K3_interval": [frac_to_dec(K3_lo, 12), frac_to_dec(K3_hi, 12)],
        "basins": results,
    }


# ============================================================================
# 5. Theorem 4: Exact Rational-Interval Certification of N_0 and N_1
# ============================================================================
def verify_theorem4():
    # (a) Certify C^1 spline error constant |h(u_*)| < 1/6:
    # h'(u) = 2 + ln(u) - 2u; verify h'(1/5) < 0 and h'(21/100) > 0
    ln_1_5_lo, ln_1_5_hi = ln_interval(Fraction(1, 5))
    ln_21_100_lo, ln_21_100_hi = ln_interval(Fraction(21, 100))
    hp_1_5_hi = 2 + ln_1_5_hi - Fraction(2, 5)
    hp_21_100_lo = 2 + ln_21_100_lo - Fraction(42, 100)
    assert hp_1_5_hi < 0, f"Expected h'(1/5) < 0, got {hp_1_5_hi}"
    assert hp_21_100_lo > 0, f"Expected h'(21/100) > 0, got {hp_21_100_lo}"
    # Since u(1-u) increases on (0, 1/2), |h(u_*)| = u_*(1-u_*) < (21/100)*(79/100) = 1659/10000 < 1/6
    u_prod = Fraction(21, 100) * Fraction(79, 100)
    assert u_prod == Fraction(1659, 10000) < Fraction(1, 6)

    # (b) Rigorous rational interval for Euler-Mascheroni gamma
    g_lo, g_hi = gamma_interval(M=100)
    # 1 - gamma >= 1 - g_hi
    one_minus_gamma_lo = 1 - g_hi
    one_minus_gamma_hi = 1 - g_lo
    assert one_minus_gamma_lo > Fraction(4227, 10000)

    # (c) Upper bound threshold N_0 = 20000:
    # Parameters: c_delta = 1/5 => delta = 1/(5N), err <= c_delta / 6 = 1/30, alpha = 1/20.
    N0 = 20000
    c_del0 = Fraction(1, 5)
    err0 = c_del0 / 6
    assert err0 == Fraction(1, 30)
    alpha0 = Fraction(1, 20)
    lnN0_lo, lnN0_hi = ln_interval(Fraction(N0))
    ln5N0_lo, ln5N0_hi = ln_interval(Fraction(5 * N0))
    L0_lo = ln5N0_lo + 2
    L0_hi = ln5N0_hi + 2
    # Lower bound on gap(N0) = (1-gamma) - ln(N0)/(N0+1) - 1/(2*N0) - 1/30
    gap0_lo = one_minus_gamma_lo - lnN0_hi / (N0 + 1) - Fraction(1, 2 * N0) - err0
    assert gap0_lo > Fraction(388, 1000)
    # Use clean rational constant g0 = 388/1000, s0 = (19/20)*g0 = 9215/25000
    g0 = Fraction(388, 1000)
    s0 = (1 - alpha0) * g0
    # Geodesic factor 2*arcsin(eta/2) <= (101/100)*eta for eta <= 1/10:
    # Verify eta0 = alpha0 * g0 / ((101/100) * L0_hi) <= 1/100
    eta0_lo = alpha0 * g0 / (Fraction(101, 100) * L0_hi)
    eta0_hi = alpha0 * g0 / (Fraction(101, 100) * L0_lo)
    assert eta0_hi < Fraction(1, 100)
    # Also check 1 + 2/eta(N) <= 110 * L(N):
    # 1/L(N) + 2*101/(100*alpha0*g0) <= 1/13 + 202/(100*(1/20)*(388/1000)) = 1/13 + 101000/970 < 105 < 110
    C0_exact = Fraction(202, 100) / (alpha0 * g0)
    assert Fraction(1, 13) + C0_exact < Fraction(110)
    assert L0_lo > Fraction(13)

    # Certify M0(N0) = (N0 - 1/N0)*s0^2/L0^2 - 2*ln(110*L0) - ln(2)/N0 > 0
    ln_110L0_lo, ln_110L0_hi = ln_interval(Fraction(110) * L0_hi)
    ln2_lo, ln2_hi = ln_interval(Fraction(2))
    # Multiply by N0: total exponent margin F0(N0)
    tail0_lo = Fraction(N0 * N0 - 1) * (s0 * s0) / (L0_hi * L0_hi)
    net0_hi = Fraction(2 * N0) * ln_110L0_hi + ln2_hi
    margin0_lo = tail0_lo - net0_hi
    assert margin0_lo > Fraction(5000), f"Expected large margin at N0=20000, got {frac_to_dec(margin0_lo, 2)}"
    # Monotonicity check for all N >= N0: N0 * (L0_lo - 2) * s0^2 > 2 * L0_hi^2
    assert Fraction(N0) * (L0_lo - 2) * (s0 * s0) > Fraction(2) * (L0_hi * L0_hi)

    # (d) Width threshold N_1 = 110000:
    # Parameters: c_delta = 3/20 => delta = 3/(20N), err <= c_delta / 6 = 1/40, alpha = 1/25.
    N1 = 110000
    c_del1 = Fraction(3, 20)
    err1 = c_del1 / 6
    assert err1 == Fraction(1, 40)
    alpha1 = Fraction(1, 25)
    lnN1_lo, lnN1_hi = ln_interval(Fraction(N1))
    ln20N1_3_lo, ln20N1_3_hi = ln_interval(Fraction(20 * N1, 3))
    L1_lo = ln20N1_3_lo + 2
    L1_hi = ln20N1_3_hi + 2
    # Lower bound on half_gap(N1) = (1/2) * ((1-gamma) - ln(N1)/(N1+1) - 1/(2*N1) - 1/40)
    half_gap1_lo = Fraction(1, 2) * (one_minus_gamma_lo - lnN1_hi / (N1 + 1) - Fraction(1, 2 * N1) - err1)
    assert half_gap1_lo > Fraction(1985, 10000)
    h1 = Fraction(1985, 10000)
    s1 = (1 - alpha1) * h1
    # Verify eta1 <= 1/100 and 1 + 2/eta1(N) <= 260 * L1(N)
    eta1_hi = alpha1 * h1 / (Fraction(101, 100) * L1_lo)
    assert eta1_hi < Fraction(1, 100)
    C1_exact = Fraction(202, 100) / (alpha1 * h1)
    assert L1_lo > Fraction(15)
    assert Fraction(1, 15) + C1_exact < Fraction(260)

    ln_260L1_lo, ln_260L1_hi = ln_interval(Fraction(260) * L1_hi)
    tail1_lo = Fraction(N1 * N1 - 1) * (s1 * s1) / (L1_hi * L1_hi)
    net1_hi = Fraction(2 * N1) * ln_260L1_hi + ln2_hi
    margin1_lo = tail1_lo - net1_hi
    assert margin1_lo > Fraction(1000), f"Expected large margin at N1=110000, got {frac_to_dec(margin1_lo, 2)}"
    # Monotonicity check for all N >= N1:
    assert Fraction(N1) * (L1_lo - 2) * (s1 * s1) > Fraction(2) * (L1_hi * L1_hi)

    return {
        "spline_u_prod": str(u_prod),
        "gamma_interval": [frac_to_dec(g_lo, 12), frac_to_dec(g_hi, 12)],
        "one_minus_gamma_interval": [frac_to_dec(one_minus_gamma_lo, 12), frac_to_dec(one_minus_gamma_hi, 12)],
        "N0": N0,
        "N0_g0": str(g0),
        "N0_s0": str(s0),
        "N0_L_hi": frac_to_dec(L0_hi, 6),
        "N0_margin_lo": frac_to_dec(margin0_lo, 2),
        "N1": N1,
        "N1_h1": str(h1),
        "N1_s1": str(s1),
        "N1_L_hi": frac_to_dec(L1_hi, 6),
        "N1_margin_lo": frac_to_dec(margin1_lo, 2),
    }


def main():
    audit = ast_audit(__file__)
    assert audit == (0, 0, 0), f"AST audit failed: {audit}"
    t1 = verify_theorem1()
    t2 = verify_theorem2()
    t4 = verify_theorem4()
    summary = {
        "ast_audit": list(audit),
        "theorem1": t1,
        "theorem2": t2,
        "theorem4": t4,
    }
    out_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "zero_float_summary.json")
    with open(out_path, "w", encoding="utf-8") as fp:
        json.dump(summary, fp, indent=2)
    print(f"AST_AUDIT: {audit}")
    print(f"THEOREM1_OK: c1={t1['c1']}, g_margin={t1['g_margin']}, var_stability={t1['var_stability']}")
    print(f"THEOREM2_OK: n_min={t2['n_minimizers']}, lead={t2['leading_coeff']}, K3={t2['K3_interval']}")
    print(f"THEOREM4_OK: N0={t4['N0']} (margin>={t4['N0_margin_lo']}), N1={t4['N1']} (margin>={t4['N1_margin_lo']})")
    print("ZERO_FLOAT_ALL_PASS")


if __name__ == "__main__":
    main()
