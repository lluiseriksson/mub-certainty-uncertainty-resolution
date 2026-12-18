#!/usr/bin/env python3
"""
55-digit mpmath high-precision verification and reproducible numerical illustrations for:
  "Refutation of the MUB Certainty and Uncertainty Conjecture of
   Puchala, Rudnicki, Chabuda, Paraniak, and Zyczkowski"
Author: Lluis Eriksson
"""

import json
import os
import mpmath as mp
import numpy as np
from scipy.optimize import minimize

mp.mp.dps = 55


def legendre_even_table(x, max_m):
    """Return list [P_0(x), P_2(x), ..., P_{2*max_m}(x)] via exact 3-term recurrence."""
    p_prev = mp.mpf(1)
    p_curr = x
    out = [p_prev]
    for n in range(1, 2 * max_m):
        p_next = ((2 * n + 1) * x * p_curr - n * p_prev) / (n + 1)
        p_prev, p_curr = p_curr, p_next
        if (n + 1) % 2 == 0:
            out.append(p_curr)
    return out


def h2_mp(p):
    if p <= 0 or p >= 1:
        return mp.mpf(0)
    return -p * mp.log(p) - (1 - p) * mp.log(1 - p)


def H_mp(probs):
    s = mp.mpf(0)
    for p in probs:
        if p > 0:
            s -= p * mp.log(p)
    return s


def avg_S_and_grad_np(x, bases):
    """Evaluate averaged Shannon entropy and its exact Euclidean gradient w.r.t. x = [Re(z), Im(z)]."""
    p = len(x) // 2
    z = x[:p] + 1j * x[p:]
    r = np.linalg.norm(z)
    v = z / r
    tot = 0.0
    grad_v = np.zeros(p, dtype=complex)
    L = len(bases)
    for U in bases:
        u = U @ v
        pr = np.abs(u) ** 2
        mask = pr > 1e-300
        if np.any(mask):
            lnp = np.zeros_like(pr)
            lnp[mask] = np.log(pr[mask])
            tot -= np.sum(pr[mask] * lnp[mask])
            w = np.zeros_like(u)
            w[mask] = -2.0 * (1.0 + lnp[mask]) * u[mask]
            grad_v += U.conj().T @ w
    tot /= L
    grad_v /= L
    # Project tangential to sphere and divide by ||z||
    g_z = (grad_v - np.real(np.vdot(v, grad_v)) * v) / r
    return float(tot), np.concatenate([g_z.real, g_z.imag])


def verify_theorem1_hp():
    s_min_2 = (mp.mpf(2) / 3) * mp.log(2)
    p_max_2 = (1 + 1 / mp.sqrt(3)) / 2
    s_max_2 = h2_mp(p_max_2)
    width_2 = s_max_2 - s_min_2

    # Quadrature check of c_1, ..., c_6
    max_quad_err = mp.mpf(0)
    for m in range(1, 7):
        exact = -mp.mpf(4 * m + 1) / (2 * m * (m + 1) * (2 * m - 1) * (2 * m + 1))

        def integrand(t, m=m):
            x = 1 - t * t
            return 2 * t * h2_mp((1 + x) / 2) * legendre_even_table(x, m)[m]

        num = (4 * m + 1) * mp.quad(integrand, [0, 1], maxdegree=5)
        err = abs(num - exact)
        if err > max_quad_err:
            max_quad_err = err
        assert err < mp.mpf("1e-25"), f"Legendre m={m} mismatch: {err}"

    def f_int(t):
        x = 1 - t * t
        return 2 * t * h2_mp((1 + x) / 2)

    def f2_int(t):
        x = 1 - t * t
        v = h2_mp((1 + x) / 2)
        return 2 * t * v * v

    mean_2 = mp.quad(f_int, [0, 1], maxdegree=5)
    assert abs(mean_2 - mp.mpf("0.5")) < mp.mpf("1e-25")
    g1_exact = mp.quad(f2_int, [0, 1], maxdegree=5) - mean_2 ** 2

    g0_sum = mp.mpf(0)
    g1_sum = mp.mpf(0)
    p2m_0 = mp.mpf(1)
    for m in range(1, 1001):
        p2m_0 = -p2m_0 * (2 * m - 1) / (2 * m)
        denom = mp.mpf(2 * m * (m + 1) * (2 * m - 1) * (2 * m + 1))
        w_m = mp.mpf(4 * m + 1) / (denom * denom)
        g0_sum += w_m * p2m_0
        g1_sum += w_m
    assert abs(g1_sum - g1_exact) < mp.mpf("1e-18")

    var_mub2 = (3 * g1_exact + 6 * g0_sum) / 9
    std_mub2 = mp.sqrt(var_mub2)

    min_ratio = mp.mpf(10)
    w_cache = [
        mp.mpf(4 * m + 1) / (mp.mpf(2 * m * (m + 1) * (2 * m - 1) * (2 * m + 1)) ** 2)
        for m in range(1, 121)
    ]
    for k in range(1, 101):
        c = mp.mpf(k) / 100
        ptab = legendre_even_table(c, 120)
        gc = sum(w_cache[m - 1] * ptab[m] for m in range(1, 121))
        ratio = (gc - g0_sum) / (c * c)
        if ratio < min_ratio:
            min_ratio = ratio
    assert min_ratio > mp.mpf(1) / 24

    return {
        "s_min_2": mp.nstr(s_min_2, 16),
        "s_max_2": mp.nstr(s_max_2, 16),
        "width_2": mp.nstr(width_2, 16),
        "max_quad_err": mp.nstr(max_quad_err, 6),
        "g0": mp.nstr(g0_sum, 16),
        "g1": mp.nstr(g1_exact, 16),
        "var_mub2": mp.nstr(var_mub2, 16),
        "std_mub2": mp.nstr(std_mub2, 16),
        "min_g_ratio_over_c2": mp.nstr(min_ratio, 12),
    }


def _mp_chart_val_grad_hess(y, bases_mp, pivot):
    """
    In 55-digit mpmath, evaluate bar_S(psi(y)), analytic gradient (4-vec),
    and analytic/central-difference Hessian (4x4) in projective chart where
    coordinate `pivot` is fixed to 1 and the other two complex coords are y[0]+i*y[1], y[2]+i*y[3].
    """
    other = [idx for idx in range(3) if idx != pivot]

    def _val_and_grad(yv):
        z = [mp.mpc(0)] * 3
        z[pivot] = mp.mpc(1, 0)
        z[other[0]] = mp.mpc(yv[0], yv[1])
        z[other[1]] = mp.mpc(yv[2], yv[3])
        r2 = sum(abs(c) ** 2 for c in z)
        r = mp.sqrt(r2)
        v = [c / r for c in z]
        tot = mp.mpf(0)
        gv = [mp.mpc(0)] * 3
        for U in bases_mp:
            u = [sum(U[row, col] * v[col] for col in range(3)) for row in range(3)]
            w = [mp.mpc(0)] * 3
            for row in range(3):
                pr = abs(u[row]) ** 2
                if pr > 0:
                    lp = mp.log(pr)
                    tot -= pr * lp
                    w[row] = -2 * (1 + lp) * u[row]
            for col in range(3):
                gv[col] += sum(mp.conj(U[row, col]) * w[row] for row in range(3))
        tot /= 4
        gv = [c / 4 for c in gv]
        dot_rv = sum(mp.re(mp.conj(v[j]) * gv[j]) for j in range(3))
        gz = [(gv[j] - dot_rv * v[j]) / r for j in range(3)]
        grad = [
            mp.re(gz[other[0]]),
            mp.im(gz[other[0]]),
            mp.re(gz[other[1]]),
            mp.im(gz[other[1]]),
        ]
        return tot, grad

    val, grad = _val_and_grad(y)
    # 2nd-order central finite difference of the exact analytic gradient -> ~40+ digits accurate Hessian
    h = mp.mpf("1e-24")
    H = mp.zeros(4, 4)
    for j in range(4):
        yp = list(y)
        ym = list(y)
        yp[j] += h
        ym[j] -= h
        _, gp = _val_and_grad(yp)
        _, gm = _val_and_grad(ym)
        for i in range(4):
            H[i, j] = (gp[i] - gm[i]) / (2 * h)
    # Symmetrize
    for i in range(4):
        for j in range(i + 1, 4):
            avg = (H[i, j] + H[j, i]) / 2
            H[i, j] = avg
            H[j, i] = avg
    return val, grad, H


def verify_theorem2_hp():
    ln2 = mp.log(2)
    basis_3 = mp.mpf(3) / 4 * mp.log(3)
    K3 = (mp.log(432) - 4) / 96

    # Build 55-digit MUBs in C^3
    w = mp.exp(2 * mp.pi * mp.j / 3)
    s3 = mp.sqrt(3)
    F = mp.matrix([[1, 1, 1], [1, w, w**2], [1, w**2, w]]) / s3
    U0 = mp.eye(3)
    U2 = F * mp.diag([1, w**2, w**2])
    U3 = F * mp.diag([1, w, w])

    w_np = np.exp(2j * np.pi / 3)
    F_np = np.array([[1, 1, 1], [1, w_np, w_np**2], [1, w_np**2, w_np]], dtype=complex) / np.sqrt(3)
    U0_np = np.eye(3, dtype=complex)
    U2_np = F_np @ np.diag([1, w_np**2, w_np**2])
    U3_np = F_np @ np.diag([1, w_np, w_np])

    # Check exact MUB_3 minimizer at t=0 in 55-digit mpmath
    v0_mp = [1 / mp.sqrt(2), -1 / mp.sqrt(2), mp.mpf(0)]
    tot0 = mp.mpf(0)
    for U in [U0, F, U2, U3]:
        u = U * mp.matrix(v0_mp)
        tot0 += H_mp([abs(u[i]) ** 2 for i in range(3)])
    assert abs(tot0 / 4 - ln2) < mp.mpf("1e-52")

    rng = np.random.default_rng(2026)
    t_table = []
    for t_str in ["0.005", "0.01", "0.02", "0.05", "0.1", "0.2", "0.3"]:
        t_mp = mp.mpf(t_str)
        t_f = float(t_str)
        U1t_np = F_np @ np.diag([1.0, np.exp(1j * t_f), np.exp(-1j * t_f)])
        bases_np = [U0_np, U1t_np, U2_np, U3_np]
        best_val = 1e9
        best_psi = None
        starts = [rng.normal(size=6) for _ in range(120)]
        for pair in [(0, 1), (0, 2), (1, 2)]:
            for c in range(3):
                v = np.zeros(3, dtype=complex)
                v[pair[0]] = 1.0
                v[pair[1]] = -w_np**c
                starts.append(np.concatenate([v.real, v.imag]))
        for x0 in starts:
            r = minimize(
                avg_S_and_grad_np,
                x0,
                args=(bases_np,),
                jac=True,
                method="BFGS",
                options={"maxiter": 300, "gtol": 1e-12},
            )
            if r.fun < best_val:
                best_val = r.fun
                best_psi = r.x[:3] + 1j * r.x[3:]

        # 55-digit mpmath Newton polish in projective chart to < 1e-40 stationarity!
        pivot = int(np.argmax(np.abs(best_psi)))
        best_psi = best_psi / best_psi[pivot]
        other = [idx for idx in range(3) if idx != pivot]
        y = [
            mp.mpf(float(best_psi[other[0]].real)),
            mp.mpf(float(best_psi[other[0]].imag)),
            mp.mpf(float(best_psi[other[1]].real)),
            mp.mpf(float(best_psi[other[1]].imag)),
        ]
        Dt_mp = mp.diag([1, mp.exp(mp.j * t_mp), mp.exp(-mp.j * t_mp)])
        bases_mp = [U0, F * Dt_mp, U2, U3]
        for _ in range(16):
            val_mp, grad_mp, H_mat = _mp_chart_val_grad_hess(y, bases_mp, pivot)
            gnorm = mp.sqrt(sum(g * g for g in grad_mp))
            if gnorm < mp.mpf("1e-42"):
                break
            step = mp.lu_solve(H_mat, mp.matrix([-g for g in grad_mp]))
            # Backtracking line search to guarantee monotone decrease
            lam = mp.mpf(1)
            for _ls in range(12):
                y_try = [y[i] + lam * step[i] for i in range(4)]
                v_try, _, _ = _mp_chart_val_grad_hess(y_try, bases_mp, pivot)
                if v_try <= val_mp:
                    y = y_try
                    break
                lam /= 2
        val_mp, grad_mp, _ = _mp_chart_val_grad_hess(y, bases_mp, pivot)
        gnorm = mp.sqrt(sum(g * g for g in grad_mp))
        assert gnorm < mp.mpf("1e-35"), f"Newton polish did not converge at t={t_str}: gnorm={gnorm}"

        diff_mp = val_mp - ln2
        asym_mp = (t_mp ** 2 / 48) * mp.log(1 / (t_mp ** 2)) + K3 * (t_mp ** 2)
        assert diff_mp > 0, f"Expected strict violation at t={t_str}"
        t_table.append({
            "t": t_str,
            "s_min_candidate": mp.nstr(val_mp, 13),
            "diff_candidate": mp.nstr(diff_mp, 10),
            "asym_pred": mp.nstr(asym_mp, 10),
            "ratio_diff_over_asym": mp.nstr(diff_mp / asym_mp, 8),
            "chart_grad_norm": mp.nstr(gnorm, 4),
        })

    return {
        "ln2": mp.nstr(ln2, 16),
        "basis_3": mp.nstr(basis_3, 16),
        "K3": mp.nstr(K3, 16),
        "ln5_mub9": mp.nstr(mp.log(5), 16),
        "t_table": t_table,
    }


def verify_theorem4_hp():
    gamma = mp.euler
    one_minus_gamma = 1 - gamma

    # Verify N0 = 20000 and N1 = 110000 exact margins in 55 digits
    N0 = 20000
    g0 = mp.mpf(388) / 1000
    s0 = mp.mpf(19) / 20 * g0
    L0 = mp.log(5 * N0) + 2
    gap0 = one_minus_gamma - mp.log(N0) / (N0 + 1) - mp.mpf(1) / (2 * N0) - mp.mpf(1) / 30
    assert gap0 > g0
    margin0 = (N0 * N0 - 1) * (s0 ** 2) / (L0 ** 2) - 2 * N0 * mp.log(110 * L0) - mp.log(2)
    assert margin0 > mp.mpf("5460.92")

    N1 = 110000
    h1 = mp.mpf(1985) / 10000
    s1 = mp.mpf(24) / 25 * h1
    L1 = mp.log(mp.mpf(20 * N1) / 3) + 2
    half_gap1 = mp.mpf("0.5") * (one_minus_gamma - mp.log(N1) / (N1 + 1) - mp.mpf(1) / (2 * N1) - mp.mpf(1) / 40)
    assert half_gap1 > h1
    margin1 = (N1 * N1 - 1) * (s1 ** 2) / (L1 ** 2) - 2 * N1 * mp.log(260 * L1) - mp.log(2)
    assert margin1 > mp.mpf("1206.40")

    # Reproducible finite-N empirical table (fixed seed 42) for N = 3, 5, 7, 11, 13, 17, 23, 29
    # Uses exact analytic gradients in BFGS for tight cross-platform reproducibility.
    rng = np.random.default_rng(42)
    finite_rows = []
    for p in [3, 5, 7, 11, 13, 17, 23, 29]:
        bases = [np.eye(p, dtype=complex)]
        for _ in range(p):
            Z = rng.normal(size=(p, p)) + 1j * rng.normal(size=(p, p))
            Q, R = np.linalg.qr(Z)
            d = np.diag(R)
            bases.append(Q * (d / np.abs(d)))
        H_mean = sum(mp.mpf(1) / k for k in range(2, p + 1))
        basis_mub = mp.mpf(p) / (p + 1) * mp.log(p)
        mub_width_lb = basis_mub - H_mean

        # 4000 random states + 8 analytic-gradient BFGS restarts for heuristic max and min
        Zs = rng.normal(size=(4000, p)) + 1j * rng.normal(size=(4000, p))
        Zs /= np.linalg.norm(Zs, axis=1, keepdims=True)
        vals = np.zeros(len(Zs))
        for U in bases:
            P = np.clip(np.abs(Zs @ U.T) ** 2, 1e-300, 1.0)
            vals += -np.sum(P * np.log(P), axis=1)
        vals /= len(bases)

        def neg_avg_S_and_grad(x):
            v, g = avg_S_and_grad_np(x, bases)
            return -v, -g

        h_max = float(vals.max())
        h_min = float(vals.min())
        for _ in range(8):
            x0 = rng.normal(size=2 * p)
            r1 = minimize(
                neg_avg_S_and_grad,
                x0,
                jac=True,
                method="BFGS",
                options={"maxiter": 250, "gtol": 1e-11},
            )
            if -r1.fun > h_max:
                h_max = float(-r1.fun)
            r2 = minimize(
                avg_S_and_grad_np,
                x0,
                args=(bases,),
                jac=True,
                method="BFGS",
                options={"maxiter": 250, "gtol": 1e-11},
            )
            if r2.fun < h_min:
                h_min = float(r2.fun)

        finite_rows.append({
            "N": p,
            "H_N_minus_1": mp.nstr(H_mean, 8),
            "mub_basis_lb": mp.nstr(basis_mub, 8),
            "mub_width_lb": mp.nstr(mub_width_lb, 8),
            "haar_max_heuristic": f"{h_max:.6f}",
            "haar_min_heuristic": f"{h_min:.6f}",
            "haar_width_heuristic": f"{h_max - h_min:.6f}",
            "heuristic_below_mub_lb": bool(h_max < float(basis_mub)),
        })

    return {
        "gamma": mp.nstr(gamma, 16),
        "one_minus_gamma": mp.nstr(one_minus_gamma, 16),
        "N0_margin": mp.nstr(margin0, 10),
        "N1_margin": mp.nstr(margin1, 10),
        "finite_rows": finite_rows,
    }


def main():
    t1 = verify_theorem1_hp()
    t2 = verify_theorem2_hp()
    t4 = verify_theorem4_hp()
    out = {"theorem1": t1, "theorem2": t2, "theorem4": t4}
    out_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "hp_summary.json")
    with open(out_path, "w", encoding="utf-8") as fp:
        json.dump(out, fp, indent=2)
    print(f"T1_HP: s_min={t1['s_min_2']}, s_max={t1['s_max_2']}, std={t1['std_mub2']}, max_quad_err={t1['max_quad_err']}")
    print(f"T2_HP: ln2={t2['ln2']}, K3={t2['K3']}, t=0.3 cand={t2['t_table'][-1]['s_min_candidate']} (gnorm={t2['t_table'][-1]['chart_grad_norm']})")
    print(f"T4_HP: 1-gamma={t4['one_minus_gamma']}, N0_margin={t4['N0_margin']}, N1_margin={t4['N1_margin']}")
    for r in t4["finite_rows"]:
        print(f"  N={r['N']:>2}: mub_lb={r['mub_basis_lb']} vs haar_max_heur={r['haar_max_heuristic']} (below={r['heuristic_below_mub_lb']}), width_lb={r['mub_width_lb']} vs haar_w_heur={r['haar_width_heuristic']}")
    print("HP_ALL_PASS")


if __name__ == "__main__":
    main()
