#!/usr/bin/env python3
"""
Generate 300-DPI publication figures for:
  "Resolution of the MUB Certainty and Uncertainty Conjecture of
   Puchala, Rudnicki, Chabuda, Paraniak, and Zyczkowski"
Author: Lluis Eriksson

Uses mpmath high-precision evaluation for all analytic curves to avoid
float64 cancellation or underflow near extremal points.
"""

import json
import os
import mpmath as mp
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

mp.mp.dps = 40

REPO = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
FIG_DIR = os.path.join(REPO, "paper", "figures")
os.makedirs(FIG_DIR, exist_ok=True)

plt.rcParams.update({
    "font.family": "serif",
    "font.size": 10,
    "axes.labelsize": 10,
    "axes.titlesize": 10.5,
    "legend.fontsize": 8.8,
    "xtick.labelsize": 9,
    "ytick.labelsize": 9,
    "figure.dpi": 300,
    "savefig.dpi": 300,
    "axes.grid": True,
    "grid.alpha": 0.28,
})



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

def make_fig1():
    """Fig 1: N = 2 exact Legendre covariance excess g(c) - g(0) vs exact c^2 / 24 lower bound."""
    cs = [mp.mpf(k) / 200 for k in range(201)]
    # Precompute w_m for m = 1..150 in mpmath
    ws = []
    for m in range(1, 151):
        denom = mp.mpf(2 * m * (m + 1) * (2 * m - 1) * (2 * m + 1))
        ws.append(mp.mpf(4 * m + 1) / (denom * denom))
    # g(0)
    p0 = mp.mpf(1)
    g0 = mp.mpf(0)
    for m in range(1, 151):
        p0 = -p0 * (2 * m - 1) / (2 * m)
        g0 += ws[m - 1] * p0

    excess = []
    lb = []
    m1_only = []
    for c in cs:
        ptab = legendre_even_table(c, 150)
        gc = sum(ws[m - 1] * ptab[m] for m in range(1, 151))
        excess.append(float(gc - g0))
        lb.append(float(c * c / 24))
        m1_only.append(float(mp.mpf(5) / 96 * c * c))

    c_arr = np.array([float(c) for c in cs])
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(9.2, 3.6))

    ax1.plot(c_arr, excess, color="#1f4e79", lw=2.0, label=r"Exact $g(c) - g(0)$")
    ax1.plot(c_arr, m1_only, color="#c55a11", lw=1.4, ls="--", label=r"Leading $m=1$ term $\frac{5}{96}c^2$")
    ax1.plot(c_arr, lb, color="#2e7d32", lw=1.6, ls="-.", label=r"Certified lower bound $\frac{1}{24}c^2$")
    ax1.set_xlabel(r"Axis overlap $c = |\hat{u}_a \cdot \hat{u}_b|$")
    ax1.set_ylabel(r"Covariance excess $g(c) - g(0)$")
    ax1.set_title(r"(a) Exact qubit covariance excess ($N=2$)")
    ax1.legend(loc="upper left", frameon=True)

    # Panel (b): Ratio (g(c) - g(0)) / c^2 vs certified 1/24 = 0.041667
    mask = c_arr > 0
    ratio = np.array(excess)[mask] / (c_arr[mask] ** 2)
    ax2.plot(c_arr[mask], ratio, color="#1f4e79", lw=2.0, label=r"$(g(c) - g(0)) / c^2$")
    ax2.axhline(1.0 / 24.0, color="#2e7d32", lw=1.6, ls="-.", label=r"Certified floor $1/24 \approx 0.04167$")
    ax2.axhline(5.0 / 96.0, color="#c55a11", lw=1.2, ls="--", label=r"Leading $m=1$ coeff. $5/96 \approx 0.05208$")
    ax2.set_xlabel(r"Axis overlap $c = |\hat{u}_a \cdot \hat{u}_b|$")
    ax2.set_ylabel(r"Normalized ratio $(g(c) - g(0))/c^2$")
    ax2.set_title(r"(b) Uniform strict positivity across $c \in (0,1]$")
    ax2.set_ylim(0.038, 0.055)
    ax2.legend(loc="lower right", frameon=True)

    fig.tight_layout()
    fig.savefig(os.path.join(FIG_DIR, "fig1_n2_stability.pdf"), bbox_inches="tight")
    plt.close(fig)


def make_fig2(hp_data):
    """Fig 2: N = 3 phase-rotated family U^(t) beating MUB_3 lower bound ln 2."""
    K3 = (mp.log(432) - 4) / 96
    ts = [mp.mpf(k) / 1000 for k in range(2, 321, 2)]
    asym_vals = [float((t**2 / 48) * mp.log(1 / (t**2)) + K3 * t**2) for t in ts]
    lead_vals = [float((t**2 / 48) * mp.log(1 / (t**2))) for t in ts]
    t_arr = np.array([float(t) for t in ts])

    tab = hp_data["theorem2"]["t_table"]
    t_pts = np.array([float(r["t"]) for r in tab])
    diff_pts = np.array([float(r["diff"]) for r in tab])

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(9.2, 3.6))

    ax1.plot(t_arr, np.array(asym_vals) * 1e3, color="#1f4e79", lw=1.9,
             label=r"Asymptotic $\frac{1}{48}t^2\ln(1/t^2) + K_3 t^2$")
    ax1.plot(t_arr, np.array(lead_vals) * 1e3, color="#c55a11", lw=1.3, ls="--",
             label=r"Leading term $\frac{1}{48}t^2\ln(1/t^2)$")
    ax1.scatter(t_pts, diff_pts * 1e3, color="#b71c1c", s=34, zorder=5,
                label=r"60-digit $\bar{S}_{\min}(U^{(t)}) - \ln 2$")
    ax1.axhline(0.0, color="black", lw=0.8)
    ax1.set_xlabel(r"Phase rotation parameter $t$")
    ax1.set_ylabel(r"Excess $10^3 \cdot (\bar{S}_{\min}(U^{(t)}) - \ln 2)$")
    ax1.set_title(r"(a) Strict MUB refutation at $N=3$ ($L=4$)")
    ax1.legend(loc="upper left", frameon=True)

    # Panel (b): Log-log plot showing exact singular-logarithm scaling as t -> 0+
    ts_small = [mp.power(10, mp.mpf(-3) + mp.mpf(k) * mp.mpf("2.5") / 80) for k in range(81)]
    ts_s = np.array([float(t) for t in ts_small])
    asym_s = np.array([float((t**2 / 48) * mp.log(1 / (t**2)) + K3 * t**2) for t in ts_small])
    lead_s = np.array([float((t**2 / 48) * mp.log(1 / (t**2))) for t in ts_small])

    ax2.loglog(ts_s, asym_s, color="#1f4e79", lw=1.9, label=r"Two-term asymptotic formula")
    ax2.loglog(ts_s, lead_s, color="#c55a11", lw=1.3, ls="--", label=r"Leading $\frac{1}{48}t^2\ln(1/t^2)$")
    ax2.loglog(t_pts, diff_pts, "o", color="#b71c1c", ms=5.5, zorder=5, label=r"60-digit evaluated $\bar{S}_{\min}(U^{(t)}) - \ln 2$")
    ax2.set_xlabel(r"Phase rotation parameter $t$ (log scale)")
    ax2.set_ylabel(r"$\bar{S}_{\min}(U^{(t)}) - \ln 2$ (log scale)")
    ax2.set_title(r"(b) Singular-logarithm scaling as $t \to 0^+$")
    ax2.legend(loc="lower right", frameon=True)

    fig.tight_layout()
    fig.savefig(os.path.join(FIG_DIR, "fig2_n3_violation.pdf"), bbox_inches="tight")
    plt.close(fig)


def make_fig3(hp_data):
    """Fig 3: Finite-N and asymptotic separation between MUBs and Haar-random bases."""
    rows = hp_data["theorem4"]["finite_rows"]
    Ns = np.array([r["N"] for r in rows], dtype=float)
    H_means = np.array([float(r["H_N_minus_1"]) for r in rows])
    mub_ubs = np.array([float(r["mub_basis_lb"]) for r in rows])
    haar_maxs = np.array([float(r["haar_max_opt"]) for r in rows])
    haar_mins = np.array([float(r["haar_min_opt"]) for r in rows])

    # Smooth curves for ln N - bar S (deficit below log N)
    N_grid = np.linspace(3, 30, 200)
    mub_deficit = np.log(N_grid) / (N_grid + 1.0)
    haar_mean_deficit = np.array([float(mp.log(n) - (mp.digamma(n + 1) + mp.euler - 1)) for n in N_grid])

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(9.2, 3.6))

    # Panel (a): Upper bound deficit ln N - S_max (higher deficit = SMALLER upper bound = BETTER!)
    ax1.plot(N_grid, mub_deficit, color="#b71c1c", lw=2.0,
             label=r"MUB basis ceiling $\frac{\ln N}{N+1}$ (upper bound on $\ln N - \bar{S}_{\max}$)")
    ax1.plot(N_grid, haar_mean_deficit, color="#1f4e79", lw=1.6, ls="--",
             label=r"Haar mean deficit $\ln N - (H_N - 1) \to 1 - \gamma$")
    ax1.scatter(Ns, np.log(Ns) - haar_maxs, color="#2e7d32", s=38, zorder=5,
                label=r"Sampled Haar $\ln N - \bar{S}_{\max}(U_{\mathrm{Haar}})$")
    ax1.axhline(float(1 - mp.euler), color="#555555", lw=1.0, ls=":")
    ax1.set_xlabel(r"Hilbert space dimension $N$")
    ax1.set_ylabel(r"Deficit below $\ln N$: $\ln N - \bar{S}_{\max}$")
    ax1.set_title(r"(a) Upper-bound crossover (Haar beats MUB for $N \geq 17$)")
    ax1.legend(loc="center right", frameon=True, fontsize=8.0)

    # Panel (b): Width S_max - S_min asymptotic separation
    N_log = np.logspace(np.log10(3), 5.5, 250)
    mub_w_lb = [float(mp.mpf(n) / (n + 1) * mp.log(n) - (mp.digamma(n + 1) + mp.euler - 1)) for n in N_log]
    ax2.semilogx(N_log, mub_w_lb, color="#b71c1c", lw=2.0,
                 label=r"MUB width lower bound $\frac{N}{N+1}\ln N - (H_N - 1)$")
    ax2.axhline(float(1 - mp.euler), color="#b71c1c", lw=1.0, ls=":",
                label=r"Asymptotic MUB floor $1 - \gamma \approx 0.4228$")
    ax2.semilogx(Ns, haar_maxs - haar_mins, "s-", color="#1f4e79", ms=4.5, lw=1.3,
                 label=r"Sampled Haar width ($N \leq 29$)")
    ax2.axvline(20000, color="#2e7d32", lw=1.3, ls="--", label=r"Certified $N_0 = 20{,}000$ (Conj. 1b)")
    ax2.axvline(110000, color="#c55a11", lw=1.3, ls="-.", label=r"Certified $N_1 = 110{,}000$ (Width)")
    ax2.set_xlabel(r"Hilbert space dimension $N$ (log scale)")
    ax2.set_ylabel(r"Entropy width $\bar{S}_{\max} - \bar{S}_{\min}$")
    ax2.set_title(r"(b) Certified asymptotic width separation")
    ax2.set_ylim(-0.02, 0.58)
    ax2.legend(loc="lower right", frameon=True, fontsize=7.6)

    fig.tight_layout()
    fig.savefig(os.path.join(FIG_DIR, "fig3_asymptotic_width.pdf"), bbox_inches="tight")
    plt.close(fig)


def main():
    hp_path = os.path.join(REPO, "verify", "hp_summary.json")
    with open(hp_path, "r", encoding="utf-8") as fp:
        hp_data = json.load(fp)
    make_fig1()
    make_fig2(hp_data)
    make_fig3(hp_data)
    print("FIGURES_ALL_GENERATED")


if __name__ == "__main__":
    main()
