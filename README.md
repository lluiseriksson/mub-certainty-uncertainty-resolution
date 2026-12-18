# Refutation of the MUB Certainty and Uncertainty Conjecture of Puchala, Rudnicki, Chabuda, Paraniak, and Zyczkowski

Author: **Lluis Eriksson**  
License: MIT

## Overview

This repository accompanies the paper *"Refutation of the MUB Certainty and Uncertainty Conjecture of Puchala, Rudnicki, Chabuda, Paraniak, and Zyczkowski"* (*Phys. Rev. A* 92, 032109, 2015; arXiv:1506.07709).

Main theorems proved:
1. **Theorem 2.2 ($N = 2$, $L = 3$):** Complete positive resolution of Conjecture 1 (lower bound, upper bound, width) and Conjecture 2 (Haar standard deviation / variance) with uniqueness of complete MUBs and explicit quantitative stability in terms of $D(U) = \sum_{a<b}(\hat{u}_a\cdot\hat{u}_b)^2$: defects $\ge \frac{1}{9}D(U)$, $\frac{1}{45}D(U)$, $\frac{2}{15}D(U)$, and $\frac{1}{108}D(U)$ respectively, the last via exact Legendre coefficients $c_m = -\frac{4m+1}{2m(m+1)(2m-1)(2m+1)}$.
2. **Theorem 3.2 ($N = 3$, $L = 4$):** Purely analytic refutation of Conjecture 1(a) via the explicit phase-rotated family $U^{(t)} = (I, F\,\mathrm{diag}(1,e^{it},e^{-it}), F P, F P^2)$ obeying $\bar{S}_{\min}(U^{(t)}) = \ln 2 + \frac{1}{48} t^2 \ln(1/t^2) + \frac{\ln 432 - 4}{96} t^2 + O(t^2/\ln(1/t^2)) > \ln 2$.
3. **Theorem 4.1 & Corollary 4.2 (General Flat-Minimizer Instability & $N = 9$):** Any complete set of MUBs in dimension $N \ge 3$ whose global minimizers all have flat nonzero probabilities automatically has a finite minimizer set with $Z(v) > N - 1$ spanning zero rows and is locally unstable under generic smooth perturbations by $+\Omega(\varepsilon^2 \ln(1/\varepsilon^2))$. Combined with an explicit exact witness over $\mathbb{F}_9$ attaining $\bar{S}_{\min}(\mathrm{MUB}_9) = \ln 5$, this also refutes Conjecture 1(a) unconditionally at $N = 9$.
4. **Theorem 5.3 (All Large Dimensions):** Unconditional refutation of Conjecture 1(b) for every $N \ge 20{,}000$ and the width conjecture for every $N \ge 110{,}000$ (whenever a complete MUB exists) via a $C^1$-smooth truncated entropy spline and the spherical logarithmic Sobolev inequality.

## Five-Layer Verification Pipeline

Analytical convergence, entropy minimization on $\mathbb{C}P^{N-1}$, asymptotic expansions, derivative monotonicity, and probabilistic concentration are proved analytically in the paper; the five repository layers verify the discrete algebraic identities, exact outward rational-interval endpoints, and reproducible numerical illustrations:

```bash
python verify/verify_zero_float.py            # Layer 1: AST (0,0,0) exact Q, Q(sqrt(3),i), outward rational intervals
python verify/hp_check.py                     # Layer 2: 55-digit mpmath + Newton-refined & seeded heuristic tables
pytest -W error -v tests/test_adversarial.py  # Layer 3: 11 positive & adversarial red controls
python verify/make_figures.py                 # Regenerate 300-DPI PDF figures (55-digit mpmath-backed)
python verify/check_tex_parity.py             # Layer 4: cell-parsed TeX parity, outward interval & branding audit
cd lean && lake build                         # Layer 5: Lean 4.36.0 Init-only algebraic declarations (standard axioms <= {propext, Quot.sound})
```
