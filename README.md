# Resolution of the MUB Certainty and Uncertainty Conjecture of Puchala, Rudnicki, Chabuda, Paraniak, and Zyczkowski

Author: **Lluis Eriksson**  
License: MIT

## Overview

This repository accompanies the paper *"Resolution of the MUB Certainty and Uncertainty Conjecture of Puchala, Rudnicki, Chabuda, Paraniak, and Zyczkowski"* (*Phys. Rev. A* 92, 032109, 2015; arXiv:1506.07709).

Main theorems proved and certified:
1. **Theorem 1 ($N = 2$, $L = 3$):** Complete positive resolution of Conjecture 1 (lower bound, upper bound, width) and Conjecture 2 (Haar standard deviation / variance) with uniqueness of complete MUBs and explicit quantitative stability $\mathrm{Var}_\psi(\bar{S}_U) - \mathrm{Var}_\psi(\bar{S}_{\mathrm{MUB}_2}) \ge \frac{1}{108}\sum_{a<b}(\hat{u}_a\cdot\hat{u}_b)^2$ via exact Legendre coefficients $c_m = -\frac{4m+1}{2m(m+1)(2m-1)(2m+1)}$.
2. **Theorem 2 ($N = 3$, $L = 4$):** Purely analytic refutation of Conjecture 1(a) via the explicit phase-rotated family $U^{(t)} = (I, F\,\mathrm{diag}(1,e^{it},e^{-it}), F P, F P^2)$ obeying $\bar{S}_{\min}(U^{(t)}) = \ln 2 + \frac{1}{48} t^2 \ln(1/t^2) + \frac{\ln 432 - 4}{96} t^2 + O(t^2/\ln(1/t^2)) > \ln 2$.
3. **Theorem 3 (General Instability Criterion, $N \ge 3$):** Any complete set of MUBs with a finite flat-support global minimizer set and $Z(v) > N - 1$ spanning zero constraints is locally unstable under generic smooth perturbations by $+\Omega(\varepsilon^2 \ln(1/\varepsilon^2))$.
4. **Theorem 4 (All Large Dimensions):** Unconditional refutation of Conjecture 1(b) for every $N \ge 20{,}000$ and the width conjecture for every $N \ge 110{,}000$ via a $C^1$-smooth truncated entropy spline and the spherical logarithmic Sobolev inequality.

## Five-Layer Verification Pipeline

```bash
python verify/verify_zero_float.py       # Layer 1: AST (0,0,0) exact Q, Q(sqrt(3),i), rational intervals
python verify/hp_check.py                # Layer 2: 55-digit mpmath + seeded finite-N tables
pytest -W error -v tests/test_adversarial.py  # Layer 3: positive & adversarial red controls
python verify/make_figures.py            # Regenerate 300-DPI PDF figures (mpmath-backed)
python verify/check_tex_parity.py        # Layer 4: cell-parsed TeX parity & branding audit
cd lean && lake build                    # Layer 5: Lean 4.36.0 Init-only formalization (standard axioms <= {propext, Quot.sound})
```
