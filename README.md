# Failure of the Palais–Smale Condition for 2D Hydrodynamics $L^2$ Kinetic Energy (`arXiv:2205.01143v2`)

[![Lean 4](https://img.shields.io/badge/Lean-4.36.0_(Init--only)-blue)](https://lean-lang.org/)
[![License: MIT](https://img.shields.io/badge/License-MIT-green.svg)](LICENSE)
[![unsolved-science PR #4724](https://img.shields.io/badge/unsolved--science-PR%20%234724-purple)](https://github.com/Okidoki9903/unsolved-science/pull/4724)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24990808.svg)](https://doi.org/10.5281/zenodo.24990808)
[![Verify Lean 4](https://github.com/sntntHb/euler-2d-palais-smale-failure-lean4/actions/workflows/verify.yml/badge.svg)](https://github.com/sntntHb/euler-2d-palais-smale-failure-lean4/actions/workflows/verify.yml)

Standalone pure Lean 4 (`v4.36.0`, `Init`-only, zero external imports, zero custom axioms) formalization disproving **Problem 9** (`source/Problems_in_GHDfin.tex`, Section 5.3, lines 872–875) of Boris Khesin, Gerard Misiołek, and Alexander Shnirelman, *Geometric Hydrodynamics in Open Problems* (`arXiv:2205.01143v2`; *Archive for Rational Mechanics and Analysis*, 2023).

> **Problem 9.** Does the energy (action) functional corresponding to the $L^2$ kinetic energy metric (1.3) in 2D hydrodynamics satisfy the Palais–Smale condition?

**Answer: No.** On the flat 2-torus $\mathbb{T}^2 = (\mathbb{R}/2\pi\mathbb{Z})^2$ with normalized Haar measure $\mu = dx\,dy/(2\pi)^2$, using the smooth loop profile $a(t) = t^2(1-t)^2$, the oscillating horizontal shear-flow loops

$$
\gamma_n(t)(x, y) = \big(x + c_n a(t) \sin(n y), \; y\big)
$$

lie simultaneously in $\Omega_{e,e}(D_\mu^s(\mathbb{T}^2))$ and $\Lambda(D_\mu^s(\mathbb{T}^2))$ for every $s \ge 1$, satisfy $\det D\gamma_n \equiv 1$, global invertibility, $\mathrm{div}\, u_n \equiv 0$, $u_n \cdot \nabla u_n \equiv 0$, and exact coincidence of ambient and right-invariant first variations. Two explicit families refute the Palais–Smale condition:

1. **Theorem 1 (`palais_smale_fails_bounded_Hs_weak_L2_grad`, `family1_no_cauchy_subseq_Hs`):** With $c_n = n^{-s}$, $(\gamma_n)$ is uniformly bounded in $H^1([0,1], H^s(\mathbb{T}^2))$, has bounded energy $\frac{1}{210} n^{-2s}$, has both weak $L^2$ dual norm and strong $H^s$ dual norm of $d\mathcal{E}(\gamma_n)$ tending to $0$, yet is pairwise separated by $\ge 1/630$ in $L^2_t H^s_x$ and $\ge 13/630$ in $H^1_t H^s_x$.
2. **Theorem 2 (`palais_smale_fails_constant_energy_L2_noncompact`, `family2_no_cauchy_subseq_L2`):** With $c_n = 1$, $(\gamma_n)$ has constant energy $1/210$, vanishing strong $H^s$ dual norm of $d\mathcal{E}(\gamma_n)$, yet constant pairwise separation $1/630$ even in $L^2([0,1], L^2(\mathbb{T}^2))$.

## Repository Contents

- [`PalaisSmaleFailure2DEuler.lean`](PalaisSmaleFailure2DEuler.lean) — Standalone pure Lean `4.36.0` formalization (1,143 lines, 17 exported theorems, standard axioms `[propext, Classical.choice, Quot.sound]` only).
- [`REPORT.md`](REPORT.md) — Complete mathematical proof, prior-art audit, and remark on general compact 2D manifolds.
- [`verify_all.py`](verify_all.py) — Portable stdlib-only verification script (hygiene, Lean 4 compilation and `#print axioms` audit, exact rational checks, and 2D torus numerical quadrature checks).

## Quick Verification

```bash
python verify_all.py
```

Expected result: exit code `0`, zero warnings, all 17 exported theorems verified with standard axioms only.
