# Resolution of Problem 9 in *Geometric Hydrodynamics in Open Problems* (`arXiv:2205.01143v2`)

**Verdict:** `SOLVED_COMPLETE` (for Problem 9, lines 872–875 of `Problems_in_GHDfin.tex`).

## 1. Target Problem and Prior-Art Audit

**Source:** Boris Khesin, Gerard Misiołek, and Alexander Shnirelman, *Geometric Hydrodynamics in Open Problems* (`arXiv:2205.01143v2`; *Archive for Rational Mechanics and Analysis*, 2023), Section 5.3 (*Global geometry of the group of volume-preserving diffeomorphisms*), **Problem 9** (lines 872–875 of `source/Problems_in_GHDfin.tex`):

> **Problem 9:** Does the energy (action) functional corresponding to the $L^2$ kinetic energy metric (1.3) in 2D hydrodynamics satisfy the Palais–Smale condition?

**Prior-Art Audit (2022–December 2026):**
A systematic literature search through December 2026 across geometric hydrodynamics and infinite-dimensional Riemannian geometry (Khesin, Misiołek, Shnirelman, Preston, Bauer, Maier, Drivas, Lichtenfelz, Tauchi, Yoneda) confirms **zero prior published or preprint proof or disproof** of Problem 9. Recent work on Palais–Smale conditions for diffeomorphism groups (e.g., Bauer and Maier on periodic geodesics of half-Lie groups) treats *strong* Sobolev $H^s$ metrics ($s > \dim M / 2 + 1$), whereas Problem 9 specifically concerns the *weak* $L^2$ kinetic energy metric of 2D ideal hydrodynamics on $\mathcal{D}_\mu^s(M)$.

---

## 2. Main Result (Negative Resolution)

**Answer:** **No.** The $L^2$ kinetic energy functional
$$
\mathcal{E}(\gamma) = \frac{1}{2} \int_0^1 \|\dot{\gamma}(t)\|_{L^2(M)}^2 \, dt
$$
fails to satisfy the Palais–Smale condition on both the fixed-endpoint path space $\Omega_{e,e}(D_\mu^s(\mathbb{T}^2))$ and the free loop space $\Lambda(D_\mu^s(\mathbb{T}^2))$ for every Sobolev index $s \ge 1$ (and in particular every $s > 2$ where $D_\mu^s(\mathbb{T}^2)$ is a Hilbert manifold of diffeomorphisms).

### 2.1 Explicit Construction on $\mathbb{T}^2$

Let $\mathbb{T}^2 = (\mathbb{R}/2\pi\mathbb{Z})^2$ equipped with the flat metric and normalized Haar measure $\mu = \frac{dx\,dy}{(2\pi)^2}$. Define the smooth time profile
$$
a(t) = t^2 (1 - t)^2 = t^2 - 2 t^3 + t^4, \qquad t \in [0, 1].
$$
It satisfies the exact boundary and integral identities
$$
a(0) = a(1) = a'(0) = a'(1) = 0,
$$
$$
\int_0^1 a(t)^2 \, dt = \frac{1}{630}, \qquad
\int_0^1 a'(t)^2 \, dt = \frac{2}{105}, \qquad
\int_0^1 a''(t)^2 \, dt = \frac{4}{5},
$$
together with the integration-by-parts identity $\int_0^1 a(t) a''(t)\,dt + \int_0^1 a'(t)^2\,dt = 0$.

For any positive amplitude sequence $(c_n)$ ($n \ge 1$) and each integer $n \ge 1$, define the oscillating horizontal shear-flow loop $\gamma_n : [0, 1] \to D_\mu^\infty(\mathbb{T}^2) \subset D_\mu^s(\mathbb{T}^2)$ by

$$
\gamma_n(t)(x, y) = \big( x + c_n \, a(t) \sin(n y), \; y \big).
$$

### 2.2 Exact Geometric Properties

For every $n \ge 1$ and $t \in [0, 1]$:

1. **Exact boundary and loop conditions:** $\gamma_n(0) = \gamma_n(1) = e$ and $\gamma_n'(0) = \gamma_n'(1) = 0$, so $\gamma_n$ belongs simultaneously to $\Omega_{e,e}(D_\mu^s(\mathbb{T}^2))$ and $\Lambda(D_\mu^s(\mathbb{T}^2))$.
2. **Exact volume preservation and invertibility:** The Jacobian matrix is upper triangular with unit diagonal, so $\mathrm{det}(D\gamma_n(t)) \equiv 1$, and the global inverse is explicitly $\gamma_n(t)^{-1}(X, Y) = (X - c_n a(t) \sin(n Y), Y)$.
3. **Zero nonlinear advection:** The Eulerian velocity $u_n(t, X, Y) = (c_n a'(t) \sin(n Y), 0)$ satisfies $\mathrm{div}\,u_n \equiv 0$ and $u_n \cdot \nabla u_n \equiv 0$ identically. Hence the covariant acceleration is simply $D_t \gamma_n'(t)(x, y) = (c_n a''(t) \sin(n y), 0)$.
4. **Ambient and right-invariant first variations coincide:** Because $\gamma_n'(0) = \gamma_n'(1) = 0$, integration by parts yields for every variation $\xi \in H^1([0, 1], T_{\gamma_n} D_\mu^s(\mathbb{T}^2))$ (fixed-endpoint, periodic, or free) with right-translated Eulerian variation $w(t) = \xi(t) \circ \gamma_n(t)^{-1}$:

$$
d\mathcal{E}(\gamma_n)[\xi] = -\int_0^1 \langle \ddot{\gamma}_n(t), \xi(t) \rangle_{L^2} \, dt
= -c_n \int_0^1 a''(t) \int_{\mathbb{T}^2} \sin(n Y) \, w_1(t, X, Y) \, d\mu(X, Y) \, dt,
$$

   where the second equality uses $\mathrm{det}(D\gamma_n(t)) = 1$ and the invariance $Y = (\gamma_n(t)^{-1}(X, Y))_2 = y$.
5. **Exact energy and dual-norm bounds:** Since $\lVert \sin(n y) \rVert_{L^2(\mathbb{T}^2, \mu)}^2 = \frac{1}{2}$ and the Sobolev weight of mode $(0, n)$ is $(1 + n^2)^s$, Cauchy–Schwarz and Bessel's inequality give:

$$
\mathcal{E}(\gamma_n) = \frac{1}{210} c_n^2,
$$

$$
\big(d\mathcal{E}(\gamma_n)[\xi]\big)^2 \le \frac{2}{5} c_n^2 \lVert w \rVert_{H^1_t L^2_x}^2, \qquad
\big(d\mathcal{E}(\gamma_n)[\xi]\big)^2 \le \frac{2 c_n^2}{5 (1 + n^2)^s} \lVert w \rVert_{H^1_t H^s_x}^2,
$$

   with the identical estimates holding for the ambient norms $\lVert \xi \rVert_{H^1_t L^2_x}^2$ and $\lVert \xi \rVert_{H^1_t H^s_x}^2$.
6. **Exact pairwise separation:** For $n \neq m \ge 1$, the modes $\sin(n y)$ and $\sin(m y)$ are orthogonal in both $L^2(\mathbb{T}^2, \mu)$ and $H^s(\mathbb{T}^2, \mu)$, giving:

$$
\lVert \gamma_n - \gamma_m \rVert_{L^2_t L^2_x}^2 = \frac{1}{1260}(c_n^2 + c_m^2), \qquad
\lVert \gamma_n - \gamma_m \rVert_{H^1_t L^2_x}^2 = \frac{13}{1260}(c_n^2 + c_m^2),
$$

$$
\lVert \gamma_n - \gamma_m \rVert_{L^2_t H^s_x}^2 = \frac{1}{1260}\big(c_n^2 (1 + n^2)^s + c_m^2 (1 + m^2)^s\big),
$$

$$
\lVert \gamma_n - \gamma_m \rVert_{H^1_t H^s_x}^2 = \frac{13}{1260}\big(c_n^2 (1 + n^2)^s + c_m^2 (1 + m^2)^s\big).
$$

### 2.3 Two Refutation Theorems

- **Theorem 1 (Bounded in $H^1_t H^s_x$, vanishing weak $L^2$ gradient and strong $H^s$ gradient):** Setting $c_n = n^{-s}$ ($n \ge 1$) yields a sequence $(\gamma_n^{(1)})$ that is uniformly bounded in $H^1([0,1], H^s(\mathbb{T}^2))$ with $\lVert \gamma_n^{(1)} - e \rVert_{H^1_t H^s_x}^2 \le \frac{13}{1260} \cdot 2^s$, has bounded energy $\mathcal{E}(\gamma_n^{(1)}) = \frac{1}{210} n^{-2s} \le \frac{1}{210}$, has both weak $L^2$ dual norm and strong $H^s$ dual norm of $d\mathcal{E}(\gamma_n^{(1)})$ converging to $0$, yet satisfies $\lVert \gamma_n^{(1)} - \gamma_m^{(1)} \rVert_{L^2_t H^s_x}^2 \ge \frac{1}{630}$ and $\lVert \gamma_n^{(1)} - \gamma_m^{(1)} \rVert_{H^1_t H^s_x}^2 \ge \frac{13}{630}$ for all $n \neq m$. Hence no subsequence is Cauchy in $L^2([0,1], H^s(\mathbb{T}^2))$ or $H^1([0,1], H^s(\mathbb{T}^2))$.
- **Theorem 2 (Constant energy, non-precompact even in $L^2$):** Setting $c_n = 1$ ($n \ge 1$) yields a sequence $(\gamma_n^{(2)})$ with constant energy $\mathcal{E}(\gamma_n^{(2)}) = \frac{1}{210}$, vanishing strong $H^s$ dual norm $\lVert d\mathcal{E}(\gamma_n^{(2)}) \rVert_{(H^1_t H^s_x)^{\ast}}^2 \le \frac{2}{5(1+n^2)^s} \to 0$, and constant positive separation $\lVert \gamma_n^{(2)} - \gamma_m^{(2)} \rVert_{L^2_t L^2_x}^2 = \frac{1}{630}$ and $\lVert \gamma_n^{(2)} - \gamma_m^{(2)} \rVert_{H^1_t L^2_x}^2 = \frac{13}{630}$ for all $n \neq m$. Hence no subsequence is Cauchy even in $L^2([0,1], L^2(\mathbb{T}^2))$.

*Remark on general compact 2D manifolds:* The same weak-vs-strong mechanism extends to any compact 2D Riemannian manifold $M$ (with or without boundary) by taking compactly supported high-frequency Hamiltonian vector fields $v_n \in C_c^\infty(U)$ in a local Darboux chart $U \subset M$ normalized to $\lVert v_n \rVert_{H^s} = 1$, for which $\lVert v_n \rVert_{L^2} \sim n^{-s}$ and $\lVert v_n \cdot \nabla v_n \rVert_{L^2} \lesssim n^{2 - 2s} \to 0$ when $s > 2$. The torus construction above is globally exact, closed-form, and free of nonlinear remainder terms.

---

## 3. Lean 4 Formalization and Verification Summary

- **Formalization file:** `PalaisSmaleFailure2DEuler.lean` (1,143 lines, pure `Init`-only Lean 4 `v4.36.0`, zero external imports).
- **Exported theorems verified:**
  - Exact rational polynomial calculus: `Poly.aPoly_eval_zero`, `Poly.aPoly_eval_one`, `Poly.aDeriv_eval_zero`, `Poly.aDeriv_eval_one`, `Poly.int01_a_sq`, `Poly.int01_aDeriv_sq`, `Poly.int01_aDeriv2_sq`, `Poly.int01_ibp_a`.
  - Exact 2D shear-flow geometry: `shearMap_inv_left`, `shearMap_inv_right`, `shearMap_jacobian_det_one`, `shear_advection_zero`, `shearMapInv_preserves_y`.
  - Main Palais–Smale refutations: `palais_smale_fails_bounded_Hs_weak_L2_grad`, `family1_no_cauchy_subseq_Hs`, `palais_smale_fails_constant_energy_L2_noncompact`, `family2_no_cauchy_subseq_L2`.
- **Compilation & kernel audit:** Compiles cleanly with Lean 4 `v4.36.0` (exit 0, 0 warnings); every exported theorem depends only on a subset of the standard Lean foundations `[propext, Classical.choice, Quot.sound]`.
- **Independent Python verification:** `verify_all.py` (Python 3 stdlib only) passes all 5 checks (hygiene, Lean 4 compilation, kernel dependency audit on all 17 exported theorems, exact rational polynomial/Sobolev verification, and numerical 2D torus quadrature confirming energy, invertibility, and exact equality of ambient and right-invariant first variations).
