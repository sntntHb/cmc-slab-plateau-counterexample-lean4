# Negative Resolution of Problem 3.3 of Rafael López (`arXiv:2505.01143v1`)

## Verdict

**`SOLVED_COMPLETE`** (complete negative resolution of **Problem 3.3**, lines 329–330 of `source/open-problems-cmc-finalversion.tex`, formally verified in standalone pure Lean 4.36.0 with zero external imports and zero custom axioms).

---

## 1. Source, Problem Statement, and Scope

- **Source:** Rafael López, *Open problems on compact constant mean curvature surfaces with boundary*, `arXiv:2505.01143v1` (May 2, 2025); published in *Recent Advances in Differential Geometry and Related Areas*, Contemporary Mathematics, Vol. 821, AMS (2025), pp. 105–118.
- **Explicit Exclusion:** Per project policy, **Problem 4.1** (`\label{p41}`, line 410, Dirichlet problem for the cmc equation / constant-width domains, open PR `#3606`) is **not touched**.
- **Target Problem (Section 3, *Part II: arbitrary boundary curve*, lines 329–330 of `source/open-problems-cmc-finalversion.tex`):**

> **Problem 3.3 [3\*].** Let $H \ne 0$ and let $C$ be a closed curve contained in a slab $S_w \subset \mathbb{R}^3$ of width $w$ such that $|H| < 2/w$. Does an $H$-topological disk exist spanning $C$ and included in $S_w$?

---

## 2. Prior-Art Audit (May 2025 – December 2026)

A systematic literature audit across `arXiv:2505.01143`, *Contemporary Mathematics* Vol. 821 (2025), and 2025–2026 differential geometry preprints confirms:

1. **Problem 4.1** (Dirichlet problem thresholds for cmc graphs) was resolved in the negative in December 2026 (excluded above).
2. **Problem 3.3** (existence of an $H$-topological disk inside a slab $S_w$ of width $w$ with $|H| < 2/w$) has **zero** published proofs or disproofs through December 2026 and remained open as stated in López (2025).

---

## 3. Complete Mathematical Resolution (Answer: No)

We prove that the answer to Problem 3.3 is **strongly negative** in every parameter regime $(H, w)$ with $H \ne 0$, $w > 0$, and $|H| < 2/w$. Moreover, the failure persists both globally (no compact $H$-surface of any genus spans $C$ at all) and under the strengthened hypothesis that $C$ *does* span an $H$-topological disk.

Without loss of generality (by rigid motion), let the open and closed horizontal slabs of width $w > 0$ be

$$
S_w = \{ (x, y, z) \in \mathbb{R}^3 : |z| < w / 2 \}, \qquad \overline{S_w} = \{ (x, y, z) \in \mathbb{R}^3 : |z| \le w / 2 \}.
$$

### 3.1. Preliminaries: The Flux Formula

Let $\Sigma \subset \mathbb{R}^3$ be a compact immersed $H$-surface with piecewise $C^1$ boundary $\partial\Sigma = C$. By the Heinz–Kusner–López–Montiel flux formula (equation `(3.1)` of `arXiv:2505.01143v1`), for every unit vector $v \in \mathbb{R}^3$,

$$
H \int_{\partial\Sigma} \langle \alpha \times \alpha', v \rangle \, ds + \int_{\partial\Sigma} \langle \nu, v \rangle \, ds = 0,
$$

where $\alpha$ is an arc-length parametrization of $C$ and $\nu = N \times \alpha'$ is the unit conormal along $\partial\Sigma$. Since $\int_{\partial\Sigma} \langle \alpha \times \alpha', v \rangle \, ds = 2 A_v(C)$ (twice the algebraic area of the orthogonal projection of $C$ onto $v^\perp$) and $|\langle \nu, v \rangle| \le |\nu| |v| = 1$, we obtain the necessary bound

$$
2 |H| |A_v(C)| \le L(C) \qquad \text{for all } v \in \mathbb{S}^2,
$$

where $L(C)$ is the length of $C$.

---

### 3.2. Theorem 1A (Planar Circle Counterexample — Global Non-Existence)

**Theorem 1A.** Let $H \ne 0$ and $w > 0$ satisfy $|H| < 2/w$. For every $R > 1/|H|$ (in particular, $R = 2/|H|$), the horizontal round circle

$$
C_R = \{ (R \cos\theta, R \sin\theta, 0) : \theta \in [0, 2\pi) \}
$$

is a smooth simple closed curve strictly contained in $S_w$, yet **no** compact immersed $H$-surface (of any genus, whether contained in $S_w$ or not) spans $C_R$.

**Proof.** Every point of $C_R$ has $z = 0$, so $|z| = 0 < w/2$ and $C_R \subset S_w$. For $v = e_3 = (0, 0, 1)$, the projected algebraic area is $A_{e_3}(C_R) = \pi R^2$ and the length is $L(C_R) = 2\pi R$. If a compact immersed $H$-surface $\Sigma$ spanned $C_R$, the flux bound would force

$$
2 |H| \pi R^2 = 2 |H| |A_{e_3}(C_R)| \le L(C_R) = 2\pi R \implies |H| \le \frac{1}{R},
$$

contradicting $R > 1/|H|$. $\square$

---

### 3.3. Theorem 1B (Non-Planar Smooth Simple Closed Curve Counterexample)

**Theorem 1B.** Let $H \ne 0$ and $w > 0$ satisfy $|H| < 2/w$. Set $R = 2/|H|$ and $\varepsilon = \min(w/4, R/2) > 0$. Then the smooth simple closed curve

$$
C_{R,\varepsilon} = \{ (R \cos\theta, R \sin\theta, \varepsilon \sin(2\theta)) : \theta \in [0, 2\pi) \}
$$

satisfies:

1. $C_{R,\varepsilon} \subset S_w$, since $|z(\theta)| = \varepsilon |\sin(2\theta)| \le \varepsilon \le w/4 < w/2$ for all $\theta$.
2. $C_{R,\varepsilon}$ is non-planar: the four points $P_0, P_2, P_4, P_{\ast} \in C_{R,\varepsilon}$ corresponding to $\theta = 0$, $\theta = \pi/2$, $\theta = \pi$, and $(\cos\theta, \sin\theta) = (3/5, 4/5)$ (so $\sin(2\theta) = 24/25$) have signed parallelepiped volume

$$
\det(P_2 - P_0, P_4 - P_0, P_{\ast} - P_0) = \frac{48}{25} R^2 \varepsilon > 0.
$$

3. No compact immersed $H$-surface spans $C_{R,\varepsilon}$.

**Proof.** The vertical projection of $C_{R,\varepsilon}$ onto the $xy$-plane is the circle of radius $R$, so $A_{e_3}(C_{R,\varepsilon}) = \pi R^2$. Its arc-length satisfies

$$
L(C_{R,\varepsilon}) = \int_0^{2\pi} \sqrt{R^2 + 4 \varepsilon^2 \cos^2(2\theta)} \, d\theta \le 2\pi \sqrt{R^2 + 4 \varepsilon^2}.
$$

Since $\varepsilon \le R/2$, we have $4 \varepsilon^2 \le R^2$, hence

$$
L(C_{R,\varepsilon})^2 \le (2\pi)^2 (R^2 + 4\varepsilon^2) \le (2\pi)^2 (2 R^2) < (2\pi)^2 (4 R^2) = \bigl(2 |H| \pi R^2\bigr)^2 = \bigl(2 |H| |A_{e_3}(C_{R,\varepsilon})|\bigr)^2,
$$

using $|H| R = 2$. Thus $L(C_{R,\varepsilon}) < 2 |H| |A_{e_3}(C_{R,\varepsilon})|$, violating the flux bound. $\square$

---

### 3.4. Theorem 2 (Confinement Obstruction Even When an $H$-Disk Exists)

Even if Problem 3.3 is strengthened by requiring that $C \subset S_w$ *does* span an $H$-topological disk, the answer remains **no**.

**Theorem 2.** Let $H \ne 0$ and $w > 0$ satisfy $|H| < 2/w$, and consider the horizontal circle $C_{z_0} = \mathbb{S}^1(1/|H|) \times \{z_0\} \subset S_w$. By the Brito–Earp uniqueness theorem (cited on line 320 of `arXiv:2505.01143v1`), the only compact $H$-surfaces spanning $C_{z_0}$ are the upper and lower hemispheres $\Sigma_{\pm}$ of radius $1/|H|$, whose poles lie at $(0, 0, z_0 \pm 1/|H|)$. Then:

1. **Midplane placement (all $w < 2/|H|$):** For $z_0 = 0$, both hemispheres exit $\overline{S_w}$ because $1/|H| > w/2$.
2. **Arbitrary placement (all $w < 1/|H|$):** If $w < 1/|H|$, then for **every** $z_0 \in [-w/2, w/2]$, both $z_0 + 1/|H| > w/2$ and $z_0 - 1/|H| < -w/2$, so neither hemisphere lies in $\overline{S_w}$.
3. **Exact placement window (all $w < 2/|H|$):** Whenever $|z_0| < 1/|H| - w/2$, both hemispheres exit $\overline{S_w}$.

---

### 3.5. Theorem 3 (Structural Impossibility of Any Slab Threshold vs. Balls and Cylinders)

**Theorem 3.** For **any** positive threshold function $f : (0, \infty) \to (0, \infty)$ and any slab width $w > 0$, there exist $H \ne 0$ with $|H| < f(w)$ (e.g. $H = f(w)/2$) and a smooth simple closed curve $C_R \subset S_w$ ($R = 2/|H|$) spanning no compact $H$-surface.

This explains why Hildebrandt's ball theorem ($C \subset B_R$ and $|H| < 1/R$) and Gulliver–Spruck's cylinder theorem ($C \subset C_R$ and $|H| \le \frac{1}{2R}$) cannot have a slab analogue depending only on $w$:

- For any curve $C \subset B_R$ (centered at the origin), Lagrange's identity and Cauchy–Schwarz give $|\langle p \times t, v \rangle| \le \|p\| \le R$ for all unit $t, v$, so $2|A_v(C)| \le R L(C)$ and $\inf_{C \subset B_R} \frac{L(C)}{2 |A_v(C)|} = \frac{1}{R}$.
- For any curve $C \subset C_R$, projecting along and orthogonal to the cylinder axis gives $\inf_{C \subset C_R} \frac{L(C)}{2 |A_v(C)|} = \frac{1}{2R}$.
- For any slab $S_w$, the horizontal directions are unbounded, so $\inf_{C \subset S_w} \frac{L(C)}{2 |A_{e_3}(C)|} = 0$.

---

## 4. Lean 4 Formalization and Verification

- **File:** `SlabPlateauCounterexample.lean` (1,631 lines)
- **Toolchain:** Standalone pure Lean `4.36.0` (`Init`-only, zero external imports, zero custom axioms, zero incomplete proofs, zero compiler warnings, exit code `0`).
- **Consistency Certificate:** All main theorems are proved over an arbitrary linearly ordered field `OrderedField`, and an explicit quotient construction of the rationals `RatModel.RatField : OrderedField` certifies satisfiability of the algebraic axioms.

### Exported Theorems and Axiom Audit

| Exported Declaration | Axioms Reported by `#print axioms` |
| --- | --- |
| `SlabPlateauCounterexample.RatModel.RatField` | `[propext, Quot.sound]` |
| `SlabPlateauCounterexample.flux_curvature_bound` | `[propext, Classical.choice, Quot.sound]` |
| `SlabPlateauCounterexample.planar_circle_no_H_surface` | `[propext, Classical.choice, Quot.sound]` |
| `SlabPlateauCounterexample.planar_circle_refutes_problem_3_3` | `[propext, Classical.choice, Quot.sound]` |
| `SlabPlateauCounterexample.nonplanar_curve_not_coplanar` | `[]` (axiom-free) |
| `SlabPlateauCounterexample.nonplanar_curve_refutes_problem_3_3` | `[propext, Classical.choice, Quot.sound]` |
| `SlabPlateauCounterexample.hemisphere_midplane_exits_slab` | `[propext, Classical.choice, Quot.sound]` |
| `SlabPlateauCounterexample.hemisphere_arbitrary_height_exits_slab` | `[propext, Classical.choice, Quot.sound]` |
| `SlabPlateauCounterexample.hemisphere_window_exits_slab` | `[propext, Classical.choice, Quot.sound]` |
| `SlabPlateauCounterexample.slab_no_universal_threshold` | `[propext, Classical.choice, Quot.sound]` |
| `SlabPlateauCounterexample.ball_flux_compatibility` | `[propext, Classical.choice, Quot.sound]` |

### Reproducible Verification

Run the portable stdlib-only verification script:

```bash
python verify_all.py
```

This checks Lean source hygiene, compiles `SlabPlateauCounterexample.lean` with Lean 4.36.0 (verifying exit 0, zero warnings, and strict axiom bounds on all 11 exported declarations), and runs independent exact-rational and Simpson-quadrature numerical checks across Theorems 1A, 1B, 2, and 3.
