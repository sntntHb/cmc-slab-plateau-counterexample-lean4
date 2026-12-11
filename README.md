# Negative Resolution of Problem 3.3 of Rafael López (`arXiv:2505.01143v1`)

[![Lean 4](https://img.shields.io/badge/Lean-4.36.0_(Init--only)-blue)](https://lean-lang.org/)
[![License: MIT](https://img.shields.io/badge/License-MIT-green.svg)](LICENSE)
[![unsolved-science PR #4718](https://img.shields.io/badge/unsolved--science-PR%20%234718-purple)](https://github.com/Okidoki9903/unsolved-science/pull/4718)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24990828.svg)](https://doi.org/10.5281/zenodo.24990828)
[![Verify Lean 4](https://github.com/sntntHb/cmc-slab-plateau-counterexample-lean4/actions/workflows/verify.yml/badge.svg)](https://github.com/sntntHb/cmc-slab-plateau-counterexample-lean4/actions/workflows/verify.yml)

Standalone pure Lean 4 (`v4.36.0`, `Init`-only, zero external imports, zero custom axioms) formalization resolving **Problem 3.3 [3\*]** of Rafael López, *Open problems on compact constant mean curvature surfaces with boundary* (`arXiv:2505.01143v1`, May 2025; *Contemporary Mathematics*, Vol. 821, AMS, 2025, pp. 105–118).

> **Problem 3.3 [3\*].** Let $H \ne 0$ and let $C$ be a closed curve contained in a slab $S_w \subset \mathbb{R}^3$ of width $w$ such that $|H| < 2/w$. Does an $H$-topological disk exist spanning $C$ and included in $S_w$?

**Answer: No.** For every $H \ne 0$ and every slab width $w > 0$ satisfying $|H| < 2/w$, we establish four complementary obstructions:

1. **Planar Circle Obstruction (`planar_circle_no_H_surface`, `planar_circle_refutes_problem_3_3`):** For every $R > 1/|H|$ (in particular $R = 2/|H|$), the round horizontal circle $C_R = \mathbb{S}^1(R) \times \{0\} \subset S_w$ violates the Heinz–Kusner–López–Montiel flux bound $2|H||A_{e_3}(C)| \le L(C)$, so no compact immersed $H$-surface of any genus spans $C_R$.
2. **Non-Planar Curve Obstruction (`nonplanar_curve_not_coplanar`, `nonplanar_curve_refutes_problem_3_3`):** The smooth simple closed curve $C_{R,\varepsilon} = \{(R\cos\theta, R\sin\theta, \varepsilon\sin(2\theta))\}$ with $R = 2/|H|$ and $\varepsilon = \min(w/4, R/2)$ lies strictly in $S_w$, is certified non-planar by the exact 4-point determinant $\frac{48}{25} R^2 \varepsilon > 0$, and violates the flux bound.
3. **Confinement Obstruction Even When an $H$-Disk Exists (`hemisphere_midplane_exits_slab`, `hemisphere_arbitrary_height_exits_slab`, `hemisphere_window_exits_slab`):** Even for $C_{z_0} = \mathbb{S}^1(1/|H|) \times \{z_0\} \subset S_w$ (whose unique compact $H$-surfaces are the Brito–Earp hemispheres of radius $1/|H|$), both hemispheres exit $\overline{S_w}$ whenever $|z_0| < 1/|H| - w/2$ (including $z_0 = 0$ for all $w < 2/|H|$, and every $z_0 \in [-w/2, w/2]$ when $w < 1/|H|$).
4. **No Universal Slab Threshold (`slab_no_universal_threshold`, `ball_flux_compatibility`):** No positive threshold $|H| < f(w)$ depending solely on slab width $w$ can guarantee existence, in sharp contrast to Hildebrandt's ball bound.

## Repository Contents

- [`SlabPlateauCounterexample.lean`](SlabPlateauCounterexample.lean) — Standalone pure Lean `4.36.0` formalization (1,631 lines, 11 exported declarations over an arbitrary `OrderedField` plus explicit `RatModel.RatField` consistency model).
- [`REPORT.md`](REPORT.md) — Full mathematical proof, prior-art audit, and axiom table.
- [`verify_all.py`](verify_all.py) — Portable stdlib-only verification script (hygiene check, Lean 4 compilation and `#print axioms` audit, and independent exact-rational and Simpson-quadrature checks).

## Quick Verification

```bash
python verify_all.py
```

Expected result: exit code `0`, zero warnings, all 11 exported declarations verified with axioms restricted to `[]`, `[propext, Quot.sound]`, or `[propext, Classical.choice, Quot.sound]`.
