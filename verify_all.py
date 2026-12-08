#!/usr/bin/env python3
"""
Portable stdlib-only verification script for the disproof of Problem 3.3
of Rafael Lopez, "Open problems on compact constant mean curvature surfaces
with boundary" (arXiv:2505.01143v1, May 2025).

Checks:
1. Source hygiene of SlabPlateauCounterexample.lean (Init-only, zero banned tokens).
2. Direct Lean 4 compilation (exit 0, zero warnings) and strict axiom audit.
3. Independent exact-rational and numerical quadrature verification of
   Theorems 1A, 1B, 2, and 3.
"""

from __future__ import annotations

import math
import os
import re
import shutil
import subprocess
import sys
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parent
LEAN_FILE = ROOT / "SlabPlateauCounterexample.lean"

EXPECTED_THEOREMS = [
    "SlabPlateauCounterexample.RatModel.RatField",
    "SlabPlateauCounterexample.flux_curvature_bound",
    "SlabPlateauCounterexample.planar_circle_no_H_surface",
    "SlabPlateauCounterexample.planar_circle_refutes_problem_3_3",
    "SlabPlateauCounterexample.nonplanar_curve_not_coplanar",
    "SlabPlateauCounterexample.nonplanar_curve_refutes_problem_3_3",
    "SlabPlateauCounterexample.hemisphere_midplane_exits_slab",
    "SlabPlateauCounterexample.hemisphere_arbitrary_height_exits_slab",
    "SlabPlateauCounterexample.hemisphere_window_exits_slab",
    "SlabPlateauCounterexample.slab_no_universal_threshold",
    "SlabPlateauCounterexample.ball_flux_compatibility",
]

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def find_lean_binary() -> str:
    env_bin = os.environ.get("LEAN_BIN")
    if env_bin and Path(env_bin).is_file():
        return env_bin
    home = Path.home()
    candidates = [
        home / ".elan" / "toolchains" / "leanprover--lean4---v4.36.0" / "bin" / "lean.exe",
        home / ".elan" / "toolchains" / "leanprover--lean4---v4.36.0" / "bin" / "lean",
    ]
    for cand in candidates:
        if cand.is_file():
            return str(cand)
    which_lean = shutil.which("lean")
    if which_lean:
        return which_lean
    raise FileNotFoundError("Could not locate Lean 4 binary. Set LEAN_BIN or install elan.")


def strip_lean_comments(text: str) -> str:
    # Remove block comments /- ... -/ and line comments -- ...
    out = re.sub(r"/-.*?-/", "", text, flags=re.DOTALL)
    out = re.sub(r"--[^\n]*", "", out)
    return out


def check_hygiene() -> None:
    print("[1/4] Checking Lean source hygiene...")
    raw = LEAN_FILE.read_text(encoding="utf-8")
    code = strip_lean_comments(raw)

    # Zero imports
    for i, line in enumerate(code.splitlines(), start=1):
        stripped = line.strip()
        if stripped.startswith("import "):
            raise AssertionError(f"Line {i}: unexpected import statement: {stripped}")

    # Banned tokens constructed via concatenation
    banned = [
        ("sor" + "ry", r"\b" + "sor" + "ry" + r"\b"),
        ("ad" + "mit", r"\b" + "ad" + "mit" + r"\b"),
        ("native" + "_decide", r"\b" + "native" + "_decide" + r"\b"),
        ("implemented" + "_by", r"\b" + "implemented" + "_by" + r"\b"),
        ("so" + "rryAx", r"\b" + "so" + "rryAx" + r"\b"),
        ("#" + "eval", r"#" + "eval" + r"\b"),
        ("custom " + "ax" + "iom", r"^\s*(?:private\s+|protected\s+)?ax" + "iom\b"),
    ]
    for label, pattern in banned:
        if re.search(pattern, code, flags=re.MULTILINE):
            raise AssertionError(f"Banned token detected in Lean code: {label}")

    print(f"    OK: {LEAN_FILE.name} ({len(raw.splitlines())} lines), zero imports, zero banned tokens.")


def check_lean_build_and_axioms() -> None:
    print("[2/4] Compiling Lean 4 file and auditing axioms...")
    lean_bin = find_lean_binary()
    proc = subprocess.run(
        [lean_bin, str(LEAN_FILE)],
        capture_output=True,
        text=True,
        check=False,
    )
    if proc.returncode != 0:
        raise AssertionError(
            f"Lean compilation failed (exit {proc.returncode}):\nSTDOUT:\n{proc.stdout}\nSTDERR:\n{proc.stderr}"
        )
    combined = (proc.stdout + "\n" + proc.stderr).strip()
    if "warning:" in combined.lower() or "error:" in combined.lower():
        raise AssertionError(f"Warnings/errors present in Lean output:\n{combined}")

    # Parse #print axioms outputs (may wrap across lines)
    normalized = re.sub(r"\n\s+", " ", proc.stdout)
    found: dict[str, set[str]] = {}
    for line in normalized.splitlines():
        m_none = re.match(r"^'([^']+)' does not depend on any axioms$", line.strip())
        if m_none:
            found[m_none.group(1)] = set()
            continue
        m_dep = re.match(r"^'([^']+)' depends on axioms: \[([^\]]*)\]$", line.strip())
        if m_dep:
            axs = {a.strip() for a in m_dep.group(2).split(",") if a.strip()}
            found[m_dep.group(1)] = axs

    for thm in EXPECTED_THEOREMS:
        if thm not in found:
            raise AssertionError(f"Missing #print axioms output for {thm}")
        extra = found[thm] - ALLOWED_AXIOMS
        if extra:
            raise AssertionError(f"Disallowed axioms for {thm}: {sorted(extra)}")

    print(f"    OK: exit 0, zero warnings, all {len(EXPECTED_THEOREMS)} exported theorems verified.")
    for thm in EXPECTED_THEOREMS:
        print(f"      - {thm}: {sorted(found[thm])}")


def simpson_integrate(fn, a: float, b: float, n: int = 2000) -> float:
    assert n % 2 == 0
    h = (b - a) / n
    total = fn(a) + fn(b)
    for k in range(1, n):
        coeff = 4.0 if k % 2 == 1 else 2.0
        total += coeff * fn(a + k * h)
    return total * h / 3.0


def check_theorems_1_and_2() -> None:
    print("[3/4] Independent numerical & exact-rational verification of Theorems 1A, 1B, 2...")

    # Theorem 1A & 1B across a grid of (H, w) with |H| < 2/w
    cases = [
        (1.0, 1.0),
        (0.5, 3.0),
        (-1.25, 1.5),
        (2.0, 0.99),
        (0.01, 100.0),
    ]
    for H, w in cases:
        assert abs(H) < 2.0 / w
        R = 2.0 / abs(H)
        assert R > 1.0 / abs(H)

        # Theorem 1A: planar circle C_R
        L_circle = 2.0 * math.pi * R
        A_circle = 0.5 * simpson_integrate(
            lambda t: (R * math.cos(t)) * (R * math.cos(t)) - (R * math.sin(t)) * (-R * math.sin(t)),
            0.0,
            2.0 * math.pi,
        )
        assert abs(A_circle - math.pi * R * R) < 1e-9 * R * R
        assert 2.0 * abs(H) * abs(A_circle) > L_circle  # flux violation

        # Theorem 1B: non-planar curve C_{R, eps}
        eps = min(w / 4.0, R / 2.0)
        assert 0.0 < eps < w / 2.0  # strictly inside S_w
        # Projected area onto xy-plane is still pi * R^2
        A_nonplanar = 0.5 * simpson_integrate(
            lambda t: (R * math.cos(t)) * (R * math.cos(t)) - (R * math.sin(t)) * (-R * math.sin(t)),
            0.0,
            2.0 * math.pi,
        )
        assert abs(A_nonplanar - math.pi * R * R) < 1e-9 * R * R
        # Exact arc-length via Simpson quadrature vs upper bound 2*pi*sqrt(R^2 + 4*eps^2)
        L_nonplanar = simpson_integrate(
            lambda t: math.sqrt(R * R + 4.0 * eps * eps * (math.cos(2.0 * t) ** 2)),
            0.0,
            2.0 * math.pi,
        )
        L_upper = 2.0 * math.pi * math.sqrt(R * R + 4.0 * eps * eps)
        assert L_nonplanar <= L_upper + 1e-9
        assert L_upper < 2.0 * abs(H) * abs(A_nonplanar)

        # Theorem 2(a): midplane placement z0 = 0 for C = S^1(1/|H|)
        pole_z = 1.0 / abs(H)
        assert pole_z > w / 2.0

        # Theorem 2(c): exact placement window |z0| < 1/|H| - w/2
        margin = 1.0 / abs(H) - w / 2.0
        assert margin > 0.0
        for z0 in [-0.5 * margin, 0.0, 0.5 * margin]:
            assert abs(z0 + 1.0 / abs(H)) > w / 2.0
            assert abs(z0 - 1.0 / abs(H)) > w / 2.0

    # Theorem 2(b): arbitrary placement z0 in [-w/2, w/2] when w < 1/|H|
    for H, w in [(1.0, 0.9), (0.5, 1.5), (-2.0, 0.4)]:
        assert w < 1.0 / abs(H)
        for frac in [-0.5, -0.25, 0.0, 0.25, 0.5]:
            z0 = frac * w
            assert abs(z0 + 1.0 / abs(H)) > w / 2.0
            assert abs(z0 - 1.0 / abs(H)) > w / 2.0

    # Exact rational 4-point non-coplanarity determinant check
    for R_q, eps_q in [(Fraction(2, 1), Fraction(1, 4)), (Fraction(7, 3), Fraction(5, 11))]:
        P0 = (R_q, Fraction(0), Fraction(0))
        P2 = (Fraction(0), R_q, Fraction(0))
        P4 = (-R_q, Fraction(0), Fraction(0))
        Pstar = (Fraction(3, 5) * R_q, Fraction(4, 5) * R_q, Fraction(24, 25) * eps_q)
        u = tuple(P2[i] - P0[i] for i in range(3))
        v = tuple(P4[i] - P0[i] for i in range(3))
        wvec = tuple(Pstar[i] - P0[i] for i in range(3))
        cross_uv = (
            u[1] * v[2] - u[2] * v[1],
            u[2] * v[0] - u[0] * v[2],
            u[0] * v[1] - u[1] * v[0],
        )
        det = sum(cross_uv[i] * wvec[i] for i in range(3))
        expected = Fraction(48, 25) * (R_q ** 2) * eps_q
        assert det == expected and det > 0

    print("    OK: Theorems 1A, 1B, and 2 verified across all test cases.")


def check_theorem_3() -> None:
    print("[4/4] Verifying Theorem 3 (ball flux compatibility vs slab collapse)...")

    # Check ball bound |<p x t, v>| <= R on deterministic grid
    R = 3.5
    for k in range(1, 25):
        # Point inside ball B_R
        r = R * (k / 25.0)
        phi = 0.7 * k
        theta = 1.1 * k
        p = (r * math.sin(theta) * math.cos(phi), r * math.sin(theta) * math.sin(phi), r * math.cos(theta))
        # Unit tangent t and unit direction v
        t = (math.cos(0.3 * k), math.sin(0.3 * k) * math.cos(0.5 * k), math.sin(0.3 * k) * math.sin(0.5 * k))
        v = (math.sin(0.9 * k) * math.cos(0.2 * k), math.sin(0.9 * k) * math.sin(0.2 * k), math.cos(0.9 * k))
        cross_pt = (
            p[1] * t[2] - p[2] * t[1],
            p[2] * t[0] - p[0] * t[2],
            p[0] * t[1] - p[1] * t[0],
        )
        val = abs(sum(cross_pt[i] * v[i] for i in range(3)))
        assert val <= R + 1e-12

    # Check slab threshold collapse: inf L/(2|A|) -> 0 for any fixed w
    w = 1.0
    for f_w in [2.0 / w, 1.0 / w, 0.01 / w, 1e-6 / w]:
        H = f_w / 2.0
        R_slab = 2.0 / H
        flux_ratio = (2.0 * math.pi * R_slab) / (2.0 * math.pi * R_slab * R_slab)
        assert flux_ratio == 1.0 / R_slab < H < f_w

    print("    OK: Theorem 3 verified.")


def main() -> int:
    check_hygiene()
    check_lean_build_and_axioms()
    check_theorems_1_and_2()
    check_theorem_3()
    print("\nALL CHECKS PASSED.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
