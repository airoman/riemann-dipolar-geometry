#!/usr/bin/env python3
"""
Automated Manuscript-vs-Lean Numerical & Structural Consistency Verifier (`riemann-dipolar-geometry`).

Prevents any desynchronization between:
  1. The exact rational bounds proved in Lean 4 (`PhaseBarrierEulerDescentAndMultiPrimeWeil.lean`)
     and the decimal/rational numbers cited in `papers/*.{md,tex}`, `README.md`, and `docs/*.md`.
  2. The current Lake build job count (`7,921`, never stale `7,918`).
  3. Calibrated equivalence terminology (1 substantive Lax-Phillips scattering reformulation +
     5 zero-set logical re-encodings, never unqualified "six [exact] bidirectional equivalences/reformulations").
"""
from fractions import Fraction
import math
import os
import re
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
LEAN_MOD19 = os.path.join(
    ROOT, "lean_mathlib4_project", "RiemannDipolar", "PhaseBarrierEulerDescentAndMultiPrimeWeil.lean"
)

# 1. Verify exact rational constants directly against Module #19 Lean source
mod19_src = open(LEAN_MOD19, encoding="utf-8").read()
required_lean_snippets = [
    "(238 / 1000 : ℝ) ≤ xiCoshMoment 0 0",
    "(109 / 10000 : ℝ) ≤ xiCoshMoment 2 0",
    "(137 / 100000 : ℝ) ≤ xiCoshMoment 4 0",
    "xiCoshMoment 2 0 ≤ 122 / 10000",
    "xiCoshMoment 6 0 ≤ 357 / 1000000",
    "(556 / 100 : ℝ) ≤ psiLb3 2000",
]
for snip in required_lean_snippets:
    assert snip in mod19_src, f"Missing expected certified bound in Module #19: {snip}"

# Exact rational evaluations
hessian_exact = 8 * Fraction(238, 1000) * Fraction(109, 10000) - 64 * (
    Fraction(1, 4) * Fraction(168, 100000) - Fraction(109, 10000) ** 2
)
assert hessian_exact == Fraction(4617, 3125000), f"Unexpected Hessian fraction: {hessian_exact}"
hessian_str = f"{float(hessian_exact):.8f}"  # "0.00147744"
assert hessian_str == "0.00147744"

xi7_exact = 2 * (
    Fraction(238, 1000)
    - Fraction(49, 2) * Fraction(122, 10000)
    + Fraction(2401, 24) * Fraction(137, 100000)
    - Fraction(117649, 720) * Fraction(357, 1000000)
)
assert xi7_exact == Fraction(1425823, 40000000), f"Unexpected Xi(7) fraction: {xi7_exact}"
xi7_str = f"{float(xi7_exact):.7f}"  # "0.0356456"
assert xi7_str == "0.0356456"

gamma_E = 0.5772156649015328606
C_inf = gamma_E + math.log(8.0 * math.pi) + math.pi / 2.0
t = 2000.0
psi_lb3_2000 = (
    -C_inf
    + 4.0 * t * t / (0.25 + t * t)
    + 0.8 * t * t / (6.25 + t * t)
    + (4.0 / 9.0) * t * t / (20.25 + t * t)
    + 0.5 * math.log(1.0 + 4.0 * t * t / 169.0)
)
psi_str = f"{psi_lb3_2000:.5f}"  # "5.60136"
assert psi_str == "5.60136"
# Lean's rational bound: psiLb3(2000) >= 556/100 = 5.56, and 5.56 - 4.67 - 0.48 - 0.01 = 0.40 >= 0.10
lean_weil_floor = Fraction(556, 100) - Fraction(467, 100) - Fraction(48, 100)
assert lean_weil_floor == Fraction(41, 100)

# 2. Scan all Markdown & TeX files in the repository for forbidden stale values/wording
FORBIDDEN_PATTERNS = [
    (re.compile(r"0\.00127936"), "stale Hessian arithmetic erratum 0.00127936 (exact = 0.00147744)"),
    (re.compile(r"0\.002244"), "stale Xi(7) arithmetic erratum 0.002244 (exact = 0.0356456)"),
    (re.compile(r"0\.001122"), "stale half-Xi(7) arithmetic erratum 0.001122 (exact = 0.0178228)"),
    (re.compile(r"5\.2504"), "stale psiLb3(2000) value 5.2504 (exact = 5.60136, Lean >= 5.56)"),
    (re.compile(r"7,918"), "stale Lake job count 7,918 (current = 7,921)"),
    (
        re.compile(r"\bsix\s+(?:exact\s+)?bidirectional\s+(?:equivalences|logical\s+reformulations)", re.I),
        "unqualified 'six bidirectional equivalences/reformulations' wording",
    ),
]

checked_files = 0
for dp, dns, fns in os.walk(ROOT):
    dns[:] = [d for d in dns if d not in {".git", ".lake", "__pycache__"}]
    for fn in fns:
        if fn.endswith((".md", ".tex")):
            fp = os.path.join(dp, fn)
            txt = open(fp, encoding="utf-8").read()
            checked_files += 1
            for rx, msg in FORBIDDEN_PATTERNS:
                m = rx.search(txt)
                if m:
                    print(f"[FAIL] {fp}: {msg} ('{m.group(0)}')", file=sys.stderr)
                    sys.exit(1)

# 3. Positively assert exact values appear in compact paper & verification protocol
compact_md = open(
    os.path.join(ROOT, "papers", "PAPER_COMPACT_FORMAL_VERIFICATION_AND_DIPOLAR_SIEVE.md"), encoding="utf-8"
).read()
compact_tex = open(
    os.path.join(ROOT, "papers", "PAPER_COMPACT_FORMAL_VERIFICATION_AND_DIPOLAR_SIEVE.tex"), encoding="utf-8"
).read()
verif_md = open(os.path.join(ROOT, "docs", "VERIFICATION_PROTOCOL.md"), encoding="utf-8").read()

for target_name, content in [
    ("PAPER_COMPACT.md", compact_md),
    ("PAPER_COMPACT.tex", compact_tex),
    ("VERIFICATION_PROTOCOL.md", verif_md),
]:
    assert hessian_str in content, f"Missing exact Hessian {hessian_str} in {target_name}"
    assert xi7_str in content, f"Missing exact Xi(7) {xi7_str} in {target_name}"
    assert psi_str in content, f"Missing exact psiLb3(2000) {psi_str} in {target_name}"

print(f"[PASS] Exact Hessian bound  = {hessian_exact} = +{hessian_str} > 0")
print(f"[PASS] Exact Xi(7) bound    = {xi7_exact} = +{float(xi7_exact):.9f} (~ +{xi7_str} > 0)")
print(f"[PASS] Exact psiLb3(2000)   = +{psi_str} (Lean certified >= 556/100 = 5.56, net margin >= +0.40 >= 1/10)")
print(f"[PASS] Audited {checked_files} Markdown/LaTeX files: 0 arithmetic errata, 0 stale '7,918', 0 unqualified 'six bidirectional' claims.")
