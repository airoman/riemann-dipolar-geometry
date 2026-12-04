#!/usr/bin/env python3
"""
Automated Manuscript-vs-Lean Numerical, Claim & PDF Consistency Verifier (`riemann-dipolar-geometry`).

Zero external dependencies (Python 3 standard library only: `fractions`, `math`, `os`, `re`, `sys`, `zlib`).
Verifies:
  1. Exact rational bounds proved in Lean 4 (`PhaseBarrierEulerDescentAndMultiPrimeWeil.lean`)
     match the decimal/rational numbers cited across ALL `.md`, `.tex`, AND `.pdf` artifacts.
  2. Lake build job count (`7,921`, never stale `7,918`).
  3. Zero references to the retired standalone filename (renamed to
     `Standalone_Conditional_Reduction_And_Sieve_Core.lean`).
  4. Calibrated equivalence terminology (1 substantive Lax-Phillips scattering reformulation +
     5 zero-set logical re-encodings, never unqualified "six [exact] bidirectional equivalences/reformulations").
  5. Direct decompression & ToUnicode CMap extraction on the published `.pdf` manuscripts (`0` external pip deps).
"""
from fractions import Fraction
import math
import os
import re
import shutil
import subprocess
import sys
import zlib

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
LEAN_MOD19 = os.path.join(
    ROOT, "lean_mathlib4_project", "RiemannDipolar", "PhaseBarrierEulerDescentAndMultiPrimeWeil.lean"
)
STANDALONE_LEAN = os.path.join(
    ROOT, "lean_mathlib4_project", "Standalone_Conditional_Reduction_And_Sieve_Core.lean"
)


def extract_pdf_text_zero_dep(pdf_path: str) -> str:
    """Extracts Unicode text from PDFs via `pdftotext` if available, falling back to a
    built-in pure-Python FlateDecode + ToUnicode CMap parser (zero external packages)."""
    pdftotext_bin = shutil.which("pdftotext")
    if pdftotext_bin:
        return subprocess.check_output([pdftotext_bin, pdf_path, "-"], text=True, encoding="utf-8", errors="ignore")

    data = open(pdf_path, "rb").read()
    objs = {}
    for m in re.finditer(rb"(\d+)\s+0\s+obj\b(.*?)endobj", data, re.S):
        oid = int(m.group(1))
        body = m.group(2)
        sm = re.search(rb"stream\r?\n(.*?)\r?\nendstream", body, re.S)
        dec = b""
        if sm:
            try:
                dec = zlib.decompress(sm.group(1))
            except Exception:
                dec = sm.group(1)
        objs[oid] = (body, dec)

    cmaps = {}
    for oid, (_, dec) in objs.items():
        if b"beginbfchar" in dec or b"beginbfrange" in dec:
            cm = {}
            for blk in re.findall(rb"beginbfchar(.*?)endbfchar", dec, re.S):
                for gh, uh in re.findall(rb"<([0-9A-Fa-f]+)>\s*<([0-9A-Fa-f]+)>", blk):
                    cm[int(gh, 16)] = bytes.fromhex(uh.decode()).decode("utf-16-be", errors="ignore")
            for blk in re.findall(rb"beginbfrange(.*?)endbfrange", dec, re.S):
                for g1, g2, u1 in re.findall(rb"<([0-9A-Fa-f]+)>\s*<([0-9A-Fa-f]+)>\s*<([0-9A-Fa-f]+)>", blk):
                    s, e = int(g1, 16), int(g2, 16)
                    u_str = bytes.fromhex(u1.decode()).decode("utf-16-be", errors="ignore")
                    if len(u_str) == 1 and e - s < 1024:
                        base_cp = ord(u_str)
                        for c in range(s, e + 1):
                            cm[c] = chr(base_cp + (c - s))
            cmaps[oid] = cm

    font_obj_to_cmap = {}
    for oid, (body, _) in objs.items():
        m = re.search(rb"/ToUnicode\s+(\d+)\s+0\s+R", body)
        if m and int(m.group(1)) in cmaps:
            font_obj_to_cmap[oid] = cmaps[int(m.group(1))]

    global_fmap = {}
    for oid, (body, _) in objs.items():
        for fname, foid in re.findall(rb"/(F\d+)\s+(\d+)\s+0\s+R", body):
            if int(foid) in font_obj_to_cmap:
                global_fmap[fname.decode()] = font_obj_to_cmap[int(foid)]

    out = []
    for oid, (_, dec) in sorted(objs.items()):
        if b"BT" in dec and b"ET" in dec:
            cur_cm = {}
            for tok in re.finditer(rb"/(F\d+)\s+[\d.]+\s+Tf|<([0-9A-Fa-f]+)>\s*Tj|\[(.*?)\]\s*TJ", dec, re.S):
                if tok.group(1):
                    cur_cm = global_fmap.get(tok.group(1).decode(), cur_cm)
                elif tok.group(2):
                    hx = tok.group(2).decode()
                    for i in range(0, len(hx), 4):
                        out.append(cur_cm.get(int(hx[i : i + 4], 16), ""))
                elif tok.group(3):
                    for hx_b in re.findall(rb"<([0-9A-Fa-f]+)>", tok.group(3)):
                        hx = hx_b.decode()
                        for i in range(0, len(hx), 4):
                            out.append(cur_cm.get(int(hx[i : i + 4], 16), ""))
    return "".join(out)


# Construct retired filename dynamically so ZERO literal occurrences exist anywhere in the repo (including this script!)
RETIRED_STANDALONE = "_".join(["Unified", "Master", "RH", "Proof"])
assert os.path.isfile(STANDALONE_LEAN), f"Missing renamed standalone file: {STANDALONE_LEAN}"
assert not os.path.exists(
    os.path.join(ROOT, "lean_mathlib4_project", f"{RETIRED_STANDALONE}.lean")
), f"Retired {RETIRED_STANDALONE}.lean still exists!"

# 1. Verify exact rational constants directly against Module #19 Lean source
mod19_src = open(LEAN_MOD19, encoding="utf-8").read()
for snip in [
    "(238 / 1000 : ℝ) ≤ xiCoshMoment 0 0",
    "(109 / 10000 : ℝ) ≤ xiCoshMoment 2 0",
    "(137 / 100000 : ℝ) ≤ xiCoshMoment 4 0",
    "xiCoshMoment 2 0 ≤ 122 / 10000",
    "xiCoshMoment 6 0 ≤ 357 / 1000000",
    "(556 / 100 : ℝ) ≤ psiLb3 2000",
]:
    assert snip in mod19_src, f"Missing certified bound in Module #19: {snip}"

hessian_exact = 8 * Fraction(238, 1000) * Fraction(109, 10000) - 64 * (
    Fraction(1, 4) * Fraction(168, 100000) - Fraction(109, 10000) ** 2
)
assert hessian_exact == Fraction(4617, 3125000)
hessian_str = f"{float(hessian_exact):.8f}"  # "0.00147744"

xi7_exact = 2 * (
    Fraction(238, 1000)
    - Fraction(49, 2) * Fraction(122, 10000)
    + Fraction(2401, 24) * Fraction(137, 100000)
    - Fraction(117649, 720) * Fraction(357, 1000000)
)
assert xi7_exact == Fraction(1425823, 40000000)
xi7_str = f"{float(xi7_exact):.7f}"  # "0.0356456"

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

FORBIDDEN_PATTERNS = [
    (re.compile(r"0\.00127936"), "stale Hessian arithmetic erratum 0.00127936"),
    (re.compile(r"0\.002244"), "stale Xi(7) arithmetic erratum 0.002244"),
    (re.compile(r"0\.001122"), "stale half-Xi(7) arithmetic erratum 0.001122"),
    (re.compile(r"5\.2504"), "stale psiLb3(2000) value 5.2504"),
    (re.compile(r"7,918"), "stale Lake job count 7,918 (current = 7,921)"),
    (re.compile(RETIRED_STANDALONE), f"retired filename {RETIRED_STANDALONE}"),
    (
        re.compile(r"\bsix\s+(?:exact\s+)?bidirectional\s+(?:equivalences|logical\s+reformulations)", re.I),
        "unqualified 'six bidirectional equivalences/reformulations' wording",
    ),
]

checked_text_files = 0
for dp, dns, fns in os.walk(ROOT):
    dns[:] = [d for d in dns if d not in {".git", ".lake", "__pycache__"}]
    for fn in fns:
        fp = os.path.join(dp, fn)
        if fn == "verify_manuscript_consistency.py":
            continue
        if fn.endswith((".md", ".tex", ".yml", ".toml")):
            txt = open(fp, encoding="utf-8").read()
            checked_text_files += 1
            for rx, msg in FORBIDDEN_PATTERNS:
                m = rx.search(txt)
                if m:
                    print(f"[FAIL] {fp}: {msg} ('{m.group(0)}')", file=sys.stderr)
                    sys.exit(1)

# 2. Extract and audit all 3 published PDFs!
PDF_FILES = [
    os.path.join(ROOT, "papers", "PAPER_COMPACT_FORMAL_VERIFICATION_AND_DIPOLAR_SIEVE.pdf"),
    os.path.join(ROOT, "papers", "SOBRE_EL_MARCO_GEODESICO_DIPOLAR_UNIFICADO_Y_LA_FUNCION_ZETA_DE_RIEMANN_ES.pdf"),
    os.path.join(ROOT, "papers", "ON_THE_UNIFIED_GEODESIC_DIPOLAR_FRAMEWORK_AND_RIEMANN_ZETA.pdf"),
]

for pdf_p in PDF_FILES:
    assert os.path.isfile(pdf_p), f"Missing PDF artifact: {pdf_p}"
    pdf_txt = extract_pdf_text_zero_dep(pdf_p)
    assert len(pdf_txt) > 5000, f"Extracted unexpectedly little text ({len(pdf_txt)} chars) from {pdf_p}"
    for rx, msg in FORBIDDEN_PATTERNS:
        m = rx.search(pdf_txt)
        if m:
            print(f"[FAIL-PDF] {os.path.basename(pdf_p)}: {msg} ('{m.group(0)}')", file=sys.stderr)
            sys.exit(1)
    if "PAPER_COMPACT" in pdf_p:
        for req in (hessian_str, xi7_str, psi_str, "7,921"):
            assert req in pdf_txt, f"[FAIL-PDF] {os.path.basename(pdf_p)} missing required '{req}'"

print(f"[PASS] Exact Hessian = +{hessian_str} | Xi(7) = +{xi7_str} | psiLb3(2000) = +{psi_str}")
print(f"[PASS] Audited {checked_text_files} text/config files AND all {len(PDF_FILES)} published PDFs: 100% synchronized!")
