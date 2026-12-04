# Verification & Reproducibility Protocol (`riemann-dipolar-geometry`)

This document provides the complete, deterministic verification protocol for human referees and automated formal-verification auditors inspecting the `riemann-dipolar-geometry` repository (`v4.36.0`).

---

## 1. Line-Count Methodology (`43,906` Raw Lines vs. `42,208` Non-Blank Lines)

To prevent any discrepancy across line-counting tools (`wc -l`, `cloc`, PowerShell `Get-Content`), the exact breakdown of Lean 4 source files in `lean_mathlib4_project/` is:

| File Scope | `.lean` Files | Raw Total Lines (`wc -l`) | Non-Blank Lines | Non-Blank, Non-`--` Comment Lines |
| :--- | :-: | ---: | ---: | ---: |
| **42 Mathlib4 Modules (`RiemannDipolar/*.lean`)** | `42` | **`43,906`** | **`42,208`** | `41,330` |
| **Root Aggregator + `#guard_msgs` Axiom Locks (`RiemannDipolar.lean`)** | `1` | `240` | `214` | `214` |
| **Zero-Dependency Standalone Core (`Standalone_Conditional_Reduction_And_Sieve_Core.lean`)** | `1` | `774` | `701` | `659` |
| **Repository Total (`lean_mathlib4_project/`)** | **`44`** | **`44,920`** | **`43,123`** | **`42,203`** |

*Note on Generated Certificate Arithmetic:* Approximately half of the raw line count (most notably `PhaseBarrierEulerDescentAndMultiPrimeWeil.lean` at `11,208` raw lines, `CliffordPhaseEulerDescentAndPrimeWeil.lean` at `3,564` lines, `WeilArchimedeanAndExplicitCorridor.lean` at `2,740` lines, and `CompactMomentWeilAndHopfBlochEulerDescent.lean` at `2,555` lines) consists of machine-checked rational interval enclosures (`norm_num` / `linarith` slab certificates) certifying continuous Weil positivity and zero-free strip rectangles over `ℚ` and `ℝ`.

---

## 2. Step-by-Step Formal Verification in Lean 4 (`lake build`)

### 2.1 Build All 42 Mathlib4 Modules + Standalone Proof Together
Both `RiemannDipolar` (all 42 Mathlib4 modules, including compile-time `#guard_msgs in #print axioms` locks on all 25 headline theorems) and `Standalone_Conditional_Reduction_And_Sieve_Core` (standalone zero-dependency core) are registered in `defaultTargets` inside `lean_mathlib4_project/lakefile.toml`:

```bash
cd lean_mathlib4_project
lake exe cache get
lake build
```
* **Expected Result:** `Build completed successfully` (`7,921` Lake jobs, exit code `0`, `0 sorry`, `0 custom axioms`).
* **Windows Temporary Directory Note:** On Windows machines with limited `C:` space, redirect `TMP` and `TEMP` before building:
  ```powershell
  $env:TMP = "E:\tmp"; $env:TEMP = "E:\tmp"; lake build
  ```

### 2.2 Direct Zero-Dependency Check of the Standalone Proof
`Standalone_Conditional_Reduction_And_Sieve_Core.lean` imports **zero** external libraries (not even Mathlib4) and can also be verified directly by the bare Lean 4 kernel in `< 2 seconds`:

```bash
cd lean_mathlib4_project
lean Standalone_Conditional_Reduction_And_Sieve_Core.lean
```
*(Note: Parts I–II and IV–XIV of `Standalone_Conditional_Reduction_And_Sieve_Core.lean` prove unconditional discrete arithmetic, Abel summation, self-adjoint eigenvalue reality, and algebraic `T² ⊂ S³` invariants; Part III proves the conditional implication `(SpectralBridge ∧ MonopolarOmegaDivergence) → β = 1/2`.)*

### 2.3 Automated Forbidden-Token & Axiom Footprint Audit
```bash
grep -En "^\s*(sorry|admit\b|axiom |native_decide)" lean_mathlib4_project/RiemannDipolar/*.lean lean_mathlib4_project/Standalone_Conditional_Reduction_And_Sieve_Core.lean
```
* **Expected Result:** Empty (`0` matches). Every headline theorem is additionally locked at compile time in `lean_mathlib4_project/RiemannDipolar.lean` via `#guard_msgs in #print axioms ...` to `[propext, Classical.choice, Quot.sound]`.

---

## 3. Complete Inventory of the 15 Python Scripts + 1 C99 Verifier (`16` Computational Scripts)

All Python scripts use **only the Python 3 standard library** (`decimal`, `fractions`, `math`, `tkinter` for the optional GUI) with **zero external `pip` dependencies**:

| # | Script / Source Path | Precision / Mode | What It Verifies & Generates |
| :-: | :--- | :---: | :--- |
| 1 | `verify_dipolar_sieve.py` | Exact `int` | 1-second verification of Stein's Binary GCD sieve, dipolar neutrality, Goldbach/Twin Prime classification, and the `N = 2..23` worked table (Module #42). |
| 2 | `scripts/verify_unified_solver.c` | IEEE-754 `double` (C99) | Fast C99 verification of discrete dipolar neutrality, hyperbolic basin decomposition, and coherent off-line monopolar growth (`gcc -O3 scripts/verify_unified_solver.c -lm -o verify_unified_solver && ./verify_unified_solver`). |
| 3 | `scripts/verify_unified_solver.py` | Python `float` / `int` | Pure-Python counterpart of `verify_unified_solver.c` checking Abel summation, von Mangoldt boundary jumps, and `T²` invariants (Modules #1–#4). |
| 4 | `scripts/verify_routes_ab_laboratory.py` | 65-digit `Decimal` | Evaluates the Riemann `Φ(u)` kernel, past–future `ξ(s)` integral, Pólya–Jensen moments, and low-order Hankel positivity (Modules #6–#7). |
| 5 | `scripts/verify_certificates_prolate_laguerre.py` | 65-digit `Decimal` | Shared Gauss–Legendre / `Φ(u)` quadrature core, `LDL^T` Cholesky pivot verifier, Connes–Consani prolate operator, and 2D Laguerre light-cone integral (Modules #8–#9). |
| 6 | `scripts/verify_weil_corridor_ab.py` | 65-digit `Decimal` | Continuous Weil–Archimedean positivity (`L ≤ 1/12`), initial strip rectangle `(0,1) × [-1/5, 1/5]`, and Schoenberg complete-monotonicity counterexample (Module #10). |
| 7 | `scripts/verify_arithmetic_weil_wide_corridor.py` | 65-digit `Decimal` + `Fraction` | Prime-shift norm bounds (`p = 2`), continuous arithmetic Weil (`L ≤ 1/8`), `I₀(1/2) = 1/4`, and rational slab bounds for `(0,1) × [-2, 2]` (Module #11). |
| 8 | `scripts/verify_universal_weil_herglotz.py` | 65-digit `Decimal` | Finite-codimension Weil coercivity for arbitrary `L > 0`, Herglotz–Pick matrix PSD, and remote off-line zero detection ratio `(σ²+δ²)/(σ²-δ²) > 1` (Module #12). |
| 9 | `scripts/verify_hermite_biehler_weil_pick.py` | 65-digit `Decimal` | Hermite–Biehler / Schur–Cayley homotopy `M_α`, causal wavelet Weil–Pick identity, and even/odd continuous Weil parity decoupling (`L ≤ 3/10`, `4/9`; Module #13). |
| 10 | `scripts/verify_universal_solver_pick_weil.py` | 65-digit `Decimal` | Bregman entropy convexity, Hopfield–Boltzmann Lyapunov descent without 2-cycles, and real-lifted Hermitian Pick matrices (Module #14). |
| 11 | `scripts/verify_route_ab_limit_barriers.py` | 65-digit `Decimal` | Finite-prime cutoff eventual negativity (`L ≥ L₀(N_max)`) and the smooth log-concave counterexample kernel `K_wall(u) = (5+2u²+u⁴)e^{-u²}` with off-line zero `z_*` (Module #15). |
| 12 | `scripts/verify_geodesic_euler_jacobi_pick.py` | 70-digit `Decimal` | Stereographic pullback isometry, exact `[∞ - ∞]` Weil–Chebyshev cancellation (`< 5e-70`), Jacobi `θ` modular identities (`< 3.4e-68`), and Euler `σ ≥ 15/2` positivity (Module #16). |
| 13 | `scripts/verify_compact_moment_hopf_bloch_descent.py` | 65-digit `Decimal` | Single-prime active (`p = 2`, `L ≤ 3/4`) continuous Weil positivity, Euler descent to `σ ≥ 7/2`, and Hopf–Bloch northern hemisphere winding (Module #17). |
| 14 | `scripts/verify_clifford_phase_descent_and_two_prime_weil.py` | 65-digit `Decimal` | Two-prime active (`p = 2, 3`, `L ≤ 6/5 > ln 3`) continuous Weil crossing, 3-4-1 harmonic law, and `{2,3,5,7}` Euler descent to `σ ≥ 2` (Module #18). |
| 15 | `scripts/verify_phase_barrier_outer_closure_and_all_horizon_weil.py` | 65-to-220-digit `Decimal` + `Fraction` | **Master finite-certificate verifier** for Modules #19–#21: 7-prime-power no-parity continuous Weil (`L ≤ 11/5 > ln 9`), 51-bin rational moment bounds for `(0,1) × [-4, 4]`, 15-prime mod-30 wheel Euler split (`σ ≥ 3/2`), `Re(s) ≥ 1` boundary audit, and 220-digit degree-642 convexity across `γ₁..γ₂₀`. |
| 16 | `scripts/generate_animations.py` & `scripts/interactive_clifford_torus_app.py` | Pure Python GUI / Media | Deterministic generator for the 5 HD `.gif`/`.mp4` figures (`generate_animations.py`) and interactive desktop 3D `T² ⊂ S³` explorer (`interactive_clifford_torus_app.py`). |
| 17 | `scripts/verify_manuscript_consistency.py` | Exact `Fraction` + AST Audit | **Automated `.lean` ↔ `.md`/`.tex` synchronization verifier:** recomputes the exact rational bounds from `Module #19` (`+0.00147744`, `+0.0356456`, `+5.60136` / `>= 5.56`) and fails with exit code `1` if any `.md`/`.tex` file drifts on arithmetic values, Lake job counts (`7,921`), or claim-classification wording. |

### Batch Execution of All Automated Verifiers (Headless)
```bash
python3 verify_dipolar_sieve.py
for s in scripts/verify_*.py; do
  echo "=== Running $s ==="
  python3 "$s"
done
```

---

## 4. How the Finite Rational Certificates Are Constructed & Audited in Lean 4

Unlike external numerical assertions imported as `axiom`s or `native_decide` black boxes, **every finite analytical enclosure in Modules #10, #11, and #17–#20 is proved inside Lean 4 from Mathlib4's real analysis lemmas** (`Real.pi_gt_d2`, Taylor bounds for `exp`/`log`/`cos`/`arctan`, and monotone Riemann-sum slab inequalities):

1. **Zero-Free Strip Rectangle `(0, 1) × [-4, 4]` (`Module #19`):**
   - Because `Φ(u)` is proved strictly positive and antitone on `[1/50, ∞)` (`Module #11`), partitioning `[0, 7/2]` into **51 rational slabs** yields rigorous rational lower/upper bounds in `ℚ` on the moments $I_{2k}(\sigma) = \int_0^\infty u^{2k}\Phi(u)\cosh(\sigma u)\,du$:
     $$I_0(0) \ge \frac{238}{1000}, \quad \frac{109}{10000} \le I_2(0) \le \frac{122}{10000}, \quad I_4(0) \ge \frac{137}{100000}, \quad I_6(0) \le \frac{357}{1000000}, \quad I_4(\tfrac{1}{2}) \le \frac{168}{100000}.$$
   - Substituting these certified rational bounds into the alternating-cosine lower envelope of $\partial_\sigma^2 |\xi(1/2 + \sigma + i\gamma)|^2$ proves strictly positive transverse Hessian gap $\ge \frac{8 \cdot 238 \cdot 109}{10^7} - 64\bigl(\tfrac{1}{4}\cdot\frac{168}{10^5} - (\frac{109}{10^4})^2\bigr) = +0.00147744 > 0$ across $(\sigma, \gamma) \in (0, 1/2) \times [-4, 4]$, and $\Xi(\gamma) \ge 2\cdot 0.0178228 = +0.0356456 > 0$ on $[-7, 7]$, ruling out all zeros in `(0, 1) × [-4, 4]`.
2. **Seven-Prime-Power Continuous Weil Positivity (`L ≤ 11/5 > ln 9`, `Module #19`):**
   - At horizon $L = \frac{11}{5} = 2.20 > \ln 9 \approx 2.19722$, all seven prime powers $\{2, 3, 4, 5, 7, 8, 9\}$ lie strictly inside the support $(-L, L)$.
   - Using the disjoint-strip prime-shift operator norm bound (`fac = 1` if $\ln n \ge L/2$, `fac = 2` if $\ln n < L/2$), the total prime operator norm is bounded over `ℚ`/`ℝ` by $B_{\mathrm{prime}} \le 4.67$ and the polar term by $B_{\mathrm{pole}} = 2(\sinh(L/2) - L/2) \le 0.48$.
   - Combining the certified 3-pole digamma lower envelope $\psi_{\mathrm{lb},3}(2000) \approx +5.60136 \ge \frac{556}{100} = 5.56$ (`hpsi2000` in Lean, yielding certified margin $5.56 - 4.67 - 0.48 - 0.01 = +0.40 \ge \frac{1}{10}$) at Fourier cutoff $T = 2000$ with the Stirling-exponential Taylor remainder (`m = 3325`, `(100n/272)^n ≤ n!`, tail penalty $< 1.1\times 10^{-594}$) certifies $W_{\mathrm{total}}(L, g) \ge \frac{1}{10}\|g\|_{L^2}^2$ for all $g \in L^2$ without discretization or parity assumptions (`verify_phase_barrier_outer_closure_and_all_horizon_weil.py`, Part 1A).

---

## 5. Companion Benchmark Protocol (C++17 / SIMD / GPU Series)
For hardware/compiler disclosure and reproduction of the C++17 benchmarks in companion repositories (`dipolar-geometry`, `dipolar-coquaternion-geometry`, `dipolar-octonion-geometry`), see [`BENCHMARK_PROTOCOL.md`](https://github.com/airoman/dipolar-geometry/blob/main/docs/BENCHMARK_PROTOCOL.md).
