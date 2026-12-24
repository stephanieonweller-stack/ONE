# Lean 4 Check of the Shared ONE Spine (*ONE ~ Millennium*, doi:10.5281/zenodo.25580159)

- **Toolchain:** `leanprover/lean4:v4.26.0` with Mathlib `v4.26.0` (precompiled cache via `lake exe cache get`).
- **Build:** `lake build` exit code 0 across all 10 modules in `OneMillennium/`.
- **Integrity:** ZERO `sorry`, ZERO `native_decide`, ZERO custom axioms. Every theorem in `axiom_audit.txt` depends solely on a subset of `{propext, Classical.choice, Quot.sound}`.

## Modules & Verified Results

1. `OneMillennium/TriuneCodon.lean` — Triune Codon equilibrium (`‖vᵢ‖ = r₀`, `v₁ + v₂ + v₃ = 0`, 120° pairwise angles, pairwise circle intersections `Cᵢ ∩ Cⱼ = {Y₀, Y₀ - v_k}`, triple intersection `C₁ ∩ C₂ ∩ C₃ = {Y₀}`).
2. `OneMillennium/Coupling.lean` — Harmonic coupling `γ* = 3φ/(3+φ) = 3(1+3√5)/22` and decimal enclosure `1.051118718068 < γ* < 1.051118718069`, stage capacities `P₁ = 13, P₂ = 38`, persistent `+1` (`e^{2πi} = 1`), first-turn contact coordinate, inherited contact (under `φ₅ = 0`).
3. `OneMillennium/Catenoid.lean` — Centered contact catenoid charge `G_comp = |M|² > 0` (algebraic and differentiable forms), catenoid meridian derivative, waist speed and radius `|r|`.
4. `OneMillennium/U16Walsh.lean` — `U(16) = (ℤ/16ℤ)×` representation, 8 Dirichlet characters, orthonormality, Parseval identity, Sylvester Walsh–Hadamard unitarity `W₈ᵀ W₈ = 8 I₈`, and real-character characterization on `{1, 9}`.
5. `OneMillennium/Mellin.lean` — Three-scale Mellin kernel `H(s) = (1 - 2·2^s + 3^s)/(s(s-1))`: strict concavity inequality `1 + 3^σ < 2·2^σ` on `(0,1)`, nonvanishing `H(s) ≠ 0`, and `‖H(s)‖ > 0` throughout `0 < Re(s) < 1`.
6. `OneMillennium/PrimeSpine.lean` — Exact quadratic form `⟨u, G_N u⟩ = ∑ b_k²` and finite Green-inverse identity `T(By) = y`.
7. `OneMillennium/MinimalThroat.lean` — Minimal-throat operator `Z_{n,a}`: quadratic-form spectral floor, exact determinant law and lower bound, curvature excess `a⁻² - (ℓ² + a²)⁻¹ = ℓ²/(a²(ℓ² + a²)) > 0`, `log det` strict monotonicity, plus Rayleigh minimum eigenvalue `lambdaMin`, `lambdaMin_ge_floor`, and strict monotonicity `lambdaMin_strict_mono` as `a ↓ 0`.
8. `OneMillennium/GramFloor.lean` — Prime gaps (`p_{k+1} - p_k ≥ 2`, `p_{k+1} - p_{k-1} ≥ 4` for `k ≥ 2`), analytic tail lower bound (`ym:eq:tail-bound`), boundary-corrected head expansion, completing-the-square LDLᵀ pivot positivity, and master uniform floor theorem `gramQuad_floor_all_N` for **all** `N : ℕ`.
9. `OneMillennium/GramFloorCert.lean` — Soundness of computable kernel checkers `checkPrimesFrom` and `checkPivots`, plus matrix bridge `primeGramMatrix N` with `qf_primeGramMatrix`.
10. `OneMillennium/GramFloorVerified.lean` — Kernel-checked (`decide`) uniform Gram floor certificates for **all** `N : ℕ`:
    - `primeGramMatrix_floor_27_4`: `G_N ⪰ (27/4) I = 6.75 I` (9 primes through 29).
    - `primeGramMatrix_floor_6792337`: `G_N ⪰ (6792337/1000000) I = 6.792337 I` (200 primes through 1229, within `8.52 × 10⁻⁷` of Theorem YM.2's `6.7923378519`).
    - `primeSpine_lambdaMin_ge_floor` and `primeSpine_lambdaMin_strict_mono`: Minimal-Throat floor and strict throat-pinch monotonicity for `primeGramMatrix n` with **no** external `G ⪰ c I` hypothesis.
