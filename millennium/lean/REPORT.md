# Lean 4 Check of *ONE ~ Millennium* (doi:10.5281/zenodo.25580159)

- **Toolchain:** `leanprover/lean4:v4.26.0` with Mathlib `v4.26.0` (precompiled cache via `lake exe cache get`).
- **Build:** `lake build` exit code 0 across all **16 modules** in `OneMillennium/`.
- **Integrity:** ZERO `sorry`, ZERO `native_decide`, ZERO custom axioms. All **756** audited theorem entries in `axiom_audit.txt` depend solely on a subset of `{propext, Classical.choice, Quot.sound}`.

## Modules & Verified Results

### Shared Spine (10 Modules)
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

### Chapter Modules (4 Modules)
11. `OneMillennium/RiemannHypothesis.lean` — Chapter 1 remaining theorems (20 named theorems):
    - **Three-scale `(1, -4, 3)` cancellation (`rh:thm:three-scale`):** `three_scale_row_unique`, `M_zero`, `M_one`, `three_scale_real_ineq`, `M_ne_zero`, `norm_M_pos`.
    - **Nested-disk telescope (`rh:thm:telescope`):** `nested_disks`, `originDist_mono`, `originDist_nonneg`, `telescope_step_nonneg`, `charge_telescope_finite`, `originDist_le_norm_of_mem`, `simplicity_iff_exists_pos_cut`.
    - **Matched complex transport (`rh:thm:transport`):** `matched_transport_isometry`.
    - **Continuous centered-contact ray (`rh:thm:centered-ray-lift` (i)):** `primeSummand_eq_min_left`, `primeSummand_eq_min_right`, `concaveOn_min_zero_affine`, `primeSummand_concaveOn`, `centeredRay_concaveOn`, `centeredRay_min_at_endpoints`, `centeredRay_pos_of_endpoints_pos`.
    - **Conditional RH Bridge (`rh_conditional_bridge`):** combines `Mellin.norm_H_pos`, `norm_M_pos`, and `primeSpine_lambdaMin_ge_floor` (at `c = 6.792337`) with two explicitly named open hypotheses: `hRayPos` and `hLandauBridge`.

12. `OneMillennium/BSD.lean` — Chapter 2 Birch and Swinnerton-Dyer theorems (36 named theorems):
    - **Reference curve `234446a1` & local Hecke inverse:** `conductor_234446a1`, `generators_on_234446a1` (verifying `(4,3), (5,-2), (6,-1), (8,7)` on `y² + xy = x³ - x² - 79x + 289`), `hecke_local_inverse` (`S_p T_p = I` at all degrees).
    - **Central Taylor reserve & packet readback (`bsd:thm:packet`):** `even_step_tail_bound`, `rouche_dominance_on_circle`, `packet_certificate_234446a1` (exact rational certification at `ρ = 4 · 10⁻⁹`).
    - **67-sector subspace lattice (`bsd:thm:67-sector`):** `sector_lattice_card_67`, `mobiusF2_values` (`1, -1, +2, -8, +64`), `sectorProj_comp`, `sectorProj_idem_comm`, `first_full_detection_234446a1` (`m₄ = 17 · 29 = 493`, `K₁₇ ∩ K₂₉ = {0}`).
    - **Canonical Néron–Tate height enclosure (`bsd:thm:height-enclosure`):** `G0_234446a1_upper_bound` (exact rational LDLᵀ sum-of-squares proof of `(501/500) G₀ ≺ (10/9) I₄`) and `dual_height_form_lower` (`Q_E*(ξ) ≥ (1/lmax) ‖ξ‖²`).
    - **Binary point-class spectrum & matrix `B_{ij}` (`bsd:thm:binary-B`):** `binChar_shift`, `dirDiff_binChar`, `dirDiff_classMean`, `dirDiff2_classMean`, `binChar_zero`, `interactionB_eq`, `interactionB_pos_def` (`B ⪰ δ I₄`), `classMean_unique_strict_min`, `four_way_contrast_eq` (`Δ₀Δ₁Δ₂Δ₃ m(0) = 16 c₁₅`).
    - **Eight-channel octoprime–point decomposition on `U(16) × F₂⁴` (`bsd:thm:octoprime`):** `binChar_orthogonality`, `octoprime_fourier_inversion` (reusing `U16.orthogonality`), `octoprime_mode_readback`.
    - **Centered-contact elliptic ray envelope & DNA lift (`bsd:thm:centered-contact-lift`):** `tentKernel_nonneg`, `ellipticRayEnv_ge_two_centeredRay` (Hasse dominance `D_E^{env} ≥ 2 D`), `ellipticRayEnv_concaveOn` (reusing `RiemannHypothesis.primeSummand_concaveOn`), `ellipticRayEnv_pos_of_endpoints`, `dna_relative_lift_preserves_top`.
    - **Native minimal-throat & prime-spine BSD (`bsd:thm:throat-prime-spine`):** `regulatorOp_qf_floor`, `regulatorOp_lambdaMin_ge_floor` (built directly on `primeGramMatrix_floor_6792337`), `regulatorOp_det_law`, `regulatorOp_det_strict_mono`.
    - **Conditional BSD Bridge (`bsd_conditional_bridge`):** isolates four explicit open hypotheses: `hModularityContinuation`, `hShaFinite`, `hGlobalEllipticRayPos`, and `hRankBridge`.

13. `OneMillennium/Hodge.lean` — Chapter 3 Hodge Conjecture theorems (37 named theorems):
    - **Persistent identity fiber & 2-centered address laws (§3.1):** `persistent_identity_fiber`, `prime_address_telescope`, `integer_address_telescope`.
    - **Integer-wide locking ledger & Lyapunov law (§3.2):** `lockCap_identities` (`S_n^ℤ = 2n² + 2n + 1`, `S_2^ℤ = 13`, step `+4(n+1)`, coprimality), `intStep_ratio_mem_Ioo`, `equilPhase_mem_Ioo`, `lyapunovV_laws`, `lyapunovV_at_equil`.
    - **Cumulative Matthews threshold genealogy (§3.2):** `lockPoly_step`, `extremal_primitive_demand`, `saddle_barrier_margin_pos`, `artanh_le_two_mul`, `rapidity_summable`.
    - **Diagonal-balance selection & Hankel–Vandermonde self-reconstruction (§3.3):** `diagonal_balance_iff`, `diagonal_balance_odd_empty`, `hankel_factorization`, `hankel_det`, `hankel_det_ne_zero`, `receipt_moments_injective`, `moment_order_K_recurrence`.
    - **Nested product carriers & prime-2 native Hodge surjectivity (§3.4):** `intersection_disjoint_iff_eq`, `carrierPair_eq_kronecker`, `native_hodge_surjectivity` (`NatCl ∘ Alg = id`), `carrier_extension_preserves_pair`, `pascal_continuation`.
    - **Pascal origin-recentering cocycle & faithful correspondence algebra (§3.5):** `pascalMat_det_one`, `pascalMat_mul` (`P(a) P(b) = P(a+b)`), `correspondence_algebra_faithful`.
    - **Four-way equivalence & exact cycle extraction (§3.6):** `four_way_hodge_equivalence`, `exact_cycle_extraction`.
    - **Triune Codon & minimal-throat prime-spine Hodge positivity (§3.7):** `triune_orthogonal_splitting`, `triune_codon_zero_sum_components` (reusing `Triune.sum_zero`), `primeRecipAbscissa_injective` (unique prime factorization), `throatHodgeEnergy_floor` (built directly on `primeGramMatrix_floor_6792337`), `throatHodgeFloor_strict_anti`, `throatL2Norm_pos`.
    - **Conditional Hodge Bridge (`hodge_conditional_bridge`):** isolates the single explicit global algebraic-geometry hypothesis `hTargetAlgebraicCorrespondence` (existence of an algebraic correspondence `Γ_R` realizing `Θ_R`, equivalently target basis cycles `Z_S ∈ CH^p(X)_ℚ`).

14. `OneMillennium/YangMills.lean` — Chapter 4 remaining theorems (14 named theorems):
    - **Electric & one-face Jacobi spectrum (`ym:prop:electric-oneface`):** `kappa_pos`, `square_ladder_electric_gap`, `one_face_schur_pos`, `one_face_gap_gt_electric`.
    - **Matthews-weighted resistances & tail bound (`ym:thm:matthews-gap`):** `resistance_R_fixed_point` (`R_∞ = √3 - 1`), `resistance_r_fixed_point` (`r_∞ = φ`), `matthews_tail_sum_le`, `matthews_tail_bound`.
    - **Non-lattice Poincaré constant (`ym:thm:nonlattice-gap`):** `poincareB_pos`, `nonlattice_gap_pos`.
    - **Non-consuming prime-spine coupled quantum gap (`ym:thm:infinite-gram-quantum`):** `primeSpine_dirichlet_floor_all_N` and `primeSpine_coupled_gap_all_N` proving `((6792337/1000000)/B) · Var ≤ E_N[u]` for **all** `N : ℕ` and fiber dimensions `d : ℕ` with zero admission loss, built directly on `primeGramMatrix_floor_6792337`.
    - **Three-axis commutator bound (`ym:thm:throat-prime-spine`):** `three_axis_commutator_bound` (`Q_3 ≤ (1/3) C_ad ‖X‖⁴`).
    - **Continuum clustering preservation & conditional bridge (`ym:thm:os-continuum-pres` & Epilogue):** `clustering_preserved_in_limit` (unconditional) and `ym_continuum_mass_gap_bridge` isolating `hContinuumScalingLimit` and `hOSReconstruction`.

15. `OneMillennium/NavierStokes.lean` (**Chapter 5 — Navier–Stokes Existence and Smoothness**, 47 named theorems / 90 audited entries):
    - **Unimodular prime-address reindexing & sharp dissipation (§5.2, Master 17.1–17.3, 17.11):** `det_BfInt`, `BfInt_mul_inv`, `BfIntInv_mul`, `GfInt_eq_transpose_mul`, `det_GfInt`, `Bf_mul_BfInv`, `BfInv_mul_Bf`, `Gf_eq_transpose_mul`, `Gf_mul_GfInv`, `GfInv_mul_Gf`, `Gf_symm`, `GfInv_symm`, `quadGfInt_eq_norm_sq`, `quadGfInt_ge_one`, `quadGfInt_attained` (at `(5, -3, 0)`), `quadGf_eq_norm_sq`, `quadGf_pos`, `lerayProj_div_free`, `lerayProj_idem`, `lerayProj_self_adj_GfInv`, `gronwall_exp_decay`, `sharp_lattice_dissipation_rate`.
    - **Native phase lock & one-mode Beltrami helical flow (§5.3, Master 17.4):** `phase_lock_cross_ratio_ode` (`a'(τ) = -λ a(τ)`), `beltramiPol_unit`, `beltramiPol_orth_wavevec`, `beltramiWave_norm_sq` (`|U_{p:q}|² = 1`), `beltramiWave_curl_eigen` (`∇×U_{p:q} = -|k| U_{p:q}`), `beltrami_energy_decay`.
    - **Two-wave address generation (§5.4, Master 17.5):** `two_wave_cross_dots`, `two_wave_coeff_pos` (`1/√13 - 1/√34 > 0`), `two_wave_vertical_advection`, `two_wave_new_addresses` (`(2,3,0)+(3,5,0)=(5,8,0)`, `(3,5,0)-(2,3,0)=(1,2,0)`).
    - **Cubic signed vortex-stretching witness (§5.4, Master 17.6–17.7):** `witness_div_free`, `witness_norm_coefficients` (`15, 71`), `witness_stretching_integrand`, `witness_stretching_trig_mean` (torus mean `3/2`), `no_uniform_enstrophy_barrier` (no data-independent `C_ν`).
    - **Cumulative axial capture, small-data envelope & 2.5D/3D enstrophy (§5.5, Master 17.8–17.10, 17.12, Theorems 5.8–5.9):** `axial_capture_gronwall`, `axial_capture_exp_cor`, `small_data_integrated_axial_envelope` (`E_⊥(t) ≤ e² E_⊥(0) e^{-2at}` and `≤ E_⊥(0) e^{-at}`), `ladyzhenskaya_25d_young`, `perturbation_3d_barrier_pos`.
    - **Native Throat & Prime-Spine global smoothness & conditional bridge (§5.5, Theorem 5.10):** `throat_sphere_laplacian_floor`, `throat_prime_spine_dissipation_floor` (directly from `primeGramMatrix_floor_6792337`), `throat_dissipation_rate_strict_mono`, `throat_enstrophy_global_decay`, and `ns_conditional_bridge` isolating `hGlobalLargeData3DRegularity`.
16. `OneMillennium/PvsNP.lean` (**Chapter 6 — P versus NP**, 43 named theorems / 137 audited entries):
    - **Prime excess receipt, anchored isolation & fused-codon transfer (§6.1, Theorem 6.2):** `receipt_factorization` (`V(y) = Q R_c(y)²`), `excess_zero_iff`, `three_distinct_primes_bounds`, `excess_carry_ge_30_and_38` (`R_c ≥ 30`, `B_c ≥ 38`), `Hk_isolation_bounds`, `fused_codon_critical_transfer`.
    - **Parsimonious permanent reduction & balanced-cut rank (§6.2, Theorems 6.3–6.4):** `exactCover_unique_col` and `permanent_bijection_exact_covers` (`ExactCover M ≃ {σ ∈ S_r // ∀ i, M i (σ i) = true}`), `cut_rank_quadratic_step`, `cut_rank_sum_sq`, `balanced_cut_rank_lower_bound` (`λ ≥ 2(√2 - 1) r - 1`).
    - **Quadratic carry, Gauss-sum projector, dual-affine & symplectic (§6.3, Theorems 6.6–6.8, 6.15(2)):** `degree_three_carry_eq_mul` (`c_i = u₁ u₂`), `gauss_sum_pair_elimination`, `gauss_sum_character_indicator`, `walsh_two_value_expansion`, `sympForm_alternating`, `sympForm_nondegenerate`, `symplectic_isotropic_codim_ge` (`dim V ≤ M` and codimension `b ≥ M`).
    - **Projective weight-mean group (§6.4, Theorem 6.10):** `wm_group_laws`.
    - **Two-stage contact-ratio separation & marginal witness (§6.5, Theorems 6.11–6.12):** `contact_ratio_separation_yes` (`J_k ≥ 4/5`, `h₁/h₀ ≥ 1/5 > 1/6`), `contact_ratio_separation_no` (`J_k ≤ 1/30`, `h₁/h₀ ≤ 2/15 < 1/6`), `marginal_witness_mass_bound` (`2^m / 30^(m+1) < (1/3)^m`).
    - **Tripartite obstruction, matching-tree bound & cyclic hitting set (§6.6, Theorems 6.13–6.14):** `matching_tree_node_bound` (`2 ∑_{i≤s} 3^i = 3^(s+1) - 1`), `tripMem_iff`, `tripExactCoverBool_false`, `tripartite_no_exact_cover` (kernel-verified `C = 0`), `tripartite_pair_projections_match`, `tripartite_parity_nonempty`, `cyclic_hitting_set_ge`, `cyclic_hitting_set_attained`.
    - **Native Fused-Codon & Throat Prime-Spine spectral isolation & conditional bridge (§6.6, Theorem 6.15):** `prime_spine_carry_spectral_gap` (directly from `primeGramMatrix_floor_6792337`), `partition_function_exact_cover_floor` (`⌊Z_G(β)⌋ = C`), `throat_carry_energy_gap` (`Δ_PNP(a) = 3 · 6.792337 / (L₀² + a²)`), `throat_pnp_gap_strict_mono`, and `pvsnp_conditional_bridge` (linking `Triune.sum_zero`, `tripartite_no_exact_cover`, and `throat_carry_energy_gap`, while isolating `hUniformLowerBoundTransfer`).

## Status
All 10 shared-spine modules and all **6 Millennium chapters** (Riemann Hypothesis, BSD, Hodge, Yang–Mills, Navier–Stokes, P versus NP) are formalized and verified under Lean 4.26.0 + Mathlib v4.26.0 with **16 modules**, **756 audited theorem entries**, zero `sorry`, zero `native_decide`, and only standard axioms `{propext, Classical.choice, Quot.sound}`.
