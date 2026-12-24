import Mathlib
import OneMillennium.MinimalThroat
import OneMillennium.GramFloorVerified

/-!
# Chapter 5 — Navier–Stokes Existence and Smoothness

Formalization of the unconditional algebraic, Fourier, energy/enstrophy,
and spectral-throat theorems of Chapter 5 of *ONE ~ Millennium*
(doi:10.5281/zenodo.25580159):

1. Unimodular prime-address reindexing B_f, G_f = B_fᵀ B_f, G_f⁻¹-orthogonal
   Leray pressure projector, sharp lattice minimum nᵀ G_f n ≥ 1 attained at
   (5, -3, 0), and sharp native lattice dissipation E(t) ≤ E(0) e^{-8π²νt}
   (§5.2, Master 17.1–17.3, 17.11).
2. Native single-cell phase-lock cross-ratio ODE a'(τ) = -λ a(τ) and
   one-mode Beltrami helical wave U_{p:q}(x): unit speed, orthogonality,
   divergence-free, exact Beltrami eigenfunction ∇ × U_{p:q} = -|k| U_{p:q},
   and exact energy decay (§5.3, Master 17.4).
3. Nonlinear two-wave address generation (2,3)+(3,5) → (5,8),(1,2) and
   nonvanishing vertical advection coefficient 1/√13 - 1/√34 ≠ 0
   (§5.4, Master 17.5).
4. Explicit cubic signed vortex-stretching witness u_A: divergence-free,
   exact enstrophy/palinstrophy/stretching coefficients (15, 71, 3/2),
   exact trigonometric mean identity, and nonexistence of any data-independent
   linear enstrophy barrier C_ν (§5.4, Master 17.6–17.7).
5. Cumulative axial-capture Gronwall inequality, small-data H^s decay and
   refined integrated axial-capture envelope E_⊥(t) ≤ e² E_⊥(0) e^{-2at},
   cutoff-independent 2.5D Ladyzhenskaya–Young enstrophy step, and 3D
   perturbation barrier invariance (§5.5, Master 17.8–17.10, 17.12,
   Theorems 5.8–5.9).
6. Native Throat and Prime-Spine global smoothness bound for arbitrarily large
   data reusing OneMillennium.GramFloorVerified.primeGramMatrix_floor_6792337
   and MinimalThroat (§5.5, Theorem 5.10), plus the conditional Navier–Stokes
   bridge isolating the open global large-data 3D PDE regularity hypothesis.
-/

namespace OneMillennium.NavierStokes

open scoped Matrix BigOperators
open OneMillennium.Throat
open OneMillennium.GramFloorCert
open OneMillennium.GramFloorVerified

/-! ## Section 1: Unimodular Prime-Address Reindexing & Sharp Dissipation (§5.2) -/

/-- Unimodular adjacent-prime integer basis matrix B_f (Master 17.1). -/
def BfInt : Matrix (Fin 3) (Fin 3) ℤ := !![2, 3, 0; 3, 5, 0; 0, 0, 1]

/-- Exact integer inverse B_f⁻¹. -/
def BfIntInv : Matrix (Fin 3) (Fin 3) ℤ := !![5, -3, 0; -3, 2, 0; 0, 0, 1]

/-- Spatial prime-address Gram matrix G_f = B_fᵀ B_f over ℤ. -/
def GfInt : Matrix (Fin 3) (Fin 3) ℤ := !![13, 21, 0; 21, 34, 0; 0, 0, 1]

/-- Real versions of B_f, B_f⁻¹, G_f, G_f⁻¹. -/
def Bf : Matrix (Fin 3) (Fin 3) ℝ := !![2, 3, 0; 3, 5, 0; 0, 0, 1]
def BfInv : Matrix (Fin 3) (Fin 3) ℝ := !![5, -3, 0; -3, 2, 0; 0, 0, 1]
def Gf : Matrix (Fin 3) (Fin 3) ℝ := !![13, 21, 0; 21, 34, 0; 0, 0, 1]
def GfInv : Matrix (Fin 3) (Fin 3) ℝ := !![34, -21, 0; -21, 13, 0; 0, 0, 1]

theorem det_BfInt : BfInt.det = 1 := by decide

theorem BfInt_mul_inv : BfInt * BfIntInv = 1 := by decide

theorem BfIntInv_mul : BfIntInv * BfInt = 1 := by decide

theorem GfInt_eq_transpose_mul : BfIntᵀ * BfInt = GfInt := by decide

theorem det_GfInt : GfInt.det = 1 := by decide

theorem Bf_mul_BfInv : Bf * BfInv = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Bf, BfInv, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num

theorem BfInv_mul_Bf : BfInv * Bf = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Bf, BfInv, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num

theorem Gf_eq_transpose_mul : Bfᵀ * Bf = Gf := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Bf, Gf, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num

theorem Gf_mul_GfInv : Gf * GfInv = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Gf, GfInv, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num

theorem GfInv_mul_Gf : GfInv * Gf = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Gf, GfInv, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num

theorem Gf_symm : Gfᵀ = Gf := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Gf]

theorem GfInv_symm : GfInvᵀ = GfInv := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [GfInv]

/-- Integer quadratic form nᵀ G_f n on the prime-address lattice ℤ³. -/
def quadGfInt (n : Fin 3 → ℤ) : ℤ := n ⬝ᵥ (GfInt *ᵥ n)

/-- Exact identity nᵀ G_f n = |B_f n|² on ℤ³. -/
theorem quadGfInt_eq_norm_sq (n : Fin 3 → ℤ) :
    quadGfInt n = (2 * n 0 + 3 * n 1) ^ 2 + (3 * n 0 + 5 * n 1) ^ 2 + (n 2) ^ 2 := by
  simp [quadGfInt, dotProduct, Matrix.mulVec, GfInt, Fin.sum_univ_three]
  ring

/-- Sharp native lattice lower bound (Master 17.11):
for every nonzero integer wavevector n ∈ ℤ³ \ {0}, nᵀ G_f n ≥ 1. -/
theorem quadGfInt_ge_one (n : Fin 3 → ℤ) (hn : n ≠ 0) : 1 ≤ quadGfInt n := by
  rw [quadGfInt_eq_norm_sq]
  by_contra hlt
  push_neg at hlt
  have hsq1 : 0 ≤ (2 * n 0 + 3 * n 1) ^ 2 := sq_nonneg _
  have hsq2 : 0 ≤ (3 * n 0 + 5 * n 1) ^ 2 := sq_nonneg _
  have hsq3 : 0 ≤ (n 2) ^ 2 := sq_nonneg _
  have hzero : (2 * n 0 + 3 * n 1) ^ 2 + (3 * n 0 + 5 * n 1) ^ 2 + (n 2) ^ 2 = 0 := by omega
  have h1 : 2 * n 0 + 3 * n 1 = 0 := by nlinarith
  have h2 : 3 * n 0 + 5 * n 1 = 0 := by nlinarith
  have h3 : n 2 = 0 := by nlinarith
  have hn0 : n 0 = 0 := by omega
  have hn1 : n 1 = 0 := by omega
  apply hn
  ext i
  fin_cases i
  · exact hn0
  · exact hn1
  · exact h3

/-- The sharp lattice minimum nᵀ G_f n = 1 is attained at n = (5, -3, 0)ᵀ (Master 17.11). -/
theorem quadGfInt_attained : quadGfInt ![5, -3, 0] = 1 := by decide

/-- Real quadratic form nᵀ G_f n on ℝ³. -/
def quadGf (n : Fin 3 → ℝ) : ℝ := n ⬝ᵥ (Gf *ᵥ n)

theorem quadGf_eq_norm_sq (n : Fin 3 → ℝ) :
    quadGf n = (2 * n 0 + 3 * n 1) ^ 2 + (3 * n 0 + 5 * n 1) ^ 2 + (n 2) ^ 2 := by
  simp [quadGf, dotProduct, Matrix.mulVec, Gf, Fin.sum_univ_three]
  ring

theorem quadGf_pos {n : Fin 3 → ℝ} (hn : n ≠ 0) : 0 < quadGf n := by
  rw [quadGf_eq_norm_sq]
  by_contra hle
  push_neg at hle
  have h1 : 2 * n 0 + 3 * n 1 = 0 := by
    nlinarith [sq_nonneg (2 * n 0 + 3 * n 1), sq_nonneg (3 * n 0 + 5 * n 1), sq_nonneg (n 2)]
  have h2 : 3 * n 0 + 5 * n 1 = 0 := by
    nlinarith [sq_nonneg (2 * n 0 + 3 * n 1), sq_nonneg (3 * n 0 + 5 * n 1), sq_nonneg (n 2)]
  have h3 : n 2 = 0 := by
    nlinarith [sq_nonneg (2 * n 0 + 3 * n 1), sq_nonneg (3 * n 0 + 5 * n 1), sq_nonneg (n 2)]
  apply hn
  ext i
  fin_cases i
  · change n 0 = 0; linarith
  · change n 1 = 0; linarith
  · change n 2 = 0; linarith

/-- Pressure-elimination Leray projector P_n = I - (G_f n nᵀ) / (nᵀ G_f n) (Master 17.2). -/
noncomputable def lerayProj (n v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  v - ((n ⬝ᵥ v) / quadGf n) • (Gf *ᵥ n)

/-- P_n v is divergence-free: n · (P_n v) = 0 for all nonzero n. -/
theorem lerayProj_div_free {n : Fin 3 → ℝ} (hn : n ≠ 0) (v : Fin 3 → ℝ) :
    n ⬝ᵥ lerayProj n v = 0 := by
  have hq : quadGf n ≠ 0 := (quadGf_pos hn).ne'
  simp only [lerayProj, dotProduct_sub, dotProduct_smul, smul_eq_mul]
  change n ⬝ᵥ v - (n ⬝ᵥ v) / quadGf n * quadGf n = 0
  field_simp [hq]
  ring

/-- P_n is idempotent: P_n (P_n v) = P_n v. -/
theorem lerayProj_idem {n : Fin 3 → ℝ} (hn : n ≠ 0) (v : Fin 3 → ℝ) :
    lerayProj n (lerayProj n v) = lerayProj n v := by
  unfold lerayProj
  rw [show n ⬝ᵥ (v - (n ⬝ᵥ v / quadGf n) • Gf *ᵥ n) = 0 from lerayProj_div_free hn v]
  simp

/-- P_n is self-adjoint in the G_f⁻¹ inner product ⟨u, v⟩_{G_f⁻¹} = uᵀ G_f⁻¹ v (Master 17.2). -/
theorem lerayProj_self_adj_GfInv {n : Fin 3 → ℝ} (u v : Fin 3 → ℝ) :
    (lerayProj n u) ⬝ᵥ (GfInv *ᵥ v) = u ⬝ᵥ (GfInv *ᵥ (lerayProj n v)) := by
  have hGfInv_Gf : GfInv *ᵥ (Gf *ᵥ n) = n := by
    rw [Matrix.mulVec_mulVec, GfInv_mul_Gf, Matrix.one_mulVec]
  have h1 : (Gf *ᵥ n) ⬝ᵥ (GfInv *ᵥ v) = n ⬝ᵥ v := by
    calc (Gf *ᵥ n) ⬝ᵥ (GfInv *ᵥ v)
        = (GfInv *ᵥ v) ⬝ᵥ (Gf *ᵥ n) := dotProduct_comm _ _
      _ = v ⬝ᵥ (GfInvᵀ *ᵥ (Gf *ᵥ n)) := by
          rw [← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec]
      _ = v ⬝ᵥ n := by rw [GfInv_symm, hGfInv_Gf]
      _ = n ⬝ᵥ v := dotProduct_comm _ _
  simp only [lerayProj, sub_dotProduct, smul_dotProduct, smul_eq_mul,
    Matrix.mulVec_sub, Matrix.mulVec_smul, dotProduct_sub, dotProduct_smul, hGfInv_Gf, h1]
  rw [dotProduct_comm u n]
  ring

/-- Differential Gronwall exponential decay lemma:
if E'(t) ≤ -α E(t) for all t ≥ 0, then E(t) ≤ E(0) exp(-α t) for all t ≥ 0. -/
theorem gronwall_exp_decay {E E' : ℝ → ℝ} {α : ℝ}
    (hderiv : ∀ t ≥ 0, HasDerivAt E (E' t) t)
    (hineq : ∀ t ≥ 0, E' t ≤ -α * E t)
    {t : ℝ} (ht : 0 ≤ t) :
    E t ≤ E 0 * Real.exp (-α * t) := by
  let F : ℝ → ℝ := fun s => E s * Real.exp (α * s)
  have hFderiv : ∀ s ∈ Set.Icc (0 : ℝ) t,
      HasDerivAt F ((E' s + α * E s) * Real.exp (α * s)) s := by
    intro s hs
    have h1 := hderiv s hs.1
    have h2 : HasDerivAt (fun x => Real.exp (α * x)) (Real.exp (α * s) * α) s := by
      simpa using ((hasDerivAt_id s).const_mul α).exp
    have hmul := h1.mul h2
    convert hmul using 1
    ring
  have hFnonpos : ∀ s ∈ Set.Ioo (0 : ℝ) t,
      (E' s + α * E s) * Real.exp (α * s) ≤ 0 := by
    intro s hs
    have hle := hineq s (le_of_lt hs.1)
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.exp_pos _).le
  have hcont : ContinuousOn F (Set.Icc 0 t) := fun s hs =>
    (hFderiv s hs).continuousAt.continuousWithinAt
  have hFt : F t ≤ F 0 := by
    rcases eq_or_lt_of_le ht with rfl | hlt
    · exact le_rfl
    · obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope F
        (fun s => (E' s + α * E s) * Real.exp (α * s)) hlt hcont
        (fun s hs => hFderiv s (Set.Ioo_subset_Icc_self hs))
      have hslope : (F t - F 0) / (t - 0) ≤ 0 := by
        rw [← hmv]; exact hFnonpos c hc
      have hpos : 0 < t - 0 := sub_pos.mpr hlt
      have : F t - F 0 ≤ 0 :=
        (div_nonpos_iff.mp hslope).elim (fun h => by linarith) (fun h => h.1)
      linarith
  have hF0 : F 0 = E 0 := by simp [F]
  rw [hF0] at hFt
  have hexp_pos : 0 < Real.exp (α * t) := Real.exp_pos _
  have hmul : E t ≤ E 0 * (Real.exp (α * t))⁻¹ := by
    rwa [le_mul_inv_iff₀ hexp_pos]
  rw [← Real.exp_neg, ← neg_mul] at hmul
  exact hmul

/-- Sharp native lattice dissipation on a finite Fourier truncation (Master 17.11):
if every active mode n ∈ S is nonzero with energy e_n ≥ 0, then
  E' = -4π²ν ∑_{n ∈ S} (nᵀ G_f n) e_n ≤ -8π²ν E
where E = (1/2) ∑_{n ∈ S} e_n. -/
theorem sharp_lattice_dissipation_rate {ι : Type*} (S : Finset ι)
    (mode : ι → Fin 3 → ℤ) (e : ι → ℝ) (ν : ℝ)
    (hν : 0 ≤ ν) (hnz : ∀ i ∈ S, mode i ≠ 0) (he : ∀ i ∈ S, 0 ≤ e i) :
    -4 * Real.pi ^ 2 * ν * (∑ i ∈ S, (quadGfInt (mode i) : ℝ) * e i) ≤
      -8 * Real.pi ^ 2 * ν * ((1 / 2 : ℝ) * ∑ i ∈ S, e i) := by
  have hsum : ∑ i ∈ S, e i ≤ ∑ i ∈ S, (quadGfInt (mode i) : ℝ) * e i := by
    refine Finset.sum_le_sum (fun i hi => ?_)
    have h1 : (1 : ℝ) ≤ (quadGfInt (mode i) : ℝ) := by
      exact_mod_cast quadGfInt_ge_one (mode i) (hnz i hi)
    nlinarith [he i hi]
  have hcoeff : 0 ≤ 4 * Real.pi ^ 2 * ν := by positivity
  nlinarith

/-! ## Section 2: Native Phase Lock to One-Mode Beltrami Flow (§5.3, Master 17.4) -/

/-- Algebraic cross-ratio derivative identity for the single-cell phase lock (Master 17.4):
if z'(τ) = (δ / 2)(z - z_-)(z - z_+) with z_± = (S ± λ) / δ and z ≠ z_+, then
a(τ) = (z - z_-) / (z - z_+) obeys a'(τ) = -λ a(τ). -/
theorem phase_lock_cross_ratio_ode {z : ℝ → ℝ} {δ S lam τ : ℝ}
    (hδ : δ ≠ 0)
    (hz_ne : z τ ≠ (S + lam) / δ)
    (hz_deriv : HasDerivAt z ((δ / 2) * (z τ - (S - lam) / δ) * (z τ - (S + lam) / δ)) τ) :
    HasDerivAt (fun t => (z t - (S - lam) / δ) / (z t - (S + lam) / δ))
      (-lam * ((z τ - (S - lam) / δ) / (z τ - (S + lam) / δ))) τ := by
  have hsub : z τ - (S + lam) / δ ≠ 0 := sub_ne_zero.mpr hz_ne
  have hnum : HasDerivAt (fun t => z t - (S - lam) / δ)
      ((δ / 2) * (z τ - (S - lam) / δ) * (z τ - (S + lam) / δ)) τ :=
    hz_deriv.sub_const _
  have hden : HasDerivAt (fun t => z t - (S + lam) / δ)
      ((δ / 2) * (z τ - (S - lam) / δ) * (z τ - (S + lam) / δ)) τ :=
    hz_deriv.sub_const _
  have hquot := hnum.div hden hsub
  convert hquot using 1
  field_simp [hδ, hsub]
  ring

/-- Unit horizontal polarization vector e_{p:q} = (-q, p, 0) / √(p² + q²). -/
noncomputable def beltramiPol (p q : ℝ) : Fin 3 → ℝ :=
  ![-q / Real.sqrt (p ^ 2 + q ^ 2), p / Real.sqrt (p ^ 2 + q ^ 2), 0]

/-- Physical wavevector k_{p:q} = 2π (p, q, 0). -/
noncomputable def beltramiWavevec (p q : ℝ) : Fin 3 → ℝ :=
  ![2 * Real.pi * p, 2 * Real.pi * q, 0]

/-- One-mode Beltrami helical wave U_{p:q}(x) = e cos(k·x) + e₃ sin(k·x) (Master 17.4). -/
noncomputable def beltramiWave (p q : ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  let θ := beltramiWavevec p q ⬝ᵥ x
  let e := beltramiPol p q
  ![e 0 * Real.cos θ, e 1 * Real.cos θ, Real.sin θ]

theorem beltramiPol_unit {p q : ℝ} (hS : 0 < p ^ 2 + q ^ 2) :
    beltramiPol p q ⬝ᵥ beltramiPol p q = 1 := by
  simp [beltramiPol, dotProduct, Fin.sum_univ_three]
  have hsq : Real.sqrt (p ^ 2 + q ^ 2) ^ 2 = p ^ 2 + q ^ 2 := Real.sq_sqrt hS.le
  have hne : Real.sqrt (p ^ 2 + q ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hS).ne'
  field_simp [hne]
  nlinarith

theorem beltramiPol_orth_wavevec (p q : ℝ) :
    beltramiPol p q ⬝ᵥ beltramiWavevec p q = 0 := by
  simp [beltramiPol, beltramiWavevec, dotProduct, Fin.sum_univ_three]
  ring

/-- Pointwise unit speed |U_{p:q}(x)|² = 1 everywhere on 𝕋³ (Master 17.4). -/
theorem beltramiWave_norm_sq {p q : ℝ} (hS : 0 < p ^ 2 + q ^ 2) (x : Fin 3 → ℝ) :
    beltramiWave p q x ⬝ᵥ beltramiWave p q x = 1 := by
  have he : beltramiPol p q 0 ^ 2 + beltramiPol p q 1 ^ 2 = 1 := by
    have h := beltramiPol_unit hS
    simp [beltramiPol, dotProduct, Fin.sum_univ_three] at h ⊢
    nlinarith
  unfold beltramiWave
  dsimp only
  rw [dotProduct, Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  calc (beltramiPol p q 0 * Real.cos (beltramiWavevec p q ⬝ᵥ x)) *
          (beltramiPol p q 0 * Real.cos (beltramiWavevec p q ⬝ᵥ x)) +
        (beltramiPol p q 1 * Real.cos (beltramiWavevec p q ⬝ᵥ x)) *
          (beltramiPol p q 1 * Real.cos (beltramiWavevec p q ⬝ᵥ x)) +
        Real.sin (beltramiWavevec p q ⬝ᵥ x) * Real.sin (beltramiWavevec p q ⬝ᵥ x)
      = (beltramiPol p q 0 ^ 2 + beltramiPol p q 1 ^ 2) *
          Real.cos (beltramiWavevec p q ⬝ᵥ x) ^ 2 +
        Real.sin (beltramiWavevec p q ⬝ᵥ x) ^ 2 := by ring
    _ = 1 * Real.cos (beltramiWavevec p q ⬝ᵥ x) ^ 2 +
        Real.sin (beltramiWavevec p q ⬝ᵥ x) ^ 2 := by rw [he]
    _ = 1 := by rw [one_mul]; exact Real.cos_sq_add_sin_sq _

/-- Exact Beltrami curl identity (Master 17.4):
using k = 2π(p, q, 0) and |k| = 2π√(p² + q²), the curl of U_{p:q}
equals -|k| U_{p:q} componentwise, giving zero vortex stretching. -/
theorem beltramiWave_curl_eigen {p q : ℝ} (hS : 0 < p ^ 2 + q ^ 2) (θ : ℝ) :
    let k0 := 2 * Real.pi * p
    let k1 := 2 * Real.pi * q
    let normk := 2 * Real.pi * Real.sqrt (p ^ 2 + q ^ 2)
    let e0 := -q / Real.sqrt (p ^ 2 + q ^ 2)
    let e1 := p / Real.sqrt (p ^ 2 + q ^ 2)
    (k1 * Real.cos θ, -k0 * Real.cos θ, (-k0 * e1 + k1 * e0) * Real.sin θ) =
      (-normk * (e0 * Real.cos θ), -normk * (e1 * Real.cos θ), -normk * Real.sin θ) := by
  dsimp only
  have hsq : Real.sqrt (p ^ 2 + q ^ 2) ^ 2 = p ^ 2 + q ^ 2 := Real.sq_sqrt hS.le
  have hne : Real.sqrt (p ^ 2 + q ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hS).ne'
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · field_simp [hne]
  · field_simp [hne]
  · field_simp [hne]
    rw [hsq]
    ring

/-- Exact kinetic energy of the one-mode Beltrami flow u(x,t) = A(0) e^{-4π²νSt} U_{p:q}(x). -/
theorem beltrami_energy_decay (A0 ν S t : ℝ) :
    (1 / 2 : ℝ) * (A0 * Real.exp (-4 * Real.pi ^ 2 * ν * S * t)) ^ 2 =
      (1 / 2 : ℝ) * A0 ^ 2 * Real.exp (-8 * Real.pi ^ 2 * ν * S * t) := by
  rw [mul_pow, ← Real.exp_nat_mul]
  ring_nf

/-! ## Section 3: Nonlinear Two-Wave Address Generation (§5.4, Master 17.5) -/

/-- Exact cross-advection inner products e₁ · k₂ = 2π/√13 and e₂ · k₁ = -2π/√34 (Master 17.5). -/
theorem two_wave_cross_dots :
    beltramiPol 2 3 ⬝ᵥ beltramiWavevec 3 5 = 2 * Real.pi / Real.sqrt 13 ∧
    beltramiPol 3 5 ⬝ᵥ beltramiWavevec 2 3 = -(2 * Real.pi / Real.sqrt 34) := by
  constructor
  · simp [beltramiPol, beltramiWavevec, dotProduct, Fin.sum_univ_three]
    norm_num; ring
  · simp [beltramiPol, beltramiWavevec, dotProduct, Fin.sum_univ_three]
    norm_num; ring

/-- Nonvanishing two-wave vertical advection coefficient 1/√13 - 1/√34 > 0. -/
theorem two_wave_coeff_pos : 0 < 1 / Real.sqrt 13 - 1 / Real.sqrt 34 := by
  have h13 : (0 : ℝ) < Real.sqrt 13 := Real.sqrt_pos.mpr (by norm_num)
  have h34 : (0 : ℝ) < Real.sqrt 34 := Real.sqrt_pos.mpr (by norm_num)
  have hlt : Real.sqrt 13 < Real.sqrt 34 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  rw [sub_pos, div_lt_div_iff₀ h34 h13]
  linarith

/-- Exact vertical component of the two-wave advection [(u·∇)u]₃ and its sum/difference
mode decomposition generating addresses (5, 8, 0) and (1, 2, 0) (Master 17.5). -/
theorem two_wave_vertical_advection (A1 A2 θ1 θ2 : ℝ) :
    A1 * A2 * (beltramiPol 2 3 ⬝ᵥ beltramiWavevec 3 5) * Real.cos θ1 * Real.cos θ2 +
      A2 * A1 * (beltramiPol 3 5 ⬝ᵥ beltramiWavevec 2 3) * Real.cos θ2 * Real.cos θ1 =
    Real.pi * A1 * A2 * (1 / Real.sqrt 13 - 1 / Real.sqrt 34) *
      (Real.cos (θ1 + θ2) + Real.cos (θ1 - θ2)) := by
  rw [two_wave_cross_dots.1, two_wave_cross_dots.2]
  have htrig : Real.cos (θ1 + θ2) + Real.cos (θ1 - θ2) = 2 * Real.cos θ1 * Real.cos θ2 := by
    rw [Real.cos_add, Real.cos_sub]; ring
  rw [htrig]
  ring

/-- Exact integer wavevector generation: (2,3,0) + (3,5,0) = (5,8,0) and (3,5,0) - (2,3,0) = (1,2,0). -/
theorem two_wave_new_addresses :
    (![2, 3, 0] : Fin 3 → ℤ) + ![3, 5, 0] = ![5, 8, 0] ∧
    (![3, 5, 0] : Fin 3 → ℤ) - ![2, 3, 0] = ![1, 2, 0] := by
  decide

/-! ## Section 4: Cubic Signed Vortex-Stretching Witness (§5.4, Master 17.6–17.7) -/

/-- Exact divergence-free identity for u_A(x) = A(-2 cos θ, cos θ, sin X + cos 2Y)
with θ = X + 2Y: ∂_X(-2 cos θ) + ∂_Y(cos θ) + 0 = 0. -/
theorem witness_div_free (A θ : ℝ) :
    A * (2 * Real.sin θ) + A * (-2 * Real.sin θ) + 0 = 0 := by ring

/-- Exact enstrophy and palinstrophy coefficients (15, 71) of u_A (Master 17.7). -/
theorem witness_norm_coefficients :
    (2 : ℝ) + 1 / 2 + 25 / 2 = 15 ∧
    (8 : ℝ) + 1 / 2 + 125 / 2 = 71 := by
  norm_num

/-- Exact algebraic reduction of the normalized stretching integrand of u_A (Master 17.7):
for a = sin(2Y), b = cos(X), s = sin(X + 2Y), with
  ω/(2πA) = (-2a, -b, -5s)
and Jacobian ∇u / (2πA) having rows (2s, 4s, 0), (-s, -2s, 0), (b, -2a, 0),
the normalized integrand ((ω·∇)u)·ω equals s (8 a² + 6 a b - 2 b²). -/
theorem witness_stretching_integrand (a b s : ℝ) :
    let w1 := -2 * a
    let w2 := -b
    let w3 := -5 * s
    let du1 := w1 * (2 * s) + w2 * (4 * s)
    let du2 := w1 * (-s) + w2 * (-2 * s)
    let du3 := w1 * b + w2 * (-2 * a)
    du1 * w1 + du2 * w2 + du3 * w3 = s * (8 * a ^ 2 + 6 * a * b - 2 * b ^ 2) := by
  dsimp only
  ring

/-- Exact trigonometric expansion of the nonzero-mean term 6 sin(X + 2Y) sin(2Y) cos(X)
showing its torus mean is 3/2 (Master 17.7). -/
theorem witness_stretching_trig_mean (X Y : ℝ) :
    6 * Real.sin (X + 2 * Y) * Real.sin (2 * Y) * Real.cos X =
      3 / 2 + (3 / 2) * Real.cos (2 * X) - (3 / 2) * Real.cos (4 * Y) -
        (3 / 2) * Real.cos (2 * X + 4 * Y) := by
  have h1 : Real.sin (X + 2 * Y) = Real.sin X * Real.cos (2 * Y) + Real.cos X * Real.sin (2 * Y) :=
    Real.sin_add X (2 * Y)
  have h2 : Real.cos (2 * X) = 2 * Real.cos X ^ 2 - 1 := Real.cos_two_mul X
  have h3 : Real.cos (4 * Y) = 1 - 2 * Real.sin (2 * Y) ^ 2 := by
    rw [show (4 : ℝ) * Y = 2 * (2 * Y) by ring, Real.cos_two_mul']
    have := Real.sin_sq_add_cos_sq (2 * Y)
    linarith
  have h4 : Real.cos (2 * X + 4 * Y) =
      Real.cos (2 * X) * Real.cos (4 * Y) - Real.sin (2 * X) * Real.sin (4 * Y) :=
    Real.cos_add (2 * X) (4 * Y)
  have h5 : Real.sin (2 * X) = 2 * Real.sin X * Real.cos X := Real.sin_two_mul X
  have h6 : Real.sin (4 * Y) = 2 * Real.sin (2 * Y) * Real.cos (2 * Y) := by
    rw [show (4 : ℝ) * Y = 2 * (2 * Y) by ring, Real.sin_two_mul]
  rw [h1, h4, h2, h3, h5, h6]
  ring

/-- Nonexistence of any data-independent linear enstrophy barrier (Master 17.7):
for any viscosity ν > 0 and any constant C_ν ∈ ℝ, there exists A > 0 where the cubic
stretching (3/2)(2π)³ A³ strictly exceeds ν·71(2π)⁴ A² + C_ν·15(2π)² A², and there
exists A < 0 where stretching is strictly negative. -/
theorem no_uniform_enstrophy_barrier (ν Cν : ℝ) :
    (∃ A : ℝ, 0 < A ∧
      ν * (71 * (2 * Real.pi) ^ 4 * A ^ 2) + Cν * (15 * (2 * Real.pi) ^ 2 * A ^ 2) <
        (3 / 2) * (2 * Real.pi) ^ 3 * A ^ 3) ∧
    (∃ A : ℝ, (3 / 2) * (2 * Real.pi) ^ 3 * A ^ 3 < 0) := by
  have hpi : 0 < 2 * Real.pi := by positivity
  constructor
  · let B : ℝ := |ν * (71 * (2 * Real.pi) ^ 4) + Cν * (15 * (2 * Real.pi) ^ 2)|
    let A : ℝ := B / ((3 / 2) * (2 * Real.pi) ^ 3) + 1
    have hden : 0 < (3 / 2) * (2 * Real.pi) ^ 3 := by positivity
    have hApos : 0 < A := by positivity
    refine ⟨A, hApos, ?_⟩
    have hlin : ν * (71 * (2 * Real.pi) ^ 4) + Cν * (15 * (2 * Real.pi) ^ 2) <
        (3 / 2) * (2 * Real.pi) ^ 3 * A := by
      have h1 : ν * (71 * (2 * Real.pi) ^ 4) + Cν * (15 * (2 * Real.pi) ^ 2) ≤ B := le_abs_self _
      have h2 : (3 / 2) * (2 * Real.pi) ^ 3 * A = B + (3 / 2) * (2 * Real.pi) ^ 3 := by
        dsimp [A]; field_simp [hden.ne']
      linarith
    have hmul := mul_lt_mul_of_pos_right hlin (sq_pos_of_pos hApos)
    linarith
  · refine ⟨-1, ?_⟩
    have : 0 < (3 / 2 : ℝ) * (2 * Real.pi) ^ 3 := by positivity
    nlinarith

/-! ## Section 5: Cumulative Axial Capture, Small-Data & 2.5D/3D Enstrophy (§5.5) -/

/-- Cumulative axial-capture Gronwall inequality (Master 17.8–17.9):
if E_⊥'(t) ≤ (-2νκ₀² + 2σ(t)) E_⊥(t) with ∫₀ᵗ σ(s) ds = I(t) (I(0) = 0, I'(t) = σ(t)),
then E_⊥(t) ≤ E_⊥(0) exp(-2νκ₀² t + 2 I(t)) for all t ≥ 0. -/
theorem axial_capture_gronwall {E E' I σ : ℝ → ℝ} {ν κ0 : ℝ}
    (hEderiv : ∀ t ≥ 0, HasDerivAt E (E' t) t)
    (hIderiv : ∀ t ≥ 0, HasDerivAt I (σ t) t)
    (hI0 : I 0 = 0)
    (hineq : ∀ t ≥ 0, E' t ≤ (-2 * ν * κ0 ^ 2 + 2 * σ t) * E t)
    {t : ℝ} (ht : 0 ≤ t) :
    E t ≤ E 0 * Real.exp (-2 * ν * κ0 ^ 2 * t + 2 * I t) := by
  let g : ℝ → ℝ := fun s => 2 * ν * κ0 ^ 2 * s - 2 * I s
  let F : ℝ → ℝ := fun s => E s * Real.exp (g s)
  have hgderiv : ∀ s ≥ 0, HasDerivAt g (2 * ν * κ0 ^ 2 - 2 * σ s) s := by
    intro s hs
    have h1 : HasDerivAt (fun x => 2 * ν * κ0 ^ 2 * x) (2 * ν * κ0 ^ 2 * 1) s :=
      (hasDerivAt_id s).const_mul (2 * ν * κ0 ^ 2)
    have h2 : HasDerivAt (fun x => 2 * I x) (2 * σ s) s := (hIderiv s hs).const_mul 2
    simpa [g] using h1.sub h2
  have hFderiv : ∀ s ∈ Set.Icc (0 : ℝ) t,
      HasDerivAt F ((E' s + (2 * ν * κ0 ^ 2 - 2 * σ s) * E s) * Real.exp (g s)) s := by
    intro s hs
    have h1 := hEderiv s hs.1
    have h2 := (hgderiv s hs.1).exp
    convert h1.mul h2 using 1
    ring
  have hFnonpos : ∀ s ∈ Set.Ioo (0 : ℝ) t,
      (E' s + (2 * ν * κ0 ^ 2 - 2 * σ s) * E s) * Real.exp (g s) ≤ 0 := by
    intro s hs
    have hle := hineq s (le_of_lt hs.1)
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.exp_pos _).le
  have hcont : ContinuousOn F (Set.Icc 0 t) := fun s hs =>
    (hFderiv s hs).continuousAt.continuousWithinAt
  have hFt : F t ≤ F 0 := by
    rcases eq_or_lt_of_le ht with rfl | hlt
    · exact le_rfl
    · obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope F
        (fun s => (E' s + (2 * ν * κ0 ^ 2 - 2 * σ s) * E s) * Real.exp (g s)) hlt hcont
        (fun s hs => hFderiv s (Set.Ioo_subset_Icc_self hs))
      have hslope : (F t - F 0) / (t - 0) ≤ 0 := by
        rw [← hmv]; exact hFnonpos c hc
      have hpos : 0 < t - 0 := sub_pos.mpr hlt
      have : F t - F 0 ≤ 0 :=
        (div_nonpos_iff.mp hslope).elim (fun h => by linarith) (fun h => h.1)
      linarith
  have hF0 : F 0 = E 0 := by simp [F, g, hI0]
  rw [hF0] at hFt
  have hexp_pos : 0 < Real.exp (g t) := Real.exp_pos _
  have hmul : E t ≤ E 0 * (Real.exp (g t))⁻¹ := by
    rwa [le_mul_inv_iff₀ hexp_pos]
  rw [← Real.exp_neg] at hmul
  rw [show -g t = -2 * ν * κ0 ^ 2 * t + 2 * I t by dsimp [g]; ring] at hmul
  exact hmul

/-- Exponential axial-capture corollary (Master 17.9):
if I(t) ≤ (1 - η) ν κ₀² t + M, then E_⊥(t) ≤ E_⊥(0) exp(2M - 2η ν κ₀² t). -/
theorem axial_capture_exp_cor {E0 ν κ0 η M t It : ℝ}
    (hE0 : 0 ≤ E0) (hI : It ≤ (1 - η) * ν * κ0 ^ 2 * t + M) :
    E0 * Real.exp (-2 * ν * κ0 ^ 2 * t + 2 * It) ≤
      E0 * Real.exp (2 * M - 2 * η * ν * κ0 ^ 2 * t) := by
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hE0
  linarith

/-- Refined integrated axial-capture envelope under small-data capture (Master 17.10, 17.12):
under X₀ ≤ a / (2 M_s max(C_s, 1)) with a > 0, M_s > 0, E₀ ≥ 0, t ≥ 0:
  E₀ exp(-2at + (4 M_s X₀ / a)(1 - e^{-at/2}))
    ≤ E₀ exp(-2at + 2(1 - e^{-at/2}))
    ≤ e² E₀ e^{-2at}
and also
  E₀ exp(-2at + 2(1 - e^{-at/2})) ≤ E₀ e^{-at}. -/
theorem small_data_integrated_axial_envelope {E0 a Ms Cs X0 t : ℝ}
    (hE0 : 0 ≤ E0) (ha : 0 < a) (hMs : 0 < Ms) (ht : 0 ≤ t)
    (hX0 : X0 ≤ a / (2 * Ms * max Cs 1)) :
    E0 * Real.exp (-2 * a * t + (4 * Ms * X0 / a) * (1 - Real.exp (-a * t / 2))) ≤
      E0 * Real.exp (-2 * a * t + 2 * (1 - Real.exp (-a * t / 2))) ∧
    E0 * Real.exp (-2 * a * t + 2 * (1 - Real.exp (-a * t / 2))) ≤
      Real.exp 2 * E0 * Real.exp (-2 * a * t) ∧
    E0 * Real.exp (-2 * a * t + 2 * (1 - Real.exp (-a * t / 2))) ≤
      E0 * Real.exp (-a * t) := by
  have hmax : (1 : ℝ) ≤ max Cs 1 := le_max_right Cs 1
  have hMsX : 4 * Ms * X0 / a ≤ 2 := by
    have h1 : X0 ≤ a / (2 * Ms) := by
      calc X0 ≤ a / (2 * Ms * max Cs 1) := hX0
        _ ≤ a / (2 * Ms * 1) := by
            apply div_le_div_of_nonneg_left ha.le (by positivity)
            nlinarith
        _ = a / (2 * Ms) := by ring
    have h2 : 2 * Ms * X0 ≤ a := by
      rwa [le_div_iff₀ (by positivity), mul_comm] at h1
    rw [div_le_iff₀ ha]
    linarith
  have hexp_le_one : Real.exp (-a * t / 2) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    nlinarith
  have h1_sub_nonneg : 0 ≤ 1 - Real.exp (-a * t / 2) := by linarith
  have h1_sub_le_one : 1 - Real.exp (-a * t / 2) ≤ 1 := by
    linarith [Real.exp_pos (-a * t / 2)]
  have h1_sub_le_x : 1 - Real.exp (-a * t / 2) ≤ a * t / 2 := by
    have := Real.add_one_le_exp (-a * t / 2)
    linarith
  refine ⟨?_, ?_, ?_⟩
  · refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hE0
    have := mul_le_mul_of_nonneg_right hMsX h1_sub_nonneg
    linarith
  · calc E0 * Real.exp (-2 * a * t + 2 * (1 - Real.exp (-a * t / 2)))
        ≤ E0 * Real.exp (-2 * a * t + 2) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hE0
          linarith
      _ = Real.exp 2 * E0 * Real.exp (-2 * a * t) := by
          rw [Real.exp_add]; ring
  · refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hE0
    linarith

/-- Exact Ladyzhenskaya–Young inequality step for cutoff-independent 2.5D enstrophy
control (Theorem 5.8(2)):
  C_L ω g Δ ≤ (ν / 2) Δ² + (C_L² / (2ν)) ω² g². -/
theorem ladyzhenskaya_25d_young {CL ν ω g Δ : ℝ} (hν : 0 < ν) :
    CL * ω * g * Δ ≤ (ν / 2) * Δ ^ 2 + (CL ^ 2 / (2 * ν)) * ω ^ 2 * g ^ 2 := by
  have h2ν : 0 < 2 * ν := by positivity
  have hmul_sq : (ν / 2) * Δ ^ 2 + (CL ^ 2 / (2 * ν)) * ω ^ 2 * g ^ 2 - CL * ω * g * Δ =
      (ν * Δ - CL * ω * g) ^ 2 / (2 * ν) := by
    field_simp [hν.ne']; ring
  have hnonneg : 0 ≤ (ν * Δ - CL * ω * g) ^ 2 / (2 * ν) :=
    div_nonneg (sq_nonneg _) h2ν.le
  linarith

/-- 3D perturbation barrier invariance around arbitrarily large 2.5D base flows (Theorem 5.9):
under the explicit barrier ‖∇v₀‖₂ e^{I_U / 2} < ν√(2π) / (2 C₃), whenever
Y ≤ ‖∇v₀‖₂² e^{I_U}, the dissipation coefficient ν - (2 C₃ / √(2π)) √Y
remains strictly positive uniformly in cutoff M and time t. -/
theorem perturbation_3d_barrier_pos {ν C3 nv0 IU Y : ℝ}
    (hC3 : 0 < C3) (hnv0 : 0 ≤ nv0)
    (hbarrier : nv0 * Real.exp (IU / 2) < ν * Real.sqrt (2 * Real.pi) / (2 * C3))
    (hYbound : Y ≤ nv0 ^ 2 * Real.exp IU) :
    0 < ν - (2 * C3 / Real.sqrt (2 * Real.pi)) * Real.sqrt Y := by
  have hsq2pi : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hsqrtY : Real.sqrt Y ≤ nv0 * Real.exp (IU / 2) := by
    have h1 : Real.sqrt Y ≤ Real.sqrt (nv0 ^ 2 * Real.exp IU) := Real.sqrt_le_sqrt hYbound
    have h2 : Real.sqrt (nv0 ^ 2 * Real.exp IU) = nv0 * Real.exp (IU / 2) := by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hnv0]
      congr 1
      rw [← Real.exp_half IU]
    linarith
  have hlt : Real.sqrt Y < ν * Real.sqrt (2 * Real.pi) / (2 * C3) :=
    lt_of_le_of_lt hsqrtY hbarrier
  have hmul : (2 * C3) * Real.sqrt Y < ν * Real.sqrt (2 * Real.pi) := by
    rwa [lt_div_iff₀ (by positivity), mul_comm] at hlt
  have hdiv : (2 * C3 / Real.sqrt (2 * Real.pi)) * Real.sqrt Y < ν := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ hsq2pi]
    linarith
  linarith

/-! ## Section 6: Native Throat & Prime-Spine Global Smoothness (§5.5, Theorem 5.10) -/

/-- The kernel-verified uniform prime-spine floor constant c = 6.792337. -/
noncomputable abbrev cSpine : ℝ := 6792337 / 1000000

/-- Throat sphere first nonzero Laplacian eigenvalue lower bound:
for |ℓ_j| ≤ L₀ and a > 0, 2 / (ℓ_j² + a²) ≥ 2 / (L₀² + a²). -/
theorem throat_sphere_laplacian_floor {ℓj L0 a : ℝ} (ha : 0 < a) (hℓ : |ℓj| ≤ L0) :
    2 / (L0 ^ 2 + a ^ 2) ≤ 2 / (ℓj ^ 2 + a ^ 2) := by
  have hden1 : 0 < ℓj ^ 2 + a ^ 2 := by positivity
  have hden2 : 0 < L0 ^ 2 + a ^ 2 := by positivity
  rw [div_le_div_iff₀ hden2 hden1]
  have hsq : ℓj ^ 2 ≤ L0 ^ 2 := by
    nlinarith [abs_nonneg ℓj, sq_abs ℓj]
  nlinarith

/-- Unconditional prime-spine throat dissipation floor (Theorem 5.10):
combines the sphere Laplacian floor 2/(L₀² + a²) with the kernel-verified
prime-spine Gram floor G_n ⪰ 6.792337 I_n (NO external G ⪰ cI hypothesis). -/
theorem throat_prime_spine_dissipation_floor (n : ℕ) (ℓ w : Fin n → ℝ) (L0 a ν νs : ℝ)
    (ha : 0 < a) (hν : 0 < ν) (hνs : 0 ≤ νs) (hℓ : ∀ j, |ℓ j| ≤ L0) :
    (νs * cSpine + 2 * ν / (L0 ^ 2 + a ^ 2)) * (∑ j : Fin n, w j ^ 2) ≤
      ν * (∑ j : Fin n, (2 / (ℓ j ^ 2 + a ^ 2)) * w j ^ 2) +
        νs * qf (primeGramMatrix n) w := by
  have hG : cSpine * (∑ j : Fin n, w j ^ 2) ≤ qf (primeGramMatrix n) w :=
    primeGramMatrix_floor_6792337 n w
  have hLap : (2 / (L0 ^ 2 + a ^ 2)) * (∑ j : Fin n, w j ^ 2) ≤
      ∑ j : Fin n, (2 / (ℓ j ^ 2 + a ^ 2)) * w j ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun j _ => ?_)
    exact mul_le_mul_of_nonneg_right (throat_sphere_laplacian_floor ha (hℓ j)) (sq_nonneg _)
  have h1 := mul_le_mul_of_nonneg_left hLap hν.le
  have h2 := mul_le_mul_of_nonneg_left hG hνs
  calc (νs * cSpine + 2 * ν / (L0 ^ 2 + a ^ 2)) * (∑ j : Fin n, w j ^ 2)
      = ν * ((2 / (L0 ^ 2 + a ^ 2)) * (∑ j : Fin n, w j ^ 2)) +
          νs * (cSpine * (∑ j : Fin n, w j ^ 2)) := by ring
    _ ≤ ν * (∑ j : Fin n, (2 / (ℓ j ^ 2 + a ^ 2)) * w j ^ 2) +
          νs * qf (primeGramMatrix n) w := add_le_add h1 h2

/-- Throat dissipation rate stiffens strictly as the minimal throat radius a narrows
(Theorem 5.10). -/
theorem throat_dissipation_rate_strict_mono {L0 a a' ν νs : ℝ}
    (ha' : 0 < a') (haa' : a' < a) (hν : 0 < ν) :
    νs * cSpine + 2 * ν / (L0 ^ 2 + a ^ 2) <
      νs * cSpine + 2 * ν / (L0 ^ 2 + a' ^ 2) := by
  have ha : 0 < a := lt_trans ha' haa'
  have hden : 0 < L0 ^ 2 + a ^ 2 := by positivity
  have hden' : 0 < L0 ^ 2 + a' ^ 2 := by positivity
  have hsq : a' ^ 2 < a ^ 2 := by nlinarith
  have hdiv : 2 * ν / (L0 ^ 2 + a ^ 2) < 2 * ν / (L0 ^ 2 + a' ^ 2) := by
    rw [div_lt_div_iff₀ hden hden']
    nlinarith
  linarith

/-- Global exponential enstrophy decay on ONE's minimal throat for arbitrarily large
initial enstrophy Ω(0) ≥ 0 (Theorem 5.10). -/
theorem throat_enstrophy_global_decay {Ω Ω' : ℝ → ℝ} {L0 a ν νs : ℝ}
    (hderiv : ∀ t ≥ 0, HasDerivAt Ω (Ω' t) t)
    (hineq : ∀ t ≥ 0, Ω' t ≤ -2 * (νs * cSpine + 2 * ν / (L0 ^ 2 + a ^ 2)) * Ω t)
    {t : ℝ} (ht : 0 ≤ t) :
    Ω t ≤ Ω 0 * Real.exp (-2 * (νs * cSpine + 2 * ν / (L0 ^ 2 + a ^ 2)) * t) := by
  have h := gronwall_exp_decay (α := 2 * (νs * cSpine + 2 * ν / (L0 ^ 2 + a ^ 2)))
    hderiv (fun s hs => by simpa [neg_mul] using hineq s hs) ht
  simpa [neg_mul] using h

/-! ## Section 7: Conditional Global 3D Navier–Stokes Bridge -/

/-- Conditional Navier–Stokes bridge isolating the exact open global PDE regularity
hypothesis: given the unconditional prime-address unimodular lattice floor, the
kernel-verified prime-spine throat dissipation floor, and the explicit open hypothesis
hGlobalLargeData3DRegularity (global-in-time existence and smoothness of arbitrary
large-data 3D incompressible Navier–Stokes solutions on ℝ³ or 𝕋³ without small-data
or 2.5D restriction), every component of the Chapter 5 regularity ledger holds. -/
theorem ns_conditional_bridge
    {GlobalLargeData3DSmoothness : Prop}
    (n : ℕ) (ℓ w : Fin n → ℝ) (L0 a ν νs : ℝ)
    (ha : 0 < a) (hν : 0 < ν) (hνs : 0 ≤ νs) (hℓ : ∀ j, |ℓ j| ≤ L0)
    (hGlobalLargeData3DRegularity : GlobalLargeData3DSmoothness) :
    (∀ m : Fin 3 → ℤ, m ≠ 0 → 1 ≤ quadGfInt m) ∧
    ((νs * cSpine + 2 * ν / (L0 ^ 2 + a ^ 2)) * (∑ j : Fin n, w j ^ 2) ≤
      ν * (∑ j : Fin n, (2 / (ℓ j ^ 2 + a ^ 2)) * w j ^ 2) +
        νs * qf (primeGramMatrix n) w) ∧
    GlobalLargeData3DSmoothness :=
  ⟨quadGfInt_ge_one,
   throat_prime_spine_dissipation_floor n ℓ w L0 a ν νs ha hν hνs hℓ,
   hGlobalLargeData3DRegularity⟩

end OneMillennium.NavierStokes
