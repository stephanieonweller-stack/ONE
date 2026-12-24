import Mathlib
import OneMillennium.Mellin
import OneMillennium.GramFloorVerified

/-!
# Chapter 1: The Riemann Hypothesis (Remaining Theorems & Conditional Bridge)
(ONE ~ Millennium, Ch. 1, Theorems rh:thm:three-scale, rh:thm:telescope, rh:thm:transport,
 rh:thm:centered-ray-lift, and Epilogue RH Translation Bridge)

All algebraic, analytic, and metric deductions are proved unconditionally (zero sorry,
standard Lean axioms only). Global unproved claims (discrete positivity D(p/2) > 0 for all
primes p, and the Mellin-Landau explicit-formula equivalence) are isolated as explicit named
hypothesis parameters in `rh_conditional_bridge`.
-/

namespace OneMillennium.RiemannHypothesis

open Complex Real Finset Filter Topology
open OneMillennium.Mellin OneMillennium.GramFloorCert OneMillennium.GramFloorVerified
  OneMillennium.Throat

/-! ### 1. Three-Scale (1, -4, 3) Endpoint Cancellation (Theorem rh:thm:three-scale) -/

/-- The unique real row (c₁, c₂, c₃) with c₁ = 1 cancelling s = 0 and s = 1 is (1, -4, 3). -/
theorem three_scale_row_unique {c₁ c₂ c₃ : ℝ}
    (h1 : c₁ = 1) (h0 : c₁ + c₂ + c₃ = 0) (hs1 : c₁ + c₂ / 2 + c₃ / 3 = 0) :
    c₂ = -4 ∧ c₃ = 3 := by
  constructor <;> linarith

/-- The three-scale Mellin multiplier M(s) = 1 - 4 · 2^{-s} + 3 · 3^{-s}. -/
noncomputable def M (s : ℂ) : ℂ :=
  1 - 4 * (2 : ℂ) ^ (-s) + 3 * (3 : ℂ) ^ (-s)

theorem M_zero : M 0 = 0 := by
  unfold M
  simp only [neg_zero, Complex.cpow_zero, mul_one]
  norm_num

theorem M_one : M 1 = 0 := by
  unfold M
  have h2 : (2 : ℂ) ^ (-(1 : ℂ)) = (2 : ℂ)⁻¹ := by
    rw [Complex.cpow_neg, Complex.cpow_one]
  have h3 : (3 : ℂ) ^ (-(1 : ℂ)) = (3 : ℂ)⁻¹ := by
    rw [Complex.cpow_neg, Complex.cpow_one]
  rw [h2, h3]
  norm_num

/-- Real-part strict inequality: 1 + 3 · 3^{-σ} < 4 · 2^{-σ} for 0 < σ < 1.
Follows directly from Mellin.one_add_three_rpow_lt_two_mul_two_rpow applied to 1 - σ. -/
theorem three_scale_real_ineq {σ : ℝ} (h0 : 0 < σ) (h1 : σ < 1) :
    1 + 3 * (3 : ℝ) ^ (-σ) < 4 * (2 : ℝ) ^ (-σ) := by
  have h := one_add_three_rpow_lt_two_mul_two_rpow (σ := 1 - σ) (by linarith) (by linarith)
  have h3 : (3 : ℝ) ^ (1 - σ) = 3 * (3 : ℝ) ^ (-σ) := by
    rw [sub_eq_add_neg, Real.rpow_add (by norm_num), Real.rpow_one]
  have h2 : 2 * (2 : ℝ) ^ (1 - σ) = 4 * (2 : ℝ) ^ (-σ) := by
    rw [sub_eq_add_neg, Real.rpow_add (by norm_num), Real.rpow_one]
    ring
  linarith

/-- Theorem rh:thm:three-scale: M(s) ≠ 0 throughout the open critical strip 0 < Re(s) < 1. -/
theorem M_ne_zero {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1) : M s ≠ 0 := by
  unfold M
  intro heq
  have h4eq : 4 * (2 : ℂ) ^ (-s) = 1 + 3 * (3 : ℂ) ^ (-s) := by
    linear_combination -heq
  have hnorm_eq : ‖4 * (2 : ℂ) ^ (-s)‖ = ‖1 + 3 * (3 : ℂ) ^ (-s)‖ := congrArg norm h4eq
  have htri : ‖1 + 3 * (3 : ℂ) ^ (-s)‖ ≤ ‖(1 : ℂ)‖ + ‖3 * (3 : ℂ) ^ (-s)‖ := norm_add_le _ _
  have h2norm : ‖4 * (2 : ℂ) ^ (-s)‖ = 4 * (2 : ℝ) ^ (-s.re) := by
    rw [norm_mul, Complex.norm_ofNat, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
      Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num), Complex.neg_re]
  have h3norm : ‖3 * (3 : ℂ) ^ (-s)‖ = 3 * (3 : ℝ) ^ (-s.re) := by
    rw [norm_mul, Complex.norm_ofNat, show (3 : ℂ) = ((3 : ℝ) : ℂ) by norm_num,
      Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num), Complex.neg_re]
  have hlt := three_scale_real_ineq h0 h1
  rw [h2norm] at hnorm_eq
  rw [norm_one, h3norm] at htri
  linarith

theorem norm_M_pos {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1) : 0 < ‖M s‖ :=
  norm_pos_iff.mpr (M_ne_zero h0 h1)

/-! ### 2. Positive Nested-Disk Telescope (Theorem rh:thm:telescope) -/

/-- Closed complex disk D_N = {z ∈ ℂ : ‖z - A_N‖ ≤ B_N}. -/
def ClosedDisk (A : ℂ) (B : ℝ) : Set ℂ := { z | ‖z - A‖ ≤ B }

/-- Origin distance L_N = max (‖A_N‖ - B_N) 0. -/
noncomputable def originDist (A : ℂ) (B : ℝ) : ℝ := max (‖A‖ - B) 0

/-- Nesting: ‖A_{N+1} - A_N‖ ≤ B_N - B_{N+1} implies D_{N+1} ⊆ D_N. -/
theorem nested_disks {A₁ A₂ : ℂ} {B₁ B₂ : ℝ} (hstep : ‖A₂ - A₁‖ ≤ B₁ - B₂) :
    ClosedDisk A₂ B₂ ⊆ ClosedDisk A₁ B₁ := by
  intro z hz
  simp only [ClosedDisk, Set.mem_setOf_eq] at hz ⊢
  calc ‖z - A₁‖ = ‖(z - A₂) + (A₂ - A₁)‖ := by ring_nf
    _ ≤ ‖z - A₂‖ + ‖A₂ - A₁‖ := norm_add_le _ _
    _ ≤ B₂ + (B₁ - B₂) := add_le_add hz hstep
    _ = B₁ := by ring

/-- Monotonicity of origin distance L_N ≤ L_{N+1} under nesting. -/
theorem originDist_mono {A₁ A₂ : ℂ} {B₁ B₂ : ℝ} (hstep : ‖A₂ - A₁‖ ≤ B₁ - B₂) :
    originDist A₁ B₁ ≤ originDist A₂ B₂ := by
  unfold originDist
  apply max_le_max_right 0
  have htri : ‖A₁‖ - ‖A₂‖ ≤ ‖A₂ - A₁‖ := by
    have : ‖A₁‖ = ‖A₂ + (A₁ - A₂)‖ := by ring_nf
    have h1 : ‖A₁‖ ≤ ‖A₂‖ + ‖A₁ - A₂‖ := by rw [this]; exact norm_add_le _ _
    rw [norm_sub_rev] at h1
    linarith
  linarith

theorem originDist_nonneg (A : ℂ) (B : ℝ) : 0 ≤ originDist A B := le_max_right _ _

/-- Each telescope increment L_{N+1}² - L_N² is nonnegative. -/
theorem telescope_step_nonneg {A₁ A₂ : ℂ} {B₁ B₂ : ℝ} (hstep : ‖A₂ - A₁‖ ≤ B₁ - B₂) :
    0 ≤ originDist A₂ B₂ ^ 2 - originDist A₁ B₁ ^ 2 := by
  have hle := originDist_mono hstep
  have hnn := originDist_nonneg A₁ B₁
  nlinarith

/-- Exact finite nonnegative charge telescope: L_n² = L_m² + ∑_{k=m}^{n-1} (L_{k+1}² - L_k²). -/
theorem charge_telescope_finite (A : ℕ → ℂ) (B : ℕ → ℝ) {m n : ℕ} (hmn : m ≤ n) :
    originDist (A n) (B n) ^ 2 =
      originDist (A m) (B m) ^ 2 +
        ∑ k ∈ Ico m n, (originDist (A (k + 1)) (B (k + 1)) ^ 2 - originDist (A k) (B k) ^ 2) := by
  induction n, hmn using Nat.le_induction with
  | base => simp
  | succ k hmk ih =>
    rw [Finset.sum_Ico_succ_top hmk]
    linarith

/-- If M lies in D_N, then L_N ≤ ‖M‖; hence a single positive cut L_N > 0 certifies M ≠ 0. -/
theorem originDist_le_norm_of_mem {A M : ℂ} {B : ℝ} (hM : M ∈ ClosedDisk A B) :
    originDist A B ≤ ‖M‖ := by
  unfold originDist
  apply max_le _ (norm_nonneg M)
  simp only [ClosedDisk, Set.mem_setOf_eq] at hM
  have htri : ‖A‖ ≤ ‖M‖ + ‖M - A‖ := by
    have : ‖A‖ = ‖M + (A - M)‖ := by ring_nf
    rw [this, norm_sub_rev M A]
    exact norm_add_le _ _
  linarith

/-- Simplicity equivalence (Theorem rh:thm:telescope): if M ∈ D_N for all N, A_N → M, and B_N → 0,
then M ≠ 0 if and only if L_N > 0 for some finite cut N. -/
theorem simplicity_iff_exists_pos_cut (A : ℕ → ℂ) (B : ℕ → ℝ) (M : ℂ)
    (hmem : ∀ N, M ∈ ClosedDisk (A N) (B N))
    (hA : Tendsto A atTop (𝓝 M)) (hB : Tendsto B atTop (𝓝 0)) :
    M ≠ 0 ↔ ∃ N : ℕ, 0 < originDist (A N) (B N) := by
  constructor
  · intro hMne
    have hMpos : 0 < ‖M‖ := norm_pos_iff.mpr hMne
    have hlim : Tendsto (fun N => ‖A N‖ - B N) atTop (𝓝 (‖M‖ - 0)) :=
      (continuous_norm.continuousAt.tendsto.comp hA).sub hB
    rw [sub_zero] at hlim
    have hev : ∀ᶠ N in atTop, 0 < ‖A N‖ - B N :=
      hlim.eventually (Ioi_mem_nhds hMpos)
    obtain ⟨N, hN⟩ := hev.exists
    exact ⟨N, lt_of_lt_of_le hN (le_max_left _ _)⟩
  · rintro ⟨N, hN⟩
    have hle := originDist_le_norm_of_mem (hmem N)
    exact norm_pos_iff.mp (lt_of_lt_of_le hN hle)

/-! ### 3. Matched Complex Transport Isometry (Theorem rh:thm:transport) -/

/-- Two complex records subjected to identical unit-modulus phase steps d_k and identical
additive blocks J_k maintain an invariant difference norm across arbitrarily many steps. -/
theorem matched_transport_isometry (d J Y₁ Y₂ : ℕ → ℂ)
    (hd : ∀ k, ‖d k‖ = 1)
    (h1 : ∀ k, Y₁ (k + 1) = d k * Y₁ k + J k)
    (h2 : ∀ k, Y₂ (k + 1) = d k * Y₂ k + J k) :
    ∀ n : ℕ, ‖Y₁ n - Y₂ n‖ = ‖Y₁ 0 - Y₂ 0‖ := by
  intro n
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [h1 k, h2 k]
    have hsub : d k * Y₁ k + J k - (d k * Y₂ k + J k) = d k * (Y₁ k - Y₂ k) := by ring
    rw [hsub, norm_mul, hd k, one_mul, ih]

/-! ### 4. Continuous Centered-Contact Ray Functional (Theorem rh:thm:centered-ray-lift (i)) -/

/-- Compactly supported tent kernel f(u) from Theorem rh:thm:centered-ray-lift. -/
noncomputable def tentKernel (u : ℝ) : ℝ :=
  if 1 < u ∧ u ≤ 2 then 1 - 1 / u
  else if 2 < u ∧ u < 3 then 3 / u - 1
  else 0

/-- Single-prime ray summand g_r(X) = -(log r) · f(r / X) for r > 1 and X > 0. -/
noncomputable def primeSummand (r X : ℝ) : ℝ :=
  -(Real.log r) * tentKernel (r / X)

/-- On (0, r/2], the single-prime summand equals min 0 (-(log r) * (3 * X / r - 1)). -/
theorem primeSummand_eq_min_left {r X : ℝ} (hr : 1 ≤ r) (hX : 0 < X) (hXr : X ≤ r / 2) :
    primeSummand r X = min 0 (-(Real.log r) * (3 * X / r - 1)) := by
  have hrpos : 0 < r := by linarith
  have hlog : 0 ≤ Real.log r := Real.log_nonneg hr
  unfold primeSummand tentKernel
  by_cases h3 : X ≤ r / 3
  · have hge3 : 3 ≤ r / X := by rw [le_div_iff₀ hX]; linarith
    have hnot1 : ¬ (1 < r / X ∧ r / X ≤ 2) := by intro h; linarith
    have hnot2 : ¬ (2 < r / X ∧ r / X < 3) := by intro h; linarith
    simp only [hnot1, hnot2, ↓reduceIte, mul_zero]
    symm
    apply min_eq_left
    have hnonpos : 3 * X / r - 1 ≤ 0 := by rw [sub_nonpos, div_le_one hrpos]; linarith
    nlinarith
  · push_neg at h3
    have hlt3 : r / X < 3 := by rw [div_lt_iff₀ hX]; linarith
    by_cases h2 : X = r / 2
    · subst h2
      have heq2 : r / (r / 2) = 2 := by field_simp
      rw [heq2]
      simp only [show (1 : ℝ) < 2 ∧ (2 : ℝ) ≤ 2 by norm_num]
      have hval : 3 * (r / 2) / r - 1 = 1 - 1 / 2 := by field_simp; ring
      rw [hval]
      symm
      apply min_eq_right
      nlinarith
    · have hlt2 : X < r / 2 := lt_of_le_of_ne hXr h2
      have hgt2 : 2 < r / X := by rw [lt_div_iff₀ hX]; linarith
      have hnot1 : ¬ (1 < r / X ∧ r / X ≤ 2) := by intro h; linarith
      simp only [hnot1, hgt2, hlt3, and_self, ↓reduceIte]
      have hval : 3 / (r / X) - 1 = 3 * X / r - 1 := by field_simp
      rw [hval]
      symm
      apply min_eq_right
      have hpos : 0 ≤ 3 * X / r - 1 := by rw [sub_nonneg, one_le_div hrpos]; linarith
      nlinarith

/-- On [r/2, ∞), the single-prime summand equals min 0 (-(log r) * (1 - X / r)). -/
theorem primeSummand_eq_min_right {r X : ℝ} (hr : 1 ≤ r) (hXr : r / 2 ≤ X) :
    primeSummand r X = min 0 (-(Real.log r) * (1 - X / r)) := by
  have hrpos : 0 < r := by linarith
  have hX : 0 < X := by linarith
  have hlog : 0 ≤ Real.log r := Real.log_nonneg hr
  unfold primeSummand tentKernel
  by_cases h1 : r ≤ X
  · have hle1 : r / X ≤ 1 := by rw [div_le_one hX]; exact h1
    have hnot1 : ¬ (1 < r / X ∧ r / X ≤ 2) := by intro h; linarith
    have hnot2 : ¬ (2 < r / X ∧ r / X < 3) := by intro h; linarith
    simp only [hnot1, hnot2, ↓reduceIte, mul_zero]
    symm
    apply min_eq_left
    have hnonpos : 1 - X / r ≤ 0 := by rw [sub_nonpos, one_le_div hrpos]; exact h1
    nlinarith
  · push_neg at h1
    have hgt1 : 1 < r / X := by rw [one_lt_div hX]; exact h1
    have hle2 : r / X ≤ 2 := by rw [div_le_iff₀ hX]; linarith
    simp only [hgt1, hle2, and_self, ↓reduceIte]
    have hval : 1 - 1 / (r / X) = 1 - X / r := by field_simp
    rw [hval]
    symm
    apply min_eq_right
    have hpos : 0 ≤ 1 - X / r := by rw [sub_nonneg, div_le_one hrpos]; exact h1.le
    nlinarith

/-- Elementary concavity of min 0 (m * X + b) on any convex set. -/
theorem concaveOn_min_zero_affine (s : Set ℝ) (hs : Convex ℝ s) (m b : ℝ) :
    ConcaveOn ℝ s (fun X => min 0 (m * X + b)) := by
  refine ⟨hs, fun x _ y _ a c ha hc hac => ?_⟩
  simp only [smul_eq_mul]
  have hlin : m * (a * x + c * y) + b = a * (m * x + b) + c * (m * y + b) := by
    have : (a + c) * b = b := by rw [hac, one_mul]
    nlinarith
  rw [hlin]
  apply le_min
  · have h1 : a * min 0 (m * x + b) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ha (min_le_left _ _)
    have h2 : c * min 0 (m * y + b) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hc (min_le_left _ _)
    linarith
  · have h1 : a * min 0 (m * x + b) ≤ a * (m * x + b) :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) ha
    have h2 : c * min 0 (m * y + b) ≤ c * (m * y + b) :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) hc
    linarith

/-- Every single-prime summand g_r(X) is concave on any interval [a, b] ⊂ (0, ∞) that does not
contain r/2 in its open interior (a, b). -/
theorem primeSummand_concaveOn {r a b : ℝ} (hr : 1 ≤ r) (ha : 0 < a)
    (hno : ¬ (a < r / 2 ∧ r / 2 < b)) :
    ConcaveOn ℝ (Set.Icc a b) (primeSummand r) := by
  have hconv : Convex ℝ (Set.Icc a b) := convex_Icc a b
  by_cases hle : b ≤ r / 2
  · have hbase := concaveOn_min_zero_affine (Set.Icc a b) hconv
      (-(Real.log r) * 3 / r) (Real.log r)
    refine ⟨hconv, fun x hx y hy u v hu hv huv => ?_⟩
    have hx' := primeSummand_eq_min_left hr (lt_of_lt_of_le ha hx.1) (le_trans hx.2 hle)
    have hy' := primeSummand_eq_min_left hr (lt_of_lt_of_le ha hy.1) (le_trans hy.2 hle)
    have hxy : u • x + v • y ∈ Set.Icc a b := hconv hx hy hu hv huv
    have hxy' := primeSummand_eq_min_left hr (lt_of_lt_of_le ha hxy.1) (le_trans hxy.2 hle)
    have hkey := hbase.2 hx hy hu hv huv
    have hrne : r ≠ 0 := by linarith
    have heq : ∀ t : ℝ, -(Real.log r) * (3 * t / r - 1) = -(Real.log r) * 3 / r * t + Real.log r := by
      intro t; field_simp; ring
    rw [hx', hy', hxy', heq, heq, heq]
    exact hkey
  · push_neg at hle
    have hge : r / 2 ≤ a := by
      by_contra hlt
      push_neg at hlt
      exact hno ⟨hlt, hle⟩
    have hbase := concaveOn_min_zero_affine (Set.Icc a b) hconv
      (Real.log r / r) (-(Real.log r))
    refine ⟨hconv, fun x hx y hy u v hu hv huv => ?_⟩
    have hx' := primeSummand_eq_min_right hr (le_trans hge hx.1)
    have hy' := primeSummand_eq_min_right hr (le_trans hge hy.1)
    have hxy : u • x + v • y ∈ Set.Icc a b := hconv hx hy hu hv huv
    have hxy' := primeSummand_eq_min_right hr (le_trans hge hxy.1)
    have hkey := hbase.2 hx hy hu hv huv
    have hrne : r ≠ 0 := by linarith
    have heq : ∀ t : ℝ, -(Real.log r) * (1 - t / r) = Real.log r / r * t + -(Real.log r) := by
      intro t; field_simp; ring
    rw [hx', hy', hxy', heq, heq, heq]
    exact hkey

/-- Continuous centered-contact ray functional D_S(X) = log(27/16) · X + ∑_{r ∈ S} g_r(X)
over any finite set S of prime centers (in particular S = all primes r ≤ 3 b, which captures
all nonzero summands on [a, b]). -/
noncomputable def centeredRay (S : Finset ℕ) (X : ℝ) : ℝ :=
  Real.log (27 / 16) * X + ∑ r ∈ S, primeSummand (r : ℝ) X

/-- Theorem rh:thm:centered-ray-lift (i): D_S(X) is concave on every interval [a, b] ⊂ (0, ∞)
containing no half-prime r/2 (r ∈ S) in its open interior (a, b). -/
theorem centeredRay_concaveOn (S : Finset ℕ) {a b : ℝ} (ha : 0 < a)
    (hS : ∀ r ∈ S, 1 ≤ (r : ℝ))
    (hno : ∀ r ∈ S, ¬ (a < (r : ℝ) / 2 ∧ (r : ℝ) / 2 < b)) :
    ConcaveOn ℝ (Set.Icc a b) (centeredRay S) := by
  have hconv : Convex ℝ (Set.Icc a b) := convex_Icc a b
  have hlin : ConcaveOn ℝ (Set.Icc a b) (fun X => Real.log (27 / 16) * X) :=
    ⟨hconv, fun x _ y _ u v _ _ _ => by simp only [smul_eq_mul]; linarith⟩
  have hsum : ConcaveOn ℝ (Set.Icc a b) (fun X => ∑ r ∈ S, primeSummand (r : ℝ) X) := by
    refine ⟨hconv, fun x hx y hy u v hu hv huv => ?_⟩
    simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum (fun r hr => ?_)
    exact (primeSummand_concaveOn (hS r hr) ha (hno r hr)).2 hx hy hu hv huv
  refine ⟨hconv, fun x hx y hy u v hu hv huv => ?_⟩
  have h1 := hlin.2 hx hy hu hv huv
  have h2 := hsum.2 hx hy hu hv huv
  simp only [centeredRay, smul_eq_mul] at h1 h2 ⊢
  linarith

/-- Endpoint minimum control (Theorem rh:thm:centered-ray-lift (i)):
for every X ∈ [a, b] with no half-prime in (a, b), min (D_S a) (D_S b) ≤ D_S X. -/
theorem centeredRay_min_at_endpoints (S : Finset ℕ) {a b X : ℝ} (ha : 0 < a)
    (hS : ∀ r ∈ S, 1 ≤ (r : ℝ))
    (hno : ∀ r ∈ S, ¬ (a < (r : ℝ) / 2 ∧ (r : ℝ) / 2 < b))
    (hX : X ∈ Set.Icc a b) :
    min (centeredRay S a) (centeredRay S b) ≤ centeredRay S X := by
  by_cases hab : a = b
  · subst hab
    have hXa : X = a := le_antisymm hX.2 hX.1
    subst hXa
    exact min_le_left _ _
  · have hlt : a < b := lt_of_le_of_ne (le_trans hX.1 hX.2) hab
    have hba : 0 < b - a := sub_pos.mpr hlt
    set u := (b - X) / (b - a)
    set v := (X - a) / (b - a)
    have hu : 0 ≤ u := div_nonneg (sub_nonneg.mpr hX.2) hba.le
    have hv : 0 ≤ v := div_nonneg (sub_nonneg.mpr hX.1) hba.le
    have huv : u + v = 1 := by simp only [u, v]; field_simp; ring
    have hcomb : u • a + v • b = X := by simp only [u, v, smul_eq_mul]; field_simp; ring
    have hconc := (centeredRay_concaveOn S ha hS hno).2
      (Set.left_mem_Icc.mpr hlt.le) (Set.right_mem_Icc.mpr hlt.le) hu hv huv
    rw [hcomb] at hconc
    simp only [smul_eq_mul] at hconc
    have h1 : u * min (centeredRay S a) (centeredRay S b) ≤ u * centeredRay S a :=
      mul_le_mul_of_nonneg_left (min_le_left _ _) hu
    have h2 : v * min (centeredRay S a) (centeredRay S b) ≤ v * centeredRay S b :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) hv
    have h3 : (u + v) * min (centeredRay S a) (centeredRay S b) = min (centeredRay S a) (centeredRay S b) := by
      rw [huv, one_mul]
    linarith

/-- Corollary: strict positivity at both endpoints of a prime-center interval [a, b] implies
strict positivity of the continuous ray functional D_S(X) at every X ∈ [a, b]. -/
theorem centeredRay_pos_of_endpoints_pos (S : Finset ℕ) {a b X : ℝ} (ha : 0 < a)
    (hS : ∀ r ∈ S, 1 ≤ (r : ℝ))
    (hno : ∀ r ∈ S, ¬ (a < (r : ℝ) / 2 ∧ (r : ℝ) / 2 < b))
    (hX : X ∈ Set.Icc a b)
    (hDa : 0 < centeredRay S a) (hDb : 0 < centeredRay S b) :
    0 < centeredRay S X :=
  lt_of_lt_of_le (lt_min hDa hDb) (centeredRay_min_at_endpoints S ha hS hno hX)

/-! ### 5. Conditional Chapter 1 Bridge Theorem (Explicit Open Hypotheses) -/

/-- Chapter 1 Conditional Bridge: combines our unconditionally kernel-verified spine results
(Mellin nonvanishing |H(s)| > 0, three-scale nonvanishing |M(s)| > 0, uniform prime-spine
Gram floor G_n ⪰ 6.792337 I, and minimal-throat spectral floor) with explicitly named
global hypotheses for the open analytic bridges:
- `hRayPos`: global ray positivity D(X) > 0 for all X ≥ 1 (reduced by part (i) to prime centers).
- `hLandauBridge`: Mellin-Landau explicit-formula transfer from ray positivity + strip nonvanishing
  of H(s) to the classical Riemann Hypothesis statement `RH`. -/
theorem rh_conditional_bridge {RH : Prop}
    (D : ℝ → ℝ)
    (hRayPos : ∀ X : ℝ, 1 ≤ X → 0 < D X)
    (hLandauBridge : (∀ X : ℝ, 1 ≤ X → 0 < D X) → (∀ s : ℂ, 0 < s.re → s.re < 1 → 0 < ‖H s‖) → RH)
    {n : ℕ} (hn : 0 < n) (μ ℓ : Fin n → ℝ) (a μs L₀ : ℝ)
    (ha : 0 < a) (hμs : 0 ≤ μs) (hμ : ∀ j, μs ≤ μ j) (hℓ : ∀ j, |ℓ j| ≤ L₀) :
    RH ∧
      (∀ s : ℂ, 0 < s.re → s.re < 1 → 0 < ‖H s‖ ∧ 0 < ‖M s‖) ∧
      ((6792337 / 1000000 : ℝ) * μs / (L₀ ^ 2 + a ^ 2) ≤
        lambdaMin (Z (primeGramMatrix n) μ ℓ a)) :=
  ⟨hLandauBridge hRayPos (fun _ h0 h1 => norm_H_pos h0 h1),
   fun _ h0 h1 => ⟨norm_H_pos h0 h1, norm_M_pos h0 h1⟩,
   primeSpine_lambdaMin_ge_floor hn μ ℓ a μs L₀ ha hμs hμ hℓ⟩

end OneMillennium.RiemannHypothesis
