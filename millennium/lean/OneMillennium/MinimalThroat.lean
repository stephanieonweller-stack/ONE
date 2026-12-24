import Mathlib

/-!
# Native Minimal-Throat and Prime-Spine Riemann Theorem (ONE ~ Millennium, Ch. 1,
# Theorem rh:thm:throat-prime-spine)

Z_{n,a} := W_a D_n^{1/2} G_n D_n^{1/2} W_a,  W_a = diag(R_j^{-1}), R_j = sqrt(ℓ_j^2 + a^2),
D_n = diag(μ(q_j)).

The source assumes G_n ⪰ c I_n (c = 6.7923378519, from Theorem ym:thm:contact-floor) and
μ(q_j) ≥ μ_* > 0, |ℓ_j| ≤ L₀.  Those are kept as explicit hypotheses here: the first rests on a
7,980-minor integer replay, the second on a finite numerical check.
-/

namespace OneMillennium.Throat

open Finset Matrix

variable {n : ℕ}

/-- The diagonal scaling (D^{1/2} W_a)_{jj} = sqrt(μ_j) / R_j, R_j = sqrt(ℓ_j^2 + a^2). -/
noncomputable def scale (μ ℓ : Fin n → ℝ) (a : ℝ) (j : Fin n) : ℝ :=
  Real.sqrt (μ j) / Real.sqrt (ℓ j ^ 2 + a ^ 2)

/-- The Minimal-Throat Prime-Spine Centered-Contact Operator, as the congruence A G A with
A = D^{1/2} W_a diagonal. -/
noncomputable def Z (G : Matrix (Fin n) (Fin n) ℝ) (μ ℓ : Fin n → ℝ) (a : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal (scale μ ℓ a) * G * Matrix.diagonal (scale μ ℓ a)

/-- Quadratic form x ↦ xᵀ M x. -/
def qf (M : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : ℝ := x ⬝ᵥ (M *ᵥ x)

theorem qf_Z (G : Matrix (Fin n) (Fin n) ℝ) (μ ℓ : Fin n → ℝ) (a : ℝ) (v : Fin n → ℝ) :
    qf (Z G μ ℓ a) v = qf G (fun j => scale μ ℓ a j * v j) := by
  unfold qf Z
  have hsym : (Matrix.diagonal (scale μ ℓ a))ᵀ = Matrix.diagonal (scale μ ℓ a) :=
    Matrix.diagonal_transpose _
  simp only [← Matrix.mulVec_mulVec]
  have hd : Matrix.diagonal (scale μ ℓ a) *ᵥ v = fun j => scale μ ℓ a j * v j := by
    ext j; simp [Matrix.mulVec_diagonal]
  rw [hd]
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsym, hd]

theorem scale_sq {μj ℓj a : ℝ} (hμ : 0 ≤ μj) (hR : 0 < ℓj ^ 2 + a ^ 2) :
    (Real.sqrt μj / Real.sqrt (ℓj ^ 2 + a ^ 2)) ^ 2 = μj / (ℓj ^ 2 + a ^ 2) := by
  rw [div_pow, Real.sq_sqrt hμ, Real.sq_sqrt hR.le]

/-- (i) Uniform Critical-Line Spectral Floor, in quadratic-form (Rayleigh) form:
vᵀ Z v ≥ (c μ_* / (L₀² + a²)) ‖v‖². -/
theorem spectral_floor (G : Matrix (Fin n) (Fin n) ℝ) (μ ℓ : Fin n → ℝ) (a c μs L₀ : ℝ)
    (ha : 0 < a) (hc : 0 ≤ c) (hμs : 0 ≤ μs)
    (hG : ∀ u : Fin n → ℝ, c * ∑ j, u j ^ 2 ≤ qf G u)
    (hμ : ∀ j, μs ≤ μ j) (hℓ : ∀ j, |ℓ j| ≤ L₀) (v : Fin n → ℝ) :
    c * μs / (L₀ ^ 2 + a ^ 2) * ∑ j, v j ^ 2 ≤ qf (Z G μ ℓ a) v := by
  rw [qf_Z]
  have hμ0 : ∀ j, 0 ≤ μ j := fun j => le_trans hμs (hμ j)
  have hR : ∀ j, 0 < ℓ j ^ 2 + a ^ 2 := fun j => by positivity
  have hden : 0 < L₀ ^ 2 + a ^ 2 := by positivity
  calc c * μs / (L₀ ^ 2 + a ^ 2) * ∑ j, v j ^ 2
      = ∑ j, c * (μs / (L₀ ^ 2 + a ^ 2) * v j ^ 2) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun j _ => ?_); ring
    _ ≤ ∑ j, c * (scale μ ℓ a j * v j) ^ 2 := by
        refine Finset.sum_le_sum (fun j _ => ?_)
        apply mul_le_mul_of_nonneg_left _ hc
        unfold scale
        rw [mul_pow, scale_sq (hμ0 j) (hR j)]
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        rw [div_le_div_iff₀ hden (hR j)]
        have h1 : ℓ j ^ 2 ≤ L₀ ^ 2 := by
          have := hℓ j; nlinarith [abs_nonneg (ℓ j), sq_abs (ℓ j)]
        have h2 := hμ j
        nlinarith [sq_nonneg (ℓ j), sq_nonneg a, sq_nonneg L₀]
    _ = c * ∑ j, (scale μ ℓ a j * v j) ^ 2 := by rw [Finset.mul_sum]
    _ ≤ qf G (fun j => scale μ ℓ a j * v j) := hG _

/-- (ii) Exact Centered-Contact Determinant Law:
det Z = det G · Π μ_j / (ℓ_j² + a²). -/
theorem det_law (G : Matrix (Fin n) (Fin n) ℝ) (μ ℓ : Fin n → ℝ) (a : ℝ)
    (ha : 0 < a) (hμ : ∀ j, 0 ≤ μ j) :
    (Z G μ ℓ a).det = G.det * ∏ j, μ j / (ℓ j ^ 2 + a ^ 2) := by
  unfold Z
  simp only [Matrix.det_mul, Matrix.det_diagonal]
  have : (∏ j, scale μ ℓ a j) * G.det * ∏ j, scale μ ℓ a j =
      G.det * ∏ j, scale μ ℓ a j ^ 2 := by
    rw [Finset.prod_pow]; ring
  rw [this]
  congr 1
  refine Finset.prod_congr rfl (fun j _ => ?_)
  exact scale_sq (hμ j) (by positivity)

/-- (ii), lower bound: det Z ≥ (c μ_* / (L₀² + a²))^n when det G ≥ c^n. -/
theorem det_lower (G : Matrix (Fin n) (Fin n) ℝ) (μ ℓ : Fin n → ℝ) (a c μs L₀ : ℝ)
    (ha : 0 < a) (hc : 0 ≤ c) (hμs : 0 ≤ μs)
    (hdetG : c ^ n ≤ G.det)
    (hμ : ∀ j, μs ≤ μ j) (hℓ : ∀ j, |ℓ j| ≤ L₀) :
    (c * μs / (L₀ ^ 2 + a ^ 2)) ^ n ≤ (Z G μ ℓ a).det := by
  have hμ0 : ∀ j, 0 ≤ μ j := fun j => le_trans hμs (hμ j)
  rw [det_law G μ ℓ a ha hμ0]
  have hden : 0 < L₀ ^ 2 + a ^ 2 := by positivity
  have hprod : (μs / (L₀ ^ 2 + a ^ 2)) ^ n ≤ ∏ j, μ j / (ℓ j ^ 2 + a ^ 2) := by
    rw [div_pow]
    rw [show μs ^ n = ∏ _j : Fin n, μs by simp, show (L₀ ^ 2 + a ^ 2) ^ n = ∏ _j : Fin n, (L₀ ^ 2 + a ^ 2) by simp,
      Finset.prod_div_distrib]
    conv_rhs => rw [← Finset.prod_div_distrib]
    conv_lhs => rw [← Finset.prod_div_distrib]
    refine Finset.prod_le_prod (fun j _ => by positivity) (fun j _ => ?_)
    rw [div_le_div_iff₀ hden (by positivity)]
    have h1 : ℓ j ^ 2 ≤ L₀ ^ 2 := by
      have := hℓ j; nlinarith [abs_nonneg (ℓ j), sq_abs (ℓ j)]
    nlinarith [hμ j, sq_nonneg a]
  have hGpos : 0 ≤ G.det := le_trans (by positivity) hdetG
  calc (c * μs / (L₀ ^ 2 + a ^ 2)) ^ n = c ^ n * (μs / (L₀ ^ 2 + a ^ 2)) ^ n := by
        rw [← mul_pow]; congr 1; ring
    _ ≤ G.det * ∏ j, μ j / (ℓ j ^ 2 + a ^ 2) := by
        apply mul_le_mul hdetG hprod (by positivity) hGpos

/-! ### (iii) Critical-waist curvature maximum and monotone throat-pinch stiffening -/

/-- Shell curvature excess: a⁻² - (ℓ² + a²)⁻¹ = ℓ² / (a² (ℓ² + a²)) > 0 for ℓ ≠ 0. -/
theorem curvature_excess (ℓ a : ℝ) (ha : 0 < a) :
    1 / a ^ 2 - 1 / (ℓ ^ 2 + a ^ 2) = ℓ ^ 2 / (a ^ 2 * (ℓ ^ 2 + a ^ 2)) := by
  have h1 : (0:ℝ) < ℓ ^ 2 + a ^ 2 := by positivity
  field_simp
  ring

theorem curvature_excess_pos (ℓ a : ℝ) (ha : 0 < a) (hℓ : ℓ ≠ 0) :
    0 < 1 / a ^ 2 - 1 / (ℓ ^ 2 + a ^ 2) := by
  rw [curvature_excess ℓ a ha]
  have : 0 < ℓ ^ 2 := by positivity
  positivity

/-- The shell curvature R⁻² = (ℓ² + a²)⁻¹ has its unique strict global maximum at the waist ℓ = 0. -/
theorem waist_curvature_max (ℓ a : ℝ) (ha : 0 < a) :
    1 / (ℓ ^ 2 + a ^ 2) ≤ 1 / a ^ 2 := by
  apply one_div_le_one_div_of_le (by positivity)
  nlinarith [sq_nonneg ℓ]

/-- The lower-bound floor Δ_RH(a) = c μ_* / (L₀² + a²) is strictly decreasing in a > 0
(equivalently, strictly increasing as the throat contracts a ↓ 0), for c μ_* > 0. -/
theorem floor_strict_anti (c μs L₀ : ℝ) (h : 0 < c * μs) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    c * μs / (L₀ ^ 2 + b ^ 2) < c * μs / (L₀ ^ 2 + a ^ 2) := by
  apply div_lt_div_of_pos_left h (by positivity)
  nlinarith

/-- Strict monotonicity of log det Z_{n,a} as the throat contracts, under det G > 0 and μ_j > 0:
for 0 < a' < a, log det Z_{n,a} < log det Z_{n,a'}. -/
theorem logdet_strict_mono (G : Matrix (Fin n) (Fin n) ℝ) (μ ℓ : Fin n → ℝ)
    (hn : 0 < n) (hG : 0 < G.det) (hμ : ∀ j, 0 < μ j) {a' a : ℝ} (ha' : 0 < a') (hlt : a' < a) :
    Real.log (Z G μ ℓ a).det < Real.log (Z G μ ℓ a').det := by
  have ha : 0 < a := lt_trans ha' hlt
  rw [det_law G μ ℓ a ha (fun j => (hμ j).le), det_law G μ ℓ a' ha' (fun j => (hμ j).le)]
  have hp : ∀ b : ℝ, 0 < b → 0 < ∏ j, μ j / (ℓ j ^ 2 + b ^ 2) := fun b hb =>
    Finset.prod_pos (fun j _ => div_pos (hμ j) (by positivity))
  apply Real.log_lt_log (mul_pos hG (hp a ha))
  apply mul_lt_mul_of_pos_left _ hG
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine Finset.prod_lt_prod (fun j _ => div_pos (hμ j) (by positivity)) (fun j _ => ?_) ?_
  · apply div_le_div_of_nonneg_left (hμ j).le (by positivity)
    nlinarith
  · exact ⟨⟨0, hn⟩, Finset.mem_univ _, by
      apply div_lt_div_of_pos_left (hμ _)
      · positivity
      · nlinarith⟩

/-- Rayleigh-type strict monotonicity of the quadratic form of Z as the throat contracts:
for v ≠ 0 and 0 < a' < a, vᵀ Z_{n,a} v < vᵀ Z_{n,a'} v whenever G ⪰ c I with c > 0... 
We prove the weaker, always-valid statement for the diagonal weights: each weight
μ_j/(ℓ_j²+a²) strictly increases as a decreases (μ_j > 0). -/
theorem weight_strict_mono (μj ℓj : ℝ) (hμ : 0 < μj) {a' a : ℝ} (ha' : 0 < a') (hlt : a' < a) :
    μj / (ℓj ^ 2 + a ^ 2) < μj / (ℓj ^ 2 + a' ^ 2) := by
  apply div_lt_div_of_pos_left hμ (by positivity)
  nlinarith


/-! ### Minimum Rayleigh eigenvalue λ_min(M) and strict throat-pinch monotonicity -/

/-- The unit Euclidean sphere in ℝⁿ (encoded as ∑ j, v j ^ 2 = 1). -/
def UnitSphere (n : ℕ) : Set (Fin n → ℝ) := { v | ∑ j, v j ^ 2 = 1 }

/-- Minimum Rayleigh quotient λ_min(M) = inf_{‖v‖=1} vᵀ M v.
For any real symmetric (Hermitian) matrix M, this equals its minimum eigenvalue. -/
noncomputable def lambdaMin (M : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  sInf ((fun v => qf M v) '' UnitSphere n)

theorem unitSphere_nonempty (hn : 0 < n) : (UnitSphere n).Nonempty := by
  refine ⟨Pi.single ⟨0, hn⟩ (1 : ℝ), ?_⟩
  simp [UnitSphere, Pi.single_apply]

theorem continuous_qf (M : Matrix (Fin n) (Fin n) ℝ) : Continuous (qf M) := by
  unfold qf
  simp only [dotProduct, Matrix.mulVec]
  fun_prop

theorem isCompact_unitSphere (n : ℕ) : IsCompact (UnitSphere n) := by
  rw [Metric.isCompact_iff_isClosed_bounded]
  constructor
  · have hcont : Continuous (fun v : Fin n → ℝ => ∑ j, v j ^ 2) := by fun_prop
    exact isClosed_eq hcont continuous_const
  · rw [Metric.isBounded_iff_subset_closedBall (0 : Fin n → ℝ)]
    refine ⟨1, fun v hv => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by norm_num)]
    intro j
    have hle : v j ^ 2 ≤ ∑ i, v i ^ 2 :=
      Finset.single_le_sum (fun i _ => sq_nonneg (v i)) (Finset.mem_univ j)
    rw [hv] at hle
    rw [Real.norm_eq_abs]
    nlinarith [sq_abs (v j), abs_nonneg (v j)]

/-- On ℝⁿ (n > 0), λ_min(M) is attained at some unit vector v₀. -/
theorem exists_unit_eq_lambdaMin (hn : 0 < n) (M : Matrix (Fin n) (Fin n) ℝ) :
    ∃ v₀ ∈ UnitSphere n, qf M v₀ = lambdaMin M ∧ ∀ v ∈ UnitSphere n, lambdaMin M ≤ qf M v := by
  obtain ⟨v₀, hv₀, hmin⟩ :=
    (isCompact_unitSphere n).exists_isMinOn (unitSphere_nonempty hn) (continuous_qf M).continuousOn
  have hle : ∀ v ∈ UnitSphere n, qf M v₀ ≤ qf M v := fun v hv => hmin hv
  have heq : lambdaMin M = qf M v₀ := by
    apply le_antisymm
    · exact csInf_le ⟨qf M v₀, by rintro _ ⟨v, hv, rfl⟩; exact hle v hv⟩ ⟨v₀, hv₀, rfl⟩
    · exact le_csInf ⟨qf M v₀, v₀, hv₀, rfl⟩ (by rintro _ ⟨v, hv, rfl⟩; exact hle v hv)
  exact ⟨v₀, hv₀, heq.symm, fun v hv => heq ▸ hle v hv⟩

/-- Scaling inequality: λ_min(M) · ‖v‖² ≤ vᵀ M v for every vector v ∈ ℝⁿ (n > 0). -/
theorem lambdaMin_mul_le_qf (hn : 0 < n) (M : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) :
    lambdaMin M * (∑ j, v j ^ 2) ≤ qf M v := by
  by_cases hv : ∑ j, v j ^ 2 = 0
  · have hv0 : v = 0 := by
      ext j
      have hle : v j ^ 2 ≤ ∑ i, v i ^ 2 :=
        Finset.single_le_sum (fun i _ => sq_nonneg (v i)) (Finset.mem_univ j)
      rw [hv] at hle
      have hvj : v j ^ 2 = 0 := le_antisymm hle (sq_nonneg (v j))
      exact sq_eq_zero_iff.mp hvj
    subst hv0
    simp [qf]
  · have hpos : 0 < ∑ j, v j ^ 2 :=
      lt_of_le_of_ne (Finset.sum_nonneg (fun j _ => sq_nonneg (v j))) (Ne.symm hv)
    set r := Real.sqrt (∑ j, v j ^ 2)
    have hr : 0 < r := Real.sqrt_pos.mpr hpos
    set u : Fin n → ℝ := fun j => v j / r
    have hu : u ∈ UnitSphere n := by
      simp only [UnitSphere, Set.mem_setOf_eq, u, div_pow, ← Finset.sum_div, r, Real.sq_sqrt hpos.le]
      exact div_self (ne_of_gt hpos)
    obtain ⟨_, _, _, hle⟩ := exists_unit_eq_lambdaMin hn M
    have h1 : lambdaMin M ≤ qf M u := hle u hu
    have hqf : qf M u = qf M v / (∑ j, v j ^ 2) := by
      unfold qf
      have hmv : M *ᵥ u = (1 / r) • (M *ᵥ v) := by
        ext i; simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, u, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun j _ => ?_); ring
      rw [hmv, dotProduct_smul, smul_eq_mul]
      have hdu : u ⬝ᵥ (M *ᵥ v) = (1 / r) * (v ⬝ᵥ (M *ᵥ v)) := by
        simp only [dotProduct, u, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun j _ => ?_); ring
      rw [hdu, ← mul_assoc]
      have hr2 : (1 / r) * (1 / r) = 1 / (∑ j, v j ^ 2) := by
        rw [one_div_mul_one_div, ← sq, Real.sq_sqrt hpos.le]
      rw [hr2]; ring
    rw [hqf, le_div_iff₀ hpos] at h1
    exact h1

/-- Uniform Critical-Line Spectral Floor stated directly for λ_min(Z_{n,a}):
λ_min(Z_{n,a}) ≥ c · μ_* / (L₀² + a²). -/
theorem lambdaMin_ge_floor (hn : 0 < n) (G : Matrix (Fin n) (Fin n) ℝ) (μ ℓ : Fin n → ℝ)
    (a c μs L₀ : ℝ) (ha : 0 < a) (hc : 0 ≤ c) (hμs : 0 ≤ μs)
    (hG : ∀ u : Fin n → ℝ, c * ∑ j, u j ^ 2 ≤ qf G u)
    (hμ : ∀ j, μs ≤ μ j) (hℓ : ∀ j, |ℓ j| ≤ L₀) :
    c * μs / (L₀ ^ 2 + a ^ 2) ≤ lambdaMin (Z G μ ℓ a) := by
  obtain ⟨v₀, hv₀, heq, _⟩ := exists_unit_eq_lambdaMin hn (Z G μ ℓ a)
  rw [← heq]
  have h := spectral_floor G μ ℓ a c μs L₀ ha hc hμs hG hμ hℓ v₀
  rw [hv₀, mul_one] at h
  exact h

/-- Strict monotonicity of λ_min(Z_{n,a}) as the throat contracts (0 < a' < a):
λ_min(Z_{n,a}) < λ_min(Z_{n,a'}) whenever G ⪰ c I (c > 0) and μ_j > 0. -/
theorem lambdaMin_strict_mono (hn : 0 < n) (G : Matrix (Fin n) (Fin n) ℝ) (μ ℓ : Fin n → ℝ)
    (c : ℝ) (hc : 0 < c) (hG : ∀ u : Fin n → ℝ, c * ∑ j, u j ^ 2 ≤ qf G u)
    (hμ : ∀ j, 0 < μ j) {a' a : ℝ} (ha' : 0 < a') (hlt : a' < a) :
    lambdaMin (Z G μ ℓ a) < lambdaMin (Z G μ ℓ a') := by
  have ha : 0 < a := lt_trans ha' hlt
  obtain ⟨v₁, hv₁, heq₁, _⟩ := exists_unit_eq_lambdaMin hn (Z G μ ℓ a')
  -- Define w_j = (scale(a')_j / scale(a)_j) * v₁_j so scale(a)_j * w_j = scale(a')_j * v₁_j.
  set w : Fin n → ℝ := fun j => (scale μ ℓ a' j / scale μ ℓ a j) * v₁ j
  have hscale_pos : ∀ b : ℝ, 0 < b → ∀ j, 0 < scale μ ℓ b j := fun b hb j =>
    div_pos (Real.sqrt_pos.mpr (hμ j)) (Real.sqrt_pos.mpr (by positivity))
  have hsw : (fun j => scale μ ℓ a j * w j) = (fun j => scale μ ℓ a' j * v₁ j) := by
    ext j
    simp only [w]
    have hpos : scale μ ℓ a j ≠ 0 := ne_of_gt (hscale_pos a ha j)
    field_simp
  have hqf_eq : qf (Z G μ ℓ a) w = lambdaMin (Z G μ ℓ a') := by
    rw [qf_Z, hsw, ← qf_Z, heq₁]
  -- Ratio (scale(a')_j / scale(a)_j)² = (ℓ_j² + a²) / (ℓ_j² + a'²) > 1 for every j.
  have hratio : ∀ j, 1 < (scale μ ℓ a' j / scale μ ℓ a j) ^ 2 := by
    intro j
    rw [div_pow, scale, scale,
      scale_sq (hμ j).le (by positivity), scale_sq (hμ j).le (by positivity)]
    have hμj : μ j ≠ 0 := ne_of_gt (hμ j)
    have h1 : 0 < ℓ j ^ 2 + a' ^ 2 := by positivity
    have h2 : 0 < ℓ j ^ 2 + a ^ 2 := by positivity
    rw [div_div_div_eq, mul_comm (μ j) (ℓ j ^ 2 + a ^ 2),
      mul_div_mul_right _ _ hμj, one_lt_div h1]
    nlinarith
  -- Hence ‖w‖² > ‖v₁‖² = 1.
  have hw_gt : 1 < ∑ j, w j ^ 2 := by
    have h1 : ∑ j, v₁ j ^ 2 = 1 := hv₁
    have hex : ∃ j₀ : Fin n, 0 < v₁ j₀ ^ 2 := by
      by_contra hcon
      push_neg at hcon
      have hzero : ∑ j, v₁ j ^ 2 = 0 :=
        Finset.sum_eq_zero (fun j _ => le_antisymm (hcon j) (sq_nonneg (v₁ j)))
      linarith
    obtain ⟨j₀, hj₀⟩ := hex
    rw [← h1]
    refine Finset.sum_lt_sum (fun j _ => ?_) ⟨j₀, Finset.mem_univ j₀, ?_⟩
    · simp only [w, mul_pow]
      nlinarith [hratio j, sq_nonneg (v₁ j)]
    · simp only [w, mul_pow]
      nlinarith [hratio j₀]
  have hw_pos : 0 < ∑ j, w j ^ 2 := by linarith
  -- Also λ_min(Z_{n,a'}) > 0 since G ⪰ c I and c > 0.
  have hlam_pos : 0 < lambdaMin (Z G μ ℓ a') := by
    rw [← heq₁, qf_Z]
    have h1 : c * ∑ j, (scale μ ℓ a' j * v₁ j) ^ 2 ≤ qf G (fun j => scale μ ℓ a' j * v₁ j) := hG _
    have hsum_pos : 0 < ∑ j, (scale μ ℓ a' j * v₁ j) ^ 2 := by
      have hex : ∃ j₀ : Fin n, 0 < v₁ j₀ ^ 2 := by
        by_contra hcon
        push_neg at hcon
        have hzero : ∑ j, v₁ j ^ 2 = 0 :=
          Finset.sum_eq_zero (fun j _ => le_antisymm (hcon j) (sq_nonneg (v₁ j)))
        have : (1 : ℝ) = 0 := hv₁.symm.trans hzero
        norm_num at this
      obtain ⟨j₀, hj₀⟩ := hex
      refine lt_of_lt_of_le ?_ (Finset.single_le_sum
        (fun j _ => sq_nonneg (scale μ ℓ a' j * v₁ j)) (Finset.mem_univ j₀))
      rw [mul_pow]
      exact mul_pos (sq_pos_of_pos (hscale_pos a' ha' j₀)) hj₀
    linarith [mul_pos hc hsum_pos]
  have hle := lambdaMin_mul_le_qf hn (Z G μ ℓ a) w
  rw [hqf_eq] at hle
  nlinarith

end OneMillennium.Throat

