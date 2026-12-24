import Mathlib

/-!
# Three-Scale Mellin Kernel Nonvanishing
(ONE ~ Millennium, Ch. 1, Theorem rh:thm:centered-ray-lift (ii) and
 Theorem rh:thm:throat-prime-spine (iv))

The three-scale Mellin kernel is
  H(s) = (1 - 2 * 2^s + 3^s) / (s * (s - 1)).
We prove H(s) ≠ 0 and 0 < ‖H(s)‖ throughout the open critical strip 0 < Re(s) < 1,
using strict concavity of x ↦ x^σ on (0, ∞) for σ ∈ (0, 1) to get 1 + 3^σ < 2 * 2^σ,
followed by the triangle inequality ‖1 + 3^s‖ ≤ 1 + 3^σ < 2 * 2^σ = ‖2 * 2^s‖.
-/

namespace OneMillennium.Mellin

open Complex Real

/-- The three-scale Mellin kernel H(s) = (1 - 2 · 2^s + 3^s) / (s (s - 1)). -/
noncomputable def H (s : ℂ) : ℂ :=
  (1 - 2 * (2 : ℂ) ^ s + (3 : ℂ) ^ s) / (s * (s - 1))

/-- Strict concavity of x ↦ x^σ for σ ∈ (0, 1) gives 1 + 3^σ < 2 · 2^σ. -/
theorem one_add_three_rpow_lt_two_mul_two_rpow {σ : ℝ} (h0 : 0 < σ) (h1 : σ < 1) :
    1 + (3 : ℝ) ^ σ < 2 * (2 : ℝ) ^ σ := by
  have hsc : StrictConcaveOn ℝ (Set.Ici (0 : ℝ)) (fun x : ℝ => x ^ σ) :=
    Real.strictConcaveOn_rpow h0 h1
  have hmid := hsc.2 (show (1 : ℝ) ∈ Set.Ici (0 : ℝ) by norm_num)
    (show (3 : ℝ) ∈ Set.Ici (0 : ℝ) by norm_num)
    (by norm_num) (show (0 : ℝ) < 1 / 2 by norm_num) (show (0 : ℝ) < 1 / 2 by norm_num)
    (by norm_num)
  simp only [smul_eq_mul, Real.one_rpow] at hmid
  have h2 : (1 / 2 : ℝ) * 1 + (1 / 2 : ℝ) * 3 = 2 := by norm_num
  rw [h2] at hmid
  linarith

/-- The numerator 1 - 2 · 2^s + 3^s does not vanish on 0 < Re(s) < 1. -/
theorem H_num_ne_zero {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1) :
    1 - 2 * (2 : ℂ) ^ s + (3 : ℂ) ^ s ≠ 0 := by
  intro heq
  have h2eq : 2 * (2 : ℂ) ^ s = 1 + (3 : ℂ) ^ s := by
    linear_combination -heq
  have hnorm_eq : ‖2 * (2 : ℂ) ^ s‖ = ‖1 + (3 : ℂ) ^ s‖ := congrArg norm h2eq
  have htri : ‖1 + (3 : ℂ) ^ s‖ ≤ ‖(1 : ℂ)‖ + ‖(3 : ℂ) ^ s‖ := norm_add_le _ _
  have h2norm : ‖2 * (2 : ℂ) ^ s‖ = 2 * (2 : ℝ) ^ s.re := by
    rw [norm_mul, Complex.norm_ofNat, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num)]
  have h3norm : ‖(3 : ℂ) ^ s‖ = (3 : ℝ) ^ s.re := by
    rw [show (3 : ℂ) = ((3 : ℝ) : ℂ) by norm_num, Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num)]
  have hlt : 1 + (3 : ℝ) ^ s.re < 2 * (2 : ℝ) ^ s.re :=
    one_add_three_rpow_lt_two_mul_two_rpow h0 h1
  rw [h2norm] at hnorm_eq
  rw [norm_one, h3norm] at htri
  linarith

/-- The denominator s(s - 1) does not vanish on 0 < Re(s) < 1. -/
theorem H_den_ne_zero {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1) :
    s * (s - 1) ≠ 0 := by
  apply mul_ne_zero
  · intro hs; rw [hs, Complex.zero_re] at h0; exact lt_irrefl 0 h0
  · intro hs
    have : s = 1 := sub_eq_zero.mp hs
    rw [this, Complex.one_re] at h1
    exact lt_irrefl 1 h1

/-- Nonvanishing of the three-scale Mellin kernel on the open critical strip 0 < Re(s) < 1. -/
theorem H_ne_zero {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1) : H s ≠ 0 := by
  unfold H
  exact div_ne_zero (H_num_ne_zero h0 h1) (H_den_ne_zero h0 h1)

/-- Strict positivity of |H(s)| throughout the open critical strip 0 < Re(s) < 1. -/
theorem norm_H_pos {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1) : 0 < ‖H s‖ :=
  norm_pos_iff.mpr (H_ne_zero h0 h1)

end OneMillennium.Mellin
