import Mathlib

/-!
# Centered Contact Catenoid Charge (ONE ~ Millennium, Ch. 1, Theorem rh:thm:catenoid-charge)

Theorem: Let s = 1/2 + i gamma (gamma > 0) be a simple centered zero of eta, so M0 = eta(s) = 0,
M = -eta'(s) != 0, r = |M| > 0.  Match |M| to the meridian speed of the minimal catenoid throat
Phi(u,v) = r(cosh v cos u, cosh v sin u, v).  Then K_tr = |F'(s)|^2 + Re(F''(s) conj(F(s)))
determines G_comp = K_tr / |C(s)|^2 = |M|^2 = r^2 > 0.

Lean statement: the hypotheses are exactly the source hypotheses, expressed through the
product rule for F = C * eta (which holds whenever C and eta are complex-differentiable at s).
-/

namespace OneMillennium.Catenoid

open Complex

/-- Algebraic core of the catenoid charge theorem.
`Fs, F', F''` stand for the values of F, F', F'' at the zero s.
`hF`, `hF'` are the product rule for F = C eta (value and first derivative). -/
theorem catenoid_charge
    (etas etap Cs C' Fs F' F'' : ℂ)
    (hzero : etas = 0) (hsimple : etap ≠ 0)
    (hC : Cs ≠ 0)
    (hF : Fs = Cs * etas)
    (hF' : F' = C' * etas + Cs * etap) :
    let M := -etap
    let Ktr := ‖F'‖ ^ 2 + (F'' * (starRingEnd ℂ) Fs).re
    Fs = 0 ∧ M ≠ 0 ∧ 0 < ‖M‖ ∧
      Ktr = ‖Cs‖ ^ 2 * ‖M‖ ^ 2 ∧
      Ktr / ‖Cs‖ ^ 2 = ‖M‖ ^ 2 ∧
      0 < Ktr / ‖Cs‖ ^ 2 := by
  intro M Ktr
  have hFs : Fs = 0 := by rw [hF, hzero, mul_zero]
  have hF'v : F' = -(Cs * M) := by rw [hF', hzero, mul_zero, zero_add]; simp [M]
  have hM : M ≠ 0 := neg_ne_zero.mpr hsimple
  have hK : Ktr = ‖Cs‖ ^ 2 * ‖M‖ ^ 2 := by
    show ‖F'‖ ^ 2 + (F'' * (starRingEnd ℂ) Fs).re = _
    rw [hFs, map_zero, mul_zero, Complex.zero_re, add_zero, hF'v, norm_neg, norm_mul, mul_pow]
  refine ⟨hFs, hM, norm_pos_iff.mpr hM, hK, ?_, ?_⟩
  · rw [hK]; field_simp
  · rw [hK]; positivity

/-- The same statement derived from complex differentiability: if C and eta are differentiable at s,
eta(s) = 0, eta'(s) != 0 and C(s) != 0, then the completed transverse curvature charge is |M|^2 > 0. -/
theorem catenoid_charge_of_differentiable (Cc eta : ℂ → ℂ) (s : ℂ)
    (hCd : DifferentiableAt ℂ Cc s) (hetad : DifferentiableAt ℂ eta s)
    (hzero : eta s = 0) (hsimple : deriv eta s ≠ 0) (hC : Cc s ≠ 0) :
    let F := fun z => Cc z * eta z
    let M := -deriv eta s
    let Ktr := ‖deriv F s‖ ^ 2 + (deriv (deriv F) s * (starRingEnd ℂ) (F s)).re
    Ktr / ‖Cc s‖ ^ 2 = ‖M‖ ^ 2 ∧ 0 < Ktr / ‖Cc s‖ ^ 2 := by
  intro F M Ktr
  have hF : F s = Cc s * eta s := rfl
  have hF' : deriv F s = deriv Cc s * eta s + Cc s * deriv eta s := deriv_mul hCd hetad
  have h := catenoid_charge (eta s) (deriv eta s) (Cc s) (deriv Cc s) (F s) (deriv F s)
    (deriv (deriv F) s) hzero hsimple hC hF hF'
  exact ⟨h.2.2.2.2.1, h.2.2.2.2.2⟩

/-! ### Catenoid geometry: the meridian speed at the waist equals r. -/

/-- The minimal catenoid throat Phi(u,v) = r (cosh v cos u, cosh v sin u, v). -/
noncomputable def Phi (r u v : ℝ) : ℝ × ℝ × ℝ :=
  (r * Real.cosh v * Real.cos u, r * Real.cosh v * Real.sin u, r * v)

/-- The v-derivative of Phi, componentwise. -/
noncomputable def dPhi_dv (r u v : ℝ) : ℝ × ℝ × ℝ :=
  (r * Real.sinh v * Real.cos u, r * Real.sinh v * Real.sin u, r)

theorem hasDerivAt_Phi_v (r u v : ℝ) :
    HasDerivAt (fun t => (Phi r u t).1) (dPhi_dv r u v).1 v ∧
    HasDerivAt (fun t => (Phi r u t).2.1) (dPhi_dv r u v).2.1 v ∧
    HasDerivAt (fun t => (Phi r u t).2.2) (dPhi_dv r u v).2.2 v := by
  refine ⟨?_, ?_, ?_⟩
  · have := ((Real.hasDerivAt_cosh v).const_mul r).mul_const (Real.cos u)
    simpa [Phi, dPhi_dv] using this
  · have := ((Real.hasDerivAt_cosh v).const_mul r).mul_const (Real.sin u)
    simpa [Phi, dPhi_dv] using this
  · have := (hasDerivAt_id v).const_mul r
    simpa [Phi, dPhi_dv] using this

/-- ‖∂_v Phi(u, 0)‖ = |r|: along the meridian at the waist the speed is the waist radius. -/
theorem waist_speed (r u : ℝ) :
    Real.sqrt ((dPhi_dv r u 0).1 ^ 2 + (dPhi_dv r u 0).2.1 ^ 2 + (dPhi_dv r u 0).2.2 ^ 2)
      = |r| := by
  simp only [dPhi_dv, Real.sinh_zero, mul_zero, zero_mul]
  rw [show (0:ℝ) ^ 2 + 0 ^ 2 + r ^ 2 = r ^ 2 by ring, Real.sqrt_sq_eq_abs]

/-- The waist circle of the catenoid has radius |r|. -/
theorem waist_radius (r u : ℝ) :
    Real.sqrt ((Phi r u 0).1 ^ 2 + (Phi r u 0).2.1 ^ 2 + (Phi r u 0).2.2 ^ 2) = |r| := by
  simp only [Phi, Real.cosh_zero, mul_one, mul_zero]
  rw [show (r * Real.cos u) ^ 2 + (r * Real.sin u) ^ 2 + (0:ℝ) ^ 2 = r ^ 2 by
    nlinarith [Real.sin_sq_add_cos_sq u]]
  exact Real.sqrt_sq_eq_abs r

end OneMillennium.Catenoid
