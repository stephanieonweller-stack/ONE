import Mathlib

/-!
# Triune Codon coupling γ\*, prime-spine arithmetic, persistent +1
# (ONE ~ Millennium, Ch. 1, eqs. rh:eq:gamma-star, rh:eq:passage and surrounding text)
-/

namespace OneMillennium.Coupling

/-- The golden ratio φ = (1 + √5)/2. -/
noncomputable def phi : ℝ := (1 + Real.sqrt 5) / 2

theorem sq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)

theorem phi_pos : 0 < phi := by
  unfold phi; positivity

theorem phi_sq : phi ^ 2 = phi + 1 := by
  unfold phi; nlinarith [sq5]

/-- γ\* = 2 / (2/φ + 2/3). -/
noncomputable def gammaStar : ℝ := 2 / (2 / phi + 2 / 3)

/-- γ\* = 3φ / (3 + φ). -/
theorem gammaStar_eq_phi : gammaStar = 3 * phi / (3 + phi) := by
  unfold gammaStar
  have hp := phi_pos
  field_simp

/-- γ\* = 3(1 + 3√5)/22. -/
theorem gammaStar_eq_sqrt : gammaStar = 3 * (1 + 3 * Real.sqrt 5) / 22 := by
  rw [gammaStar_eq_phi]
  have hp := phi_pos
  have hden : 3 + phi ≠ 0 := by positivity
  rw [div_eq_div_iff hden (by norm_num)]
  unfold phi
  nlinarith [sq5]

/-- Rational enclosure of the decimal expansion γ\* = 1.051118718068… -/
theorem gammaStar_decimal :
    (1051118718068 : ℝ) / 10 ^ 12 < gammaStar ∧ gammaStar < (1051118718069 : ℝ) / 10 ^ 12 := by
  rw [gammaStar_eq_sqrt]
  have h1 : (2.2360679774997 : ℝ) < Real.sqrt 5 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h2 : Real.sqrt 5 < (2.2360679775 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  constructor
  · by_contra hc
    push_neg at hc
    rw [div_le_iff₀ (by norm_num)] at hc
    norm_num at hc
    linarith [h1]
  · by_contra hc
    push_neg at hc
    rw [le_div_iff₀ (by norm_num)] at hc
    norm_num at hc
    linarith [h2]

/-- Stage capacities P_N = Σ_{j=0}^{N} q_j² of the ordered prime spine q = 2, 3, 5, 7, … -/
def primes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23]

def stageCapacity (N : ℕ) : ℕ := ((primes.take (N + 1)).map (fun q => q ^ 2)).sum

theorem P1 : stageCapacity 1 = 13 := by decide
theorem P2 : stageCapacity 2 = 38 := by decide
theorem P2_eq : stageCapacity 2 = stageCapacity 1 + 5 ^ 2 := by decide

/-- Persistent unit +1: the contact phasor e^{ix} returns to +1 at completion of the first turn
x = 2π. -/
theorem persistent_unit : Complex.exp (2 * Real.pi * Complex.I) = 1 := Complex.exp_two_pi_mul_I

/-- The centered phases (φ₂, φ₃) = (-6π/13, 4π/13) give the contact coordinate
x = 2φ₃ - 3φ₂ = 2π. -/
theorem contact_coordinate_first_turn :
    2 * (4 * Real.pi / 13) - 3 * (-(6 * Real.pi / 13)) = 2 * Real.pi := by ring

/-- The inherited contact at the admission of q₂ = 5: if φ₃ = 4π/13 and φ₅ = 0 then
3φ₅ - 5φ₃ = -20π/13.  The source text does not define φ₅ at this point; the displayed
equation together with φ₃ = 4π/13 forces φ₅ = 0 (next theorem). -/
theorem inherited_contact (φ₅ φ₃ : ℝ) (h5 : φ₅ = 0) (h3 : φ₃ = 4 * Real.pi / 13) :
    3 * φ₅ - 5 * φ₃ = -(20 * Real.pi / 13) := by
  rw [h5, h3]; ring

theorem inherited_contact_forces_phi5_zero (φ₅ φ₃ : ℝ) (h3 : φ₃ = 4 * Real.pi / 13)
    (hc : 3 * φ₅ - 5 * φ₃ = -(20 * Real.pi / 13)) : φ₅ = 0 := by
  rw [h3] at hc; linarith

/-- The inherited contact is nonzero. -/
theorem inherited_contact_ne_zero : -(20 * Real.pi / 13) ≠ 0 := by
  have := Real.pi_pos; intro h; nlinarith

/-- Static first-contact prefix recovery R_N(0) = (1 - 4/P_N)/9 evaluated at P₁ = 13 and P₂ = 38. -/
theorem prefix_recovery_values :
    (1 - 4 / (stageCapacity 1 : ℚ)) / 9 = 1 / 13 ∧ (1 - 4 / (stageCapacity 2 : ℚ)) / 9 = 1 / 9 * (17 / 19) := by
  rw [P1, P2]; norm_num

end OneMillennium.Coupling
