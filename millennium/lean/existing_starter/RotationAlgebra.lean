import Mathlib

namespace Lantern

/-- The numerator of the N-step orbit on a single Fourier mode. -/
theorem geometricOrbit (w : ℂ) (N : ℕ) :
    (1 - w) * (Finset.range N).sum (fun k => w ^ k) = 1 - w ^ N := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
    ring

/-- In real coordinates this is |1-u*w|² = (1-u)² + u*|1-w|² for |w|=1. -/
theorem dampedDistance (u x y : ℝ) (unit : x ^ 2 + y ^ 2 = 1) :
    (1-u*x)^2 + (u*y)^2 = (1-u)^2 + u*((1-x)^2 + y^2) := by
  linear_combination (u^2-u) * unit

#print axioms geometricOrbit
#print axioms dampedDistance
end Lantern
