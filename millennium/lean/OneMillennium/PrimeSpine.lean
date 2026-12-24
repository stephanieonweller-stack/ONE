import Mathlib

/-!
# Prime-spine Gram operator and Minimal-Throat Centered-Contact operator
(ONE ~ Millennium, Ch. 4 eq. ym:eq:gram-form, Theorems ym:thm:contact-floor and ym:thm:green-inverse;
 Ch. 1, Theorem rh:thm:throat-prime-spine)

Finite-dimensional algebraic statements, for an arbitrary sequence p : ℕ → ℝ. In the source p is the
ordered prime sequence. Index convention (0-based): `p j` means p_{j+1} and `u j` means u_{j+1}.
-/

namespace OneMillennium.Spine

open Finset

/-- Contact coordinate b_k = p_{k+1} u_k - p_{k-1} u_{k-1}, with u extended by zero (u_0 = 0). -/
def contact (p : ℕ → ℝ) (u : ℕ → ℝ) (k : ℕ) : ℝ :=
  p (k + 1) * u k - (if k = 0 then 0 else p (k - 1) * u (k - 1))

/-- Shifted sequence: shifted u j = u_{j-1}, with u_{-1} = 0. -/
def shift (u : ℕ → ℝ) : ℕ → ℝ := fun j => if j = 0 then 0 else u (j - 1)

/-- Quadratic form of the symmetric tridiagonal Gram matrix with diagonal p_j^2 + p_{j+1}^2 and
off-diagonal -p_{j-1} p_{j+1} (eq. ym:eq:gram-form), on vectors supported in {1,…,N}. -/
def gramQuad (p : ℕ → ℝ) (N : ℕ) (u : ℕ → ℝ) : ℝ :=
  (∑ j ∈ range N, (p j ^ 2 + p (j + 1) ^ 2) * u j ^ 2) -
    2 * ∑ j ∈ range (N - 1), p j * p (j + 2) * u j * u (j + 1)

theorem contact_eq (p u : ℕ → ℝ) (k : ℕ) :
    contact p u k = p (k + 1) * u k - p (k - 1) * shift u k := by
  unfold contact shift
  by_cases hk : k = 0
  · subst hk; simp
  · simp [hk]

/-- eq. ym:eq:gram-form: ⟨u, G_N u⟩ = Σ_k b_k^2, for u supported in {0,…,N-1}. -/
theorem gram_form (p : ℕ → ℝ) (N : ℕ) (u : ℕ → ℝ) (hsupp : ∀ k, N ≤ k → u k = 0) :
    (∑ k ∈ range (N + 2), contact p u k ^ 2) = gramQuad p N u := by
  -- expand the squares
  have hexp : (∑ k ∈ range (N + 2), contact p u k ^ 2) =
      (∑ k ∈ range (N + 2), p (k + 1) ^ 2 * u k ^ 2) +
      (∑ k ∈ range (N + 2), p (k - 1) ^ 2 * shift u k ^ 2) -
      2 * ∑ k ∈ range (N + 2), p (k + 1) * p (k - 1) * u k * shift u k := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [contact_eq]; ring
  rw [hexp]
  -- restrict ranges using the support hypothesis
  have hu : ∀ k, N ≤ k → u k = 0 := hsupp
  have hA : (∑ k ∈ range (N + 2), p (k + 1) ^ 2 * u k ^ 2) =
      ∑ k ∈ range N, p (k + 1) ^ 2 * u k ^ 2 := by
    symm
    apply Finset.sum_subset
    · intro x hx; simp only [mem_range] at hx ⊢; omega
    · intro x _ hx; simp only [mem_range, not_lt] at hx; rw [hu x hx]; ring
  have hB : (∑ k ∈ range (N + 2), p (k - 1) ^ 2 * shift u k ^ 2) =
      ∑ k ∈ range N, p k ^ 2 * u k ^ 2 := by
    -- shift index: term k corresponds to u (k-1)
    rw [Finset.sum_range_succ']
    simp only [shift, Nat.succ_ne_zero, if_false, Nat.succ_sub_one, Nat.zero_sub]
    simp only [if_true]
    have : (∑ k ∈ range (N + 1), p (k + 1 - 1) ^ 2 * u k ^ 2) = ∑ k ∈ range N, p k ^ 2 * u k ^ 2 := by
      rw [Finset.sum_range_succ]
      simp only [Nat.add_sub_cancel]
      rw [hu N le_rfl]; ring
    simp only [Nat.add_sub_cancel] at this
    rw [this]; ring
  have hC : (∑ k ∈ range (N + 2), p (k + 1) * p (k - 1) * u k * shift u k) =
      ∑ j ∈ range (N - 1), p j * p (j + 2) * u j * u (j + 1) := by
    rw [Finset.sum_range_succ']
    simp only [shift, Nat.succ_ne_zero, if_false, Nat.succ_sub_one]
    simp only [if_true, mul_zero, Nat.zero_sub]
    rw [add_zero]
    -- sum over k in range (N+1) of p(k+2) p k u(k+1) u k
    have hsub : (∑ k ∈ range (N + 1), p (k + 1 + 1) * p (k + 1 - 1) * u (k + 1) * u k) =
        ∑ k ∈ range (N - 1), p (k + 1 + 1) * p (k + 1 - 1) * u (k + 1) * u k := by
      symm
      apply Finset.sum_subset
      · intro x hx; simp only [mem_range] at hx ⊢; omega
      · intro x hx hx'
        simp only [mem_range, not_lt] at hx hx'
        have : u (x + 1) = 0 := hu (x + 1) (by omega)
        rw [this]; ring
    simp only [Nat.add_sub_cancel] at hsub
    rw [hsub]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    ring
  rw [hA, hB, hC]
  unfold gramQuad
  rw [← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl (fun k _ => ?_)
  ring


/-! ### Green inverse (Theorem ym:thm:green-inverse), finite algebraic core -/

/-- (By)_k = (1 / (p_k p_{k+1})) Σ_{i=1}^{k} p_i y_i, in 0-based indexing. -/
noncomputable def green (p : ℕ → ℝ) (y : ℕ → ℝ) (k : ℕ) : ℝ :=
  (∑ i ∈ range (k + 1), p i * y i) / (p k * p (k + 1))

/-- The contact map applied to By recovers y: T (B y) = y, when the relevant primes are nonzero. -/
theorem contact_green (p : ℕ → ℝ) (y : ℕ → ℝ) (hp : ∀ j, p j ≠ 0) (k : ℕ) :
    contact p (green p y) k = y k := by
  rw [contact_eq]
  unfold green shift
  by_cases hk : k = 0
  · subst hk
    simp only [if_true, zero_add, Finset.sum_range_one]
    have h0 := hp 0
    have h1 := hp 1
    field_simp
    ring
  · simp only [hk, if_false]
    rw [Finset.sum_range_succ]
    have h1 := hp k
    have h2 := hp (k + 1)
    have h3 := hp (k - 1)
    have hk1 : k - 1 + 1 = k := by omega
    rw [hk1]
    field_simp
    ring


end OneMillennium.Spine
