import Mathlib
import OneMillennium.PrimeSpine
import OneMillennium.MinimalThroat

/-!
# Uniform Prime-Spine Contact Floor G_N ⪰ c I for ALL N
(ONE ~ Millennium, Ch. 4, Theorem ym:thm:contact-floor)

We prove:
1. Prime gaps: for p_k = Nat.nth Nat.Prime k (0-based: p_0 = 2, p_1 = 3, p_2 = 5, …),
   every k ≥ 1 satisfies p_{k+1} - p_k ≥ 2, and every k ≥ 2 satisfies p_{k+1} - p_{k-1} ≥ 4.
2. Analytic tail lower bound (eq. ym:eq:tail-bound): for any cutoff J ≥ 2, M ≥ J, and u with u M = 0,
     ∑_{k=J}^{M} b_k² ≥ 9 ∑_{k=J}^{M-1} u_k² - 3 p_{J-1} u_{J-1}².
3. Head lower bound via completing-the-square (LDLᵀ / Cholesky pivot certificate):
   if positive rational/real pivots r_0, …, r_{J-1} > 0 satisfy
     r_0 ≤ headDiag_0 - c,   e_j² ≤ (headDiag_j - c - r_j) · r_{j-1}  (1 ≤ j < J),
   then the J×J boundary-corrected head form minus c·‖u‖² is ≥ 0.
4. Combining (2) and (3) gives gramQuad primeR N u ≥ c · ∑_{j<N} u_j² for ALL N : ℕ
   (whenever c ≤ 9).
-/

namespace OneMillennium.GramFloor

open Finset OneMillennium.Spine

/-- The 0-based sequence of prime numbers: primeSeq 0 = 2, primeSeq 1 = 3, primeSeq 2 = 5, … -/
noncomputable def primeSeq (k : ℕ) : ℕ := Nat.nth Nat.Prime k

/-- Real-valued prime sequence. -/
noncomputable def primeR (k : ℕ) : ℝ := (primeSeq k : ℝ)

theorem primeSeq_prime (k : ℕ) : Nat.Prime (primeSeq k) :=
  Nat.nth_mem_of_infinite Nat.infinite_setOf_prime k

theorem primeSeq_strictMono : StrictMono primeSeq :=
  Nat.nth_strictMono Nat.infinite_setOf_prime

theorem primeSeq_zero : primeSeq 0 = 2 := by
  unfold primeSeq
  rw [Nat.nth_zero]
  exact le_antisymm (Nat.sInf_le Nat.prime_two) (le_csInf ⟨2, Nat.prime_two⟩ (fun p hp => hp.two_le))

theorem primeSeq_odd {k : ℕ} (hk : 1 ≤ k) : Odd (primeSeq k) := by
  have hp : Nat.Prime (primeSeq k) := primeSeq_prime k
  have hgt : 2 < primeSeq k := by
    rw [← primeSeq_zero]
    exact primeSeq_strictMono (by omega)
  exact hp.odd_of_ne_two (by omega)

theorem primeSeq_gap1 {k : ℕ} (hk : 1 ≤ k) : primeSeq k + 2 ≤ primeSeq (k + 1) := by
  have h1 : Odd (primeSeq k) := primeSeq_odd hk
  have h2 : Odd (primeSeq (k + 1)) := primeSeq_odd (by omega)
  have hlt : primeSeq k < primeSeq (k + 1) := primeSeq_strictMono (by omega)
  rcases h1 with ⟨a, ha⟩
  rcases h2 with ⟨b, hb⟩
  omega

theorem primeSeq_gap2 {k : ℕ} (hk : 2 ≤ k) : primeSeq (k - 1) + 4 ≤ primeSeq (k + 1) := by
  have h1 : primeSeq (k - 1) + 2 ≤ primeSeq k := by
    have := primeSeq_gap1 (k := k - 1) (by omega)
    rwa [show k - 1 + 1 = k by omega] at this
  have h2 : primeSeq k + 2 ≤ primeSeq (k + 1) := primeSeq_gap1 (by omega)
  omega

theorem primeR_nonneg (k : ℕ) : 0 ≤ primeR k := Nat.cast_nonneg _

theorem primeR_gap {k : ℕ} (hk : 2 ≤ k) :
    2 ≤ primeR (k + 1) - primeR k ∧ 4 ≤ primeR (k + 1) - primeR (k - 1) := by
  unfold primeR
  have h1 : primeSeq k + 2 ≤ primeSeq (k + 1) := primeSeq_gap1 (by omega)
  have h2 : primeSeq (k - 1) + 4 ≤ primeSeq (k + 1) := primeSeq_gap2 hk
  constructor
  · have : (primeSeq k : ℝ) + 2 ≤ (primeSeq (k + 1) : ℝ) := by exact_mod_cast h1
    linarith
  · have : (primeSeq (k - 1) : ℝ) + 4 ≤ (primeSeq (k + 1) : ℝ) := by exact_mod_cast h2
    linarith

/-! ### Analytic tail lower bound (eq. ym:eq:tail-bound) -/

/-- Termwise lower bound on contact(p, u, k)² for k ≥ 1 and p(k-1) ≥ 0. -/
theorem contact_sq_ge (p u : ℕ → ℝ) {k : ℕ} (hk : 1 ≤ k) (hp : 0 ≤ p (k - 1)) :
    (6 * p (k + 1) - 9 - 3 * p (k - 1)) * u k ^ 2 - 3 * p (k - 1) * u (k - 1) ^ 2
      ≤ contact p u k ^ 2 := by
  have hne : k ≠ 0 := by omega
  have hcb : contact p u k = p (k + 1) * u k - p (k - 1) * u (k - 1) := by
    simp [contact, hne]
  rw [hcb]
  have h1 : 0 ≤ (p (k + 1) * u k - p (k - 1) * u (k - 1) - 3 * u k) ^ 2 := sq_nonneg _
  have h2 : 0 ≤ 3 * p (k - 1) * (u (k - 1) - u k) ^ 2 := by positivity
  nlinarith

/-- Summed tail lower bound (eq. ym:eq:tail-bound):
for J ≥ 2, M ≥ J, and u with u M = 0,
  9 · ∑_{k ∈ [J, M)} u_k² - 3 p_{J-1} u_{J-1}² ≤ ∑_{k ∈ [J, M+1)} b_k². -/
theorem tail_lower_bound (p u : ℕ → ℝ) {J M : ℕ} (hJ : 2 ≤ J) (hJM : J ≤ M)
    (hp_nn : ∀ k, 0 ≤ p k)
    (hgap : ∀ k, J ≤ k → 2 ≤ p (k + 1) - p k ∧ 4 ≤ p (k + 1) - p (k - 1))
    (huM : u M = 0) :
    9 * (∑ k ∈ Ico J M, u k ^ 2) - 3 * p (J - 1) * u (J - 1) ^ 2
      ≤ ∑ k ∈ Ico J (M + 1), contact p u k ^ 2 := by
  have hterm : ∑ k ∈ Ico J (M + 1),
      ((6 * p (k + 1) - 9 - 3 * p (k - 1)) * u k ^ 2 - 3 * p (k - 1) * u (k - 1) ^ 2)
      ≤ ∑ k ∈ Ico J (M + 1), contact p u k ^ 2 := by
    refine Finset.sum_le_sum (fun k hk => ?_)
    rw [mem_Ico] at hk
    exact contact_sq_ge p u (by omega) (hp_nn (k - 1))
  have hsplit : ∑ k ∈ Ico J (M + 1),
      ((6 * p (k + 1) - 9 - 3 * p (k - 1)) * u k ^ 2 - 3 * p (k - 1) * u (k - 1) ^ 2)
      = (∑ k ∈ Ico J M, (6 * p (k + 1) - 9 - 3 * p (k - 1) - 3 * p k) * u k ^ 2)
        - 3 * p (J - 1) * u (J - 1) ^ 2 := by
    rw [Finset.sum_sub_distrib]
    have hA : ∑ k ∈ Ico J (M + 1), (6 * p (k + 1) - 9 - 3 * p (k - 1)) * u k ^ 2 =
        ∑ k ∈ Ico J M, (6 * p (k + 1) - 9 - 3 * p (k - 1)) * u k ^ 2 := by
      rw [Finset.sum_Ico_succ_top hJM, huM]
      ring
    have hB : ∑ k ∈ Ico J (M + 1), 3 * p (k - 1) * u (k - 1) ^ 2 =
        3 * p (J - 1) * u (J - 1) ^ 2 + ∑ k ∈ Ico J M, 3 * p k * u k ^ 2 := by
      rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : J < M + 1)]
      congr 1
      refine Finset.sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
      · intro k hk; simp only [mem_Ico] at hk ⊢; omega
      · intro k1 hk1 k2 hk2 heq; simp only [mem_Ico] at hk1 hk2; dsimp at heq; omega
      · intro j hj; simp only [mem_Ico] at hj; exact ⟨j + 1, mem_Ico.mpr ⟨by omega, by omega⟩, by dsimp⟩
      · intro k _; rfl
    rw [hA, hB]
    have hsub : (∑ k ∈ Ico J M, (6 * p (k + 1) - 9 - 3 * p (k - 1)) * u k ^ 2) -
        ∑ k ∈ Ico J M, 3 * p k * u k ^ 2 =
        ∑ k ∈ Ico J M, (6 * p (k + 1) - 9 - 3 * p (k - 1) - 3 * p k) * u k ^ 2 := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun k _ => by ring)
    linarith
  have hge9 : 9 * (∑ k ∈ Ico J M, u k ^ 2) ≤
      ∑ k ∈ Ico J M, (6 * p (k + 1) - 9 - 3 * p (k - 1) - 3 * p k) * u k ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun k hk => ?_)
    rw [mem_Ico] at hk
    obtain ⟨hg1, hg2⟩ := hgap k hk.1
    nlinarith [sq_nonneg (u k)]
  linarith

/-! ### Head form expansion and completing-the-square (LDLᵀ pivot) criterion -/

/-- The J-entry boundary-corrected diagonal of the head matrix:
a_j = p_j² + p_{j+1}² for j < J - 1, and a_{J-1} = p_J² - 3 p_{J-1}. -/
def headDiag (p : ℕ → ℝ) (J j : ℕ) : ℝ :=
  if j + 1 = J then p J ^ 2 - 3 * p (J - 1) else p j ^ 2 + p (j + 1) ^ 2

/-- Identity for the boundary-corrected head quadratic form:
∑_{k < J} b_k² - 3 p_{J-1} u_{J-1}² = ∑_{j < J} headDiag(p, J, j) u_j² - 2 ∑_{j < J-1} p_j p_{j+2} u_j u_{j+1}. -/
theorem head_form_eq (p u : ℕ → ℝ) {J : ℕ} (hJ : 1 ≤ J) :
    (∑ k ∈ range J, contact p u k ^ 2) - 3 * p (J - 1) * u (J - 1) ^ 2 =
      (∑ j ∈ range J, headDiag p J j * u j ^ 2) -
        2 * ∑ j ∈ range (J - 1), p j * p (j + 2) * u j * u (j + 1) := by
  have hexp : ∑ k ∈ range J, contact p u k ^ 2 =
      (∑ k ∈ range J, p (k + 1) ^ 2 * u k ^ 2) +
      (∑ k ∈ range J, p (k - 1) ^ 2 * shift u k ^ 2) -
      2 * ∑ k ∈ range J, p (k + 1) * p (k - 1) * u k * shift u k := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun k _ => by rw [contact_eq]; ring)
  rw [hexp]
  have hB : ∑ k ∈ range J, p (k - 1) ^ 2 * shift u k ^ 2 =
      ∑ j ∈ range (J - 1), p j ^ 2 * u j ^ 2 := by
    obtain ⟨m, rfl⟩ : ∃ m, J = m + 1 := ⟨J - 1, by omega⟩
    rw [Finset.sum_range_succ']
    simp [shift]
  have hC : ∑ k ∈ range J, p (k + 1) * p (k - 1) * u k * shift u k =
      ∑ j ∈ range (J - 1), p j * p (j + 2) * u j * u (j + 1) := by
    obtain ⟨m, rfl⟩ : ∃ m, J = m + 1 := ⟨J - 1, by omega⟩
    rw [Finset.sum_range_succ']
    simp only [shift, Nat.succ_ne_zero, if_false, Nat.succ_sub_one, if_true, mul_zero, add_zero]
    refine Finset.sum_congr rfl (fun j _ => by ring)
  rw [hB, hC]
  obtain ⟨m, rfl⟩ : ∃ m, J = m + 1 := ⟨J - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  rw [Finset.sum_range_succ (fun k => p (k + 1) ^ 2 * u k ^ 2),
    Finset.sum_range_succ (fun j => headDiag p (m + 1) j * u j ^ 2)]
  have hlast : headDiag p (m + 1) m = p (m + 1) ^ 2 - 3 * p m := by
    simp [headDiag]
  have hinit : ∑ j ∈ range m, headDiag p (m + 1) j * u j ^ 2 =
      (∑ j ∈ range m, p (j + 1) ^ 2 * u j ^ 2) + ∑ j ∈ range m, p j ^ 2 * u j ^ 2 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    rw [mem_range] at hj
    have hne : j ≠ m := by omega
    simp [headDiag, hne]; ring
  rw [hlast, hinit]
  ring

/-- Completing-the-square (LDLᵀ pivot) positivity for any symmetric tridiagonal form:
if r_0, …, r_{m-1} > 0 satisfy r_0 ≤ d_0 and e_j² ≤ (d_j - r_j) r_{j-1} for 1 ≤ j < m,
then ∑_{j<m} d_j u_j² - 2 ∑_{j<m-1} e_{j+1} u_j u_{j+1} ≥ r_{m-1} u_{m-1}². -/
theorem tridiag_ldl_lower (d e r u : ℕ → ℝ) :
    ∀ m : ℕ, 1 ≤ m →
      (∀ j < m, 0 < r j) →
      r 0 ≤ d 0 →
      (∀ j, 1 ≤ j → j < m → e j ^ 2 ≤ (d j - r j) * r (j - 1)) →
      r (m - 1) * u (m - 1) ^ 2 ≤
        (∑ j ∈ range m, d j * u j ^ 2) - 2 * ∑ j ∈ range (m - 1), e (j + 1) * u j * u (j + 1) := by
  intro m
  induction m with
  | zero => intro h; omega
  | succ k ih =>
    intro _ hrpos hr0 hstep
    cases k with
    | zero =>
      simp
      nlinarith [sq_nonneg (u 0)]
    | succ k' =>
      have hk : 1 ≤ k' + 1 := by omega
      have hprev := ih hk (fun j hj => hrpos j (by omega)) hr0
        (fun j hj1 hj2 => hstep j hj1 (by omega))
      simp only [Nat.add_sub_cancel] at hprev ⊢
      rw [Finset.sum_range_succ (fun j => d j * u j ^ 2),
        Finset.sum_range_succ (fun j => e (j + 1) * u j * u (j + 1))]
      have hcond := hstep (k' + 1) (by omega) (by omega)
      simp only [Nat.add_sub_cancel] at hcond
      have hrk : 0 < r k' := hrpos k' (by omega)
      have hsq : 0 ≤ r k' * u k' ^ 2 - 2 * e (k' + 1) * u k' * u (k' + 1) +
          (d (k' + 1) - r (k' + 1)) * u (k' + 1) ^ 2 := by
        have hmul : 0 ≤ r k' * (r k' * u k' ^ 2 - 2 * e (k' + 1) * u k' * u (k' + 1) +
            (d (k' + 1) - r (k' + 1)) * u (k' + 1) ^ 2) := by
          have h1 : 0 ≤ (r k' * u k' - e (k' + 1) * u (k' + 1)) ^ 2 := sq_nonneg _
          nlinarith [sq_nonneg (u (k' + 1))]
        nlinarith
      linarith

/-- Master uniform Gram floor theorem (for ALL N : ℕ):
given any cutoff J ≥ 2, constant c ≤ 9, and positive pivots r_0, …, r_{J-1} > 0 certifying
the J×J boundary-corrected head matrix minus c I, we have
  c · ∑_{j<N} u_j² ≤ gramQuad primeR N u
for EVERY N : ℕ and EVERY u : ℕ → ℝ supported in {0, …, N-1}. -/
theorem gramQuad_floor_all_N {J : ℕ} (hJ : 2 ≤ J) {c : ℝ} (hc9 : c ≤ 9)
    (r : ℕ → ℝ) (hrpos : ∀ j < J, 0 < r j)
    (hr0 : r 0 ≤ headDiag primeR J 0 - c)
    (hstep : ∀ j, 1 ≤ j → j < J →
      (primeR (j - 1) * primeR (j + 1)) ^ 2 ≤ (headDiag primeR J j - c - r j) * r (j - 1)) :
    ∀ N : ℕ, ∀ u : ℕ → ℝ, (∀ k, N ≤ k → u k = 0) →
      c * (∑ j ∈ range N, u j ^ 2) ≤ gramQuad primeR N u := by
  intro N u hsupp
  set M := max N J
  have hNM : N ≤ M := le_max_left N J
  have hJM : J ≤ M := le_max_right N J
  have huM : u M = 0 := hsupp M hNM
  have hgram : gramQuad primeR N u = ∑ k ∈ range (M + 1), contact primeR u k ^ 2 := by
    rw [← gram_form primeR N u hsupp]
    have hzero : ∀ k, N + 1 ≤ k → contact primeR u k ^ 2 = 0 := by
      intro k hk
      have h1 : u k = 0 := hsupp k (by omega)
      have h2 : u (k - 1) = 0 := hsupp (k - 1) (by omega)
      simp [contact, h1, h2]
    have hA : ∑ k ∈ range (N + 2), contact primeR u k ^ 2 =
        ∑ k ∈ range (N + 1), contact primeR u k ^ 2 := by
      rw [Finset.sum_range_succ, hzero (N + 1) le_rfl, add_zero]
    have hB : ∑ k ∈ range (M + 1), contact primeR u k ^ 2 =
        ∑ k ∈ range (N + 1), contact primeR u k ^ 2 := by
      symm
      apply Finset.sum_subset
      · intro k hk; rw [mem_range] at hk ⊢; omega
      · intro k _ hk; rw [mem_range, not_lt] at hk; exact hzero k hk
    rw [hA, hB]
  rw [hgram]
  have hsplit_b : ∑ k ∈ range (M + 1), contact primeR u k ^ 2 =
      (∑ k ∈ range J, contact primeR u k ^ 2) + ∑ k ∈ Ico J (M + 1), contact primeR u k ^ 2 := by
    rw [← Finset.sum_range_add_sum_Ico _ (by omega : J ≤ M + 1)]
  rw [hsplit_b]
  have htail := tail_lower_bound primeR u hJ hJM primeR_nonneg
    (fun k hk => primeR_gap (by omega)) huM
  have hhead_id := head_form_eq primeR u (by omega : 1 ≤ J)
  have hldl := tridiag_ldl_lower (fun j => headDiag primeR J j - c)
    (fun j => primeR (j - 1) * primeR (j + 1)) r u J (by omega) hrpos hr0 hstep
  have hldl_nn : 0 ≤ r (J - 1) * u (J - 1) ^ 2 :=
    mul_nonneg (hrpos (J - 1) (by omega)).le (sq_nonneg _)
  have hhead_rew : (∑ j ∈ range J, (headDiag primeR J j - c) * u j ^ 2) -
      2 * ∑ j ∈ range (J - 1), primeR (j + 1 - 1) * primeR (j + 1 + 1) * u j * u (j + 1) =
      (∑ k ∈ range J, contact primeR u k ^ 2) - 3 * primeR (J - 1) * u (J - 1) ^ 2 -
        c * ∑ j ∈ range J, u j ^ 2 := by
    have h1 : ∑ j ∈ range J, (headDiag primeR J j - c) * u j ^ 2 =
        (∑ j ∈ range J, headDiag primeR J j * u j ^ 2) - c * ∑ j ∈ range J, u j ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun j _ => by ring)
    have h2 : ∑ j ∈ range (J - 1), primeR (j + 1 - 1) * primeR (j + 1 + 1) * u j * u (j + 1) =
        ∑ j ∈ range (J - 1), primeR j * primeR (j + 2) * u j * u (j + 1) := by
      refine Finset.sum_congr rfl (fun j _ => by simp only [Nat.add_sub_cancel])
    rw [h1, h2]
    linarith [hhead_id]
  have hhead : c * ∑ j ∈ range J, u j ^ 2 ≤
      (∑ k ∈ range J, contact primeR u k ^ 2) - 3 * primeR (J - 1) * u (J - 1) ^ 2 := by
    linarith
  have htail_c : c * ∑ j ∈ Ico J M, u j ^ 2 ≤ 9 * ∑ j ∈ Ico J M, u j ^ 2 := by
    apply mul_le_mul_of_nonneg_right hc9
    exact Finset.sum_nonneg (fun j _ => sq_nonneg _)
  have hsum_u : ∑ j ∈ range N, u j ^ 2 = (∑ j ∈ range J, u j ^ 2) + ∑ j ∈ Ico J M, u j ^ 2 := by
    rw [Finset.sum_range_add_sum_Ico _ hJM]
    apply Finset.sum_subset
    · intro k hk; rw [mem_range] at hk ⊢; omega
    · intro k _ hk; rw [mem_range, not_lt] at hk; rw [hsupp k hk]; ring
  rw [hsum_u, mul_add]
  linarith

end OneMillennium.GramFloor
