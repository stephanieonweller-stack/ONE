import Mathlib

/-!
# Eight-channel U(16) prime-phase walls and Walsh-Hadamard parity
# (ONE ~ Millennium, Ch. 1, Theorem rh:thm:u16-walls, and Theorem rh:thm:throat-prime-spine (iv))
-/

namespace OneMillennium.U16

open Finset

/-- The eight odd residues U(16) = (Z/16Z)^x = {1,3,5,7,9,11,13,15}, indexed by k. -/
def res (k : Fin 8) : ℕ := 2 * k.val + 1

/-- Exponent alpha(r) in r = 3^alpha (-1)^beta mod 16. -/
def alpha (k : Fin 8) : ℕ :=
  match k.val with
  | 0 => 0  -- r = 1
  | 1 => 1  -- r = 3
  | 2 => 3  -- r = 5
  | 3 => 2  -- r = 7
  | 4 => 2  -- r = 9
  | 5 => 3  -- r = 11
  | 6 => 1  -- r = 13
  | _ => 0  -- r = 15

/-- Exponent beta(r). -/
def beta (k : Fin 8) : ℕ :=
  match k.val with
  | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 1 | 4 => 0 | 5 => 0 | 6 => 1 | _ => 1

/-- Every odd residue is a unit mod 16, and |U(16)| = 8. -/
theorem residues_units : ∀ k : Fin 8, Nat.Coprime (res k) 16 := by decide

/-- g = 3 has order 4: 3^1 = 3, 3^2 = 9, 3^3 = 11, 3^4 = 1 (mod 16). -/
theorem order_of_three : 3 ^ 1 % 16 = 3 ∧ 3 ^ 2 % 16 = 9 ∧ 3 ^ 3 % 16 = 11 ∧ 3 ^ 4 % 16 = 1 := by
  decide

/-- h = -1 = 15 has order 2. -/
theorem order_of_minus_one : (15 : ℕ) % 16 = 15 ∧ 15 ^ 2 % 16 = 1 := by decide

/-- Unique representation r = 3^alpha(r) (-1)^beta(r) (mod 16). -/
theorem representation : ∀ k : Fin 8, 3 ^ alpha k * 15 ^ beta k % 16 = res k := by decide

/-- The coordinates (alpha, beta) are all distinct and exhaust Z/4 x Z/2. -/
theorem coordinates_bijective :
    ∀ k l : Fin 8, (alpha k = alpha l ∧ beta k = beta l) → k = l := by decide

/-- The Dirichlet characters omega_{a,b}(r) = i^(a alpha(r)) (-1)^(b beta(r)). -/
noncomputable def omega (a : Fin 4) (b : Fin 2) (k : Fin 8) : ℂ :=
  Complex.I ^ (a.val * alpha k) * (-1) ^ (b.val * beta k)

theorem omega_conj (a : Fin 4) (b : Fin 2) (k : Fin 8) :
    (starRingEnd ℂ) (omega a b k) = (-Complex.I) ^ (a.val * alpha k) * (-1) ^ (b.val * beta k) := by
  simp [omega, map_mul, map_pow, Complex.conj_I]


/-- Explicit character table, using omega_{a,b}(r) = i^(a alpha) (-1)^(b beta), listed by residue
index k = 0..7 (r = 1,3,5,7,9,11,13,15).  Proved equal to the exponential definition below. -/
def chiZ (a : Fin 4) (b : Fin 2) (k : Fin 8) : ℤ × ℤ :=
  let base : ℤ × ℤ :=
    match a.val, alpha k % 4 with
    | 0, _ => (1, 0)
    | _, 0 => (1, 0)
    | 1, 1 => (0, 1)
    | 1, 2 => (-1, 0)
    | 1, _ => (0, -1)
    | 2, 1 => (-1, 0)
    | 2, 2 => (1, 0)
    | 2, _ => (-1, 0)
    | _, 1 => (0, -1)
    | _, 2 => (-1, 0)
    | _, _ => (0, 1)
  if b.val * beta k % 2 = 1 then (-base.1, -base.2) else base

noncomputable def chi (a : Fin 4) (b : Fin 2) (k : Fin 8) : ℂ :=
  (chiZ a b k).1 + (chiZ a b k).2 * Complex.I

/-- The table agrees with omega_{a,b}(r) = i^(a alpha(r)) (-1)^(b beta(r)). -/
theorem chi_eq_omega : ∀ a : Fin 4, ∀ b : Fin 2, ∀ k : Fin 8, chi a b k = omega a b k := by
  intro a b k
  fin_cases a <;> fin_cases b <;> fin_cases k <;>
    simp [chi, chiZ, omega, alpha, beta, pow_succ, Complex.ext_iff] <;> norm_num


/-- Integer version of conj(chi): conjugate negates the imaginary part. -/
def chiZconj (a : Fin 4) (b : Fin 2) (k : Fin 8) : ℤ × ℤ := ((chiZ a b k).1, -(chiZ a b k).2)

def zmul (x y : ℤ × ℤ) : ℤ × ℤ := (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1)

theorem chi_conj (a : Fin 4) (b : Fin 2) (k : Fin 8) :
    (starRingEnd ℂ) (chi a b k) = (chiZconj a b k).1 + (chiZconj a b k).2 * Complex.I := by
  simp [chi, chiZconj, Complex.ext_iff]

theorem chi_conj_omega (a : Fin 4) (b : Fin 2) (k : Fin 8) :
    (starRingEnd ℂ) (omega a b k) = (chiZconj a b k).1 + (chiZconj a b k).2 * Complex.I := by
  rw [← chi_eq_omega, chi_conj]

/-- Orthonormality, integer form (kernel-checked by decide). -/
theorem orthonormal_int :
    ∀ a a' : Fin 4, ∀ b b' : Fin 2,
      ((List.finRange 8).map (fun k => zmul (chiZ a b k) (chiZconj a' b' k))).foldl
          (fun acc x => (acc.1 + x.1, acc.2 + x.2)) ((0 : ℤ), (0 : ℤ)) =
        if a = a' ∧ b = b' then (8, 0) else (0, 0) := by
  decide

/-- Orthogonality in the character index, integer form. -/
theorem orthogonality_int :
    ∀ k l : Fin 8,
      ((List.finRange 4).map (fun a => ((List.finRange 2).map (fun b =>
          zmul (chiZconj a b k) (chiZ a b l))).foldl
          (fun acc x => (acc.1 + x.1, acc.2 + x.2)) ((0 : ℤ), (0 : ℤ)))).foldl
          (fun acc x => (acc.1 + x.1, acc.2 + x.2)) ((0 : ℤ), (0 : ℤ)) =
        if k = l then (8, 0) else (0, 0) := by
  decide

theorem sum_chi_eq (g : Fin 8 → ℤ × ℤ) :
    (∑ k : Fin 8, (((g k).1 : ℂ) + ((g k).2 : ℂ) * Complex.I)) =
      ((((List.finRange 8).map g).foldl (fun acc x => (acc.1 + x.1, acc.2 + x.2)) ((0 : ℤ), (0 : ℤ))).1 : ℂ) +
      ((((List.finRange 8).map g).foldl (fun acc x => (acc.1 + x.1, acc.2 + x.2)) ((0 : ℤ), (0 : ℤ))).2 : ℂ) *
        Complex.I := by
  simp [Fin.sum_univ_eight, List.finRange, List.foldl]
  push_cast
  ring

/-- Orthonormality: sum_r omega_{a,b}(r) conj(omega_{a',b'}(r)) = 8 delta. -/
theorem orthonormal (a a' : Fin 4) (b b' : Fin 2) :
    (∑ k : Fin 8, omega a b k * (starRingEnd ℂ) (omega a' b' k)) =
      if a = a' ∧ b = b' then 8 else 0 := by
  have h := orthonormal_int a a' b b'
  have e : (∑ k : Fin 8, omega a b k * (starRingEnd ℂ) (omega a' b' k)) =
      ∑ k : Fin 8, (((zmul (chiZ a b k) (chiZconj a' b' k)).1 : ℂ) +
        ((zmul (chiZ a b k) (chiZconj a' b' k)).2 : ℂ) * Complex.I) := by
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [← chi_eq_omega, chi_conj_omega, chi]
    simp only [zmul]
    push_cast
    ring_nf
    simp [Complex.I_sq]
    ring
  rw [e, sum_chi_eq (fun k => zmul (chiZ a b k) (chiZconj a' b' k)), h]
  split_ifs <;> simp

/-- Character transforms: hat S(a,b) = sum_r conj(omega_{a,b}(r)) S(r). -/
noncomputable def hatS (S : Fin 8 → ℂ) (a : Fin 4) (b : Fin 2) : ℂ :=
  ∑ k : Fin 8, (starRingEnd ℂ) (omega a b k) * S k

theorem sum4x2_chi_eq (g : Fin 4 → Fin 2 → ℤ × ℤ) :
    (∑ a : Fin 4, ∑ b : Fin 2, (((g a b).1 : ℂ) + ((g a b).2 : ℂ) * Complex.I)) =
      ((((List.finRange 4).map (fun a => ((List.finRange 2).map (fun b => g a b)).foldl
          (fun acc x => (acc.1 + x.1, acc.2 + x.2)) ((0 : ℤ), (0 : ℤ)))).foldl
          (fun acc x => (acc.1 + x.1, acc.2 + x.2)) ((0 : ℤ), (0 : ℤ))).1 : ℂ) +
      ((((List.finRange 4).map (fun a => ((List.finRange 2).map (fun b => g a b)).foldl
          (fun acc x => (acc.1 + x.1, acc.2 + x.2)) ((0 : ℤ), (0 : ℤ)))).foldl
          (fun acc x => (acc.1 + x.1, acc.2 + x.2)) ((0 : ℤ), (0 : ℤ))).2 : ℂ) * Complex.I := by
  simp [Fin.sum_univ_four, Fin.sum_univ_two, List.finRange, List.foldl]
  push_cast
  ring

/-- Orthogonality in the character index: sum_{a,b} conj(omega(k)) omega(l) = 8 delta_{kl}. -/
theorem orthogonality (k l : Fin 8) :
    (∑ a : Fin 4, ∑ b : Fin 2, (starRingEnd ℂ) (omega a b k) * omega a b l) =
      if k = l then 8 else 0 := by
  have h := orthogonality_int k l
  have e : (∑ a : Fin 4, ∑ b : Fin 2, (starRingEnd ℂ) (omega a b k) * omega a b l) =
      ∑ a : Fin 4, ∑ b : Fin 2, (((zmul (chiZconj a b k) (chiZ a b l)).1 : ℂ) +
        ((zmul (chiZconj a b k) (chiZ a b l)).2 : ℂ) * Complex.I) := by
    refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
    rw [chi_conj_omega, ← chi_eq_omega a b l, chi]
    simp only [zmul]
    push_cast
    ring_nf
    simp [Complex.I_sq]
    ring
  rw [e, sum4x2_chi_eq (fun a b => zmul (chiZconj a b k) (chiZ a b l)), h]
  split_ifs <;> simp

/-- Parseval, complex form: sum_r S(r) conj S(r) = (1/8) sum_{a,b} hatS conj hatS. -/
theorem parseval_complex (S : Fin 8 → ℂ) :
    (∑ k : Fin 8, S k * (starRingEnd ℂ) (S k)) =
      (1 / 8) * ∑ a : Fin 4, ∑ b : Fin 2, hatS S a b * (starRingEnd ℂ) (hatS S a b) := by
  have key : ∀ a : Fin 4, ∀ b : Fin 2, hatS S a b * (starRingEnd ℂ) (hatS S a b) =
      ∑ k : Fin 8, ∑ l : Fin 8,
        ((starRingEnd ℂ) (omega a b k) * omega a b l) * (S k * (starRingEnd ℂ) (S l)) := by
    intro a b
    unfold hatS
    rw [map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun l _ => ?_))
    simp only [map_mul, Complex.conj_conj]
    ring
  have swap : (∑ a : Fin 4, ∑ b : Fin 2, ∑ k : Fin 8, ∑ l : Fin 8,
        ((starRingEnd ℂ) (omega a b k) * omega a b l) * (S k * (starRingEnd ℂ) (S l))) =
      ∑ k : Fin 8, ∑ l : Fin 8,
        (∑ a : Fin 4, ∑ b : Fin 2, (starRingEnd ℂ) (omega a b k) * omega a b l) *
          (S k * (starRingEnd ℂ) (S l)) := by
    calc (∑ a : Fin 4, ∑ b : Fin 2, ∑ k : Fin 8, ∑ l : Fin 8,
          ((starRingEnd ℂ) (omega a b k) * omega a b l) * (S k * (starRingEnd ℂ) (S l)) : ℂ)
        = ∑ a : Fin 4, ∑ k : Fin 8, ∑ b : Fin 2, ∑ l : Fin 8,
          ((starRingEnd ℂ) (omega a b k) * omega a b l) * (S k * (starRingEnd ℂ) (S l)) := by
          refine Finset.sum_congr rfl (fun a _ => ?_)
          rw [Finset.sum_comm]
      _ = ∑ k : Fin 8, ∑ a : Fin 4, ∑ b : Fin 2, ∑ l : Fin 8,
          ((starRingEnd ℂ) (omega a b k) * omega a b l) * (S k * (starRingEnd ℂ) (S l)) := by
          rw [Finset.sum_comm]
      _ = ∑ k : Fin 8, ∑ a : Fin 4, ∑ l : Fin 8, ∑ b : Fin 2,
          ((starRingEnd ℂ) (omega a b k) * omega a b l) * (S k * (starRingEnd ℂ) (S l)) := by
          refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun a _ => ?_))
          rw [Finset.sum_comm]
      _ = ∑ k : Fin 8, ∑ l : Fin 8, ∑ a : Fin 4, ∑ b : Fin 2,
          ((starRingEnd ℂ) (omega a b k) * omega a b l) * (S k * (starRingEnd ℂ) (S l)) := by
          refine Finset.sum_congr rfl (fun k _ => ?_)
          rw [Finset.sum_comm]
      _ = _ := by
          refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun l _ => ?_))
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl (fun a _ => ?_)
          rw [Finset.sum_mul]
  have rhs : (∑ a : Fin 4, ∑ b : Fin 2, hatS S a b * (starRingEnd ℂ) (hatS S a b)) =
      ∑ k : Fin 8, ∑ l : Fin 8,
        (∑ a : Fin 4, ∑ b : Fin 2, (starRingEnd ℂ) (omega a b k) * omega a b l) *
          (S k * (starRingEnd ℂ) (S l)) := by
    rw [← swap]
    exact Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => key a b))
  simp_rw [orthogonality] at rhs
  rw [rhs, Finset.mul_sum]
  have hk : ∀ k : Fin 8, (1 / 8 : ℂ) * ∑ l : Fin 8,
      (if k = l then (8 : ℂ) else 0) * (S k * (starRingEnd ℂ) (S l)) = S k * (starRingEnd ℂ) (S k) := by
    intro k
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    ring
  rw [Finset.sum_congr rfl (fun k _ => hk k)]

/-- Parseval: sum_r |S(r)|^2 = (1/8) sum_{a,b} |hat S(a,b)|^2. -/
theorem parseval (S : Fin 8 → ℂ) :
    (∑ k : Fin 8, ‖S k‖ ^ 2) =
      (1 / 8) * ∑ a : Fin 4, ∑ b : Fin 2, ‖hatS S a b‖ ^ 2 := by
  have h := parseval_complex S
  simp_rw [Complex.mul_conj, Complex.normSq_eq_norm_sq] at h
  have h' : ((∑ k : Fin 8, ‖S k‖ ^ 2 : ℝ) : ℂ) = ((1 / 8 * ∑ a : Fin 4, ∑ b : Fin 2, ‖hatS S a b‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    convert h using 2 <;> push_cast <;> rfl
  exact_mod_cast h'

/-! ### The Walsh-Hadamard wall transform W₈ = H₂^{⊗3}. -/

/-- Sylvester Hadamard matrix of order 8, indexed by bit triples. -/
def walsh (x y : Fin 8) : ℤ :=
  (-1) ^ (((x.val / 4) * (y.val / 4) + (x.val / 2 % 2) * (y.val / 2 % 2) + (x.val % 2) * (y.val % 2)) % 2)

def walshDot (x y : Fin 8) : ℤ := ((List.finRange 8).map (fun z => walsh z x * walsh z y)).sum

/-- (1/8) W₈ᵀ W₈ = I₈, in integer form W₈ᵀ W₈ = 8 I₈. -/
theorem walsh_hadamard_unitary : ∀ x y : Fin 8, walshDot x y = if x = y then 8 else 0 := by
  decide

/-- The four real characters (a in {0,2}) are exactly the characters trivial on {1, 9}. -/
theorem real_character_iff : ∀ a : Fin 4, ∀ b : Fin 2,
    (chiZ a b 4 = (1, 0) ∧ chiZ a b 0 = (1, 0)) ↔ (a.val = 0 ∨ a.val = 2) := by
  decide

end OneMillennium.U16
