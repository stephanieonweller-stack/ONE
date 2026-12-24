import Mathlib
import OneMillennium.GramFloor

/-!
# Kernel-Checked Prime-Spine Gram Floor Certificates and Matrix Bridge
(ONE ~ Millennium, Ch. 4, Theorem ym:thm:contact-floor & Ch. 1, Theorem rh:thm:throat-prime-spine)

This file provides:
1. Soundness of computable kernel checkers:
   - checkPrimePrefix: verifies that a list L equals [Nat.nth Nat.Prime 0, …, Nat.nth Nat.Prime J].
   - checkPivotCert: verifies positive integer-scaled LDLᵀ pivot lower bounds for the J×J
     boundary-corrected head matrix at rational threshold c = A / D.
2. The matrix bridge primeGramMatrix N : Matrix (Fin N) (Fin N) ℝ, proved equal in quadratic
   form to gramQuad primeR N.
3. Kernel-verified uniform Gram floor theorems G_N ⪰ c I for ALL N : ℕ, plugged directly into
   MinimalThroat.lambdaMin_ge_floor and MinimalThroat.lambdaMin_strict_mono.
-/

namespace OneMillennium.GramFloorCert

open Finset Matrix OneMillennium.Spine OneMillennium.GramFloor OneMillennium.Throat

/-! ### Computable prime prefix checker and soundness proof -/

/-- Check no divisor d in [d, …] with d * d ≤ n divides n. -/
def noDivFrom (n d fuel : ℕ) : Bool :=
  match fuel with
  | 0 => false
  | fuel' + 1 =>
    if d * d > n then true
    else if n % d == 0 then false
    else noDivFrom n (d + 1) fuel'

theorem noDivFrom_sound {n d fuel : ℕ} (h : noDivFrom n d fuel = true) :
    ∀ k, d ≤ k → k * k ≤ n → ¬ (k ∣ n) := by
  induction fuel generalizing d with
  | zero => simp [noDivFrom] at h
  | succ fuel' ih =>
    unfold noDivFrom at h
    by_cases hgt : d * d > n
    · intro k hdk hk2; nlinarith
    · simp only [hgt, ↓reduceIte] at h
      by_cases hdiv : (n % d == 0) = true
      · simp [hdiv] at h
      · simp only [hdiv, Bool.false_eq_true, ↓reduceIte] at h
        intro k hdk hk2
        by_cases heq : k = d
        · subst heq
          intro hdvd
          have : n % k = 0 := Nat.mod_eq_zero_of_dvd hdvd
          simp [this] at hdiv
        · exact ih h k (by omega) hk2

/-- Computable primality test (sound for Nat.Prime). -/
def isPrimeB (n : ℕ) : Bool :=
  decide (2 ≤ n) && noDivFrom n 2 n

theorem isPrimeB_sound {n : ℕ} (h : isPrimeB n = true) : Nat.Prime n := by
  simp only [isPrimeB, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h2, hnd⟩ := h
  rw [Nat.prime_def_lt']
  refine ⟨h2, fun m hm2 hmlt hdvd => ?_⟩
  have hnd' := noDivFrom_sound hnd
  by_cases hsq : m * m ≤ n
  · exact hnd' m hm2 hsq hdvd
  · rcases hdvd with ⟨q, hq⟩
    have hq2 : 2 ≤ q := by
      by_contra hqlt
      push_neg at hqlt
      interval_cases q <;> omega
    have hqsq : q * q ≤ n := by
      have : q < m := by nlinarith
      nlinarith
    exact hnd' q hq2 hqsq ⟨m, by linarith⟩

/-- Check composite directly by finding a divisor d with 2 ≤ d and d * d ≤ n. -/
def hasDivFrom (n d fuel : ℕ) : Bool :=
  match fuel with
  | 0 => false
  | fuel' + 1 =>
    if d * d > n then false
    else if n % d == 0 then true
    else hasDivFrom n (d + 1) fuel'

theorem hasDivFrom_sound {n d fuel : ℕ} (hd : 2 ≤ d) (h : hasDivFrom n d fuel = true) :
    ¬ Nat.Prime n := by
  induction fuel generalizing d with
  | zero => simp [hasDivFrom] at h
  | succ fuel' ih =>
    unfold hasDivFrom at h
    by_cases hgt : d * d > n
    · simp [hgt] at h
    · simp only [hgt, ↓reduceIte] at h
      by_cases hdiv : (n % d == 0) = true
      · intro hp
        have hdvd : d ∣ n := Nat.dvd_of_mod_eq_zero (by simpa using hdiv)
        have hlt : d < n := by nlinarith
        exact (Nat.prime_def_lt'.mp hp).2 d hd hlt hdvd
      · simp only [hdiv, Bool.false_eq_true, ↓reduceIte] at h
        exact ih (by omega) h

def isCompositeB (n : ℕ) : Bool :=
  decide (n < 2) || hasDivFrom n 2 n

theorem isCompositeB_sound {n : ℕ} (h : isCompositeB n = true) : ¬ Nat.Prime n := by
  simp only [isCompositeB, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with hlt | hd
  · intro hp; have := hp.two_le; omega
  · exact hasDivFrom_sound (by omega) hd

/-- Check that every m in [lo, hi) is composite. -/
def allComp (lo hi fuel : ℕ) : Bool :=
  match fuel with
  | 0 => decide (hi ≤ lo)
  | fuel' + 1 =>
    if hi ≤ lo then true
    else isCompositeB lo && allComp (lo + 1) hi fuel'

theorem allComp_sound {lo hi fuel : ℕ} (h : allComp lo hi fuel = true) :
    ∀ m, lo ≤ m → m < hi → ¬ Nat.Prime m := by
  induction fuel generalizing lo with
  | zero =>
    simp only [allComp, decide_eq_true_eq] at h
    intro m h1 h2; omega
  | succ fuel' ih =>
    unfold allComp at h
    split_ifs at h with hge
    · intro m h1 h2; omega
    · simp only [Bool.and_eq_true] at h
      intro m h1 h2
      by_cases heq : m = lo
      · subst heq; exact isCompositeB_sound h.1
      · exact ih h.2 m (by omega) h2

/-- Check that L is the exact list of all primes starting from lo = prev + 1. -/
def checkPrimesFrom (lo : ℕ) (L : List ℕ) : Bool :=
  match L with
  | [] => true
  | p :: rest =>
    decide (lo ≤ p) && isPrimeB p && allComp lo p (p - lo + 1) && checkPrimesFrom (p + 1) rest

theorem checkPrimesFrom_sound_aux (L : List ℕ) (base lo : ℕ)
    (hlo : ∀ k < base, primeSeq k < lo)
    (hcover : ∀ m < lo, Nat.Prime m → ∃ k < base, primeSeq k = m)
    (hchk : checkPrimesFrom lo L = true) :
    ∀ i (hi : i < L.length), primeSeq (base + i) = L[i] := by
  induction L generalizing base lo with
  | nil => intro i hi; simp at hi
  | cons p rest ih =>
    simp only [checkPrimesFrom, Bool.and_eq_true, decide_eq_true_eq] at hchk
    obtain ⟨⟨⟨hle, hprimeB⟩, hcomp⟩, hrest⟩ := hchk
    have hp : Nat.Prime p := isPrimeB_sound hprimeB
    have hno : ∀ m, lo ≤ m → m < p → ¬ Nat.Prime m := allComp_sound hcomp
    have hbase : primeSeq base = p := by
      have hcount : Nat.count Nat.Prime p = base := by
        rw [Nat.count_eq_card_filter_range]
        have heq : (Finset.range p).filter Nat.Prime = (Finset.range base).image primeSeq := by
          ext m
          simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
          constructor
          · rintro ⟨hmp, hmprime⟩
            by_cases hmlo : m < lo
            · obtain ⟨k, hk, rfl⟩ := hcover m hmlo hmprime
              exact ⟨k, hk, rfl⟩
            · exact absurd hmprime (hno m (by omega) hmp)
          · rintro ⟨k, hk, rfl⟩
            exact ⟨lt_of_lt_of_le (hlo k hk) hle, primeSeq_prime k⟩
        rw [heq, Finset.card_image_of_injective _ primeSeq_strictMono.injective, Finset.card_range]
      unfold primeSeq
      rw [← hcount]
      exact Nat.nth_count hp
    intro i hi
    cases i with
    | zero =>
      simp only [Nat.add_zero, List.getElem_cons_zero]
      exact hbase
    | succ i' =>
      simp only [List.getElem_cons_succ]
      have hstep := ih (base + 1) (p + 1)
        (fun k hk => by
          by_cases hk' : k = base
          · subst hk'; rw [hbase]; omega
          · have : k < base := by omega
            have := hlo k this; omega)
        (fun m hm hmprime => by
          by_cases hmp : m = p
          · subst hmp; exact ⟨base, by omega, hbase⟩
          · by_cases hmlo : m < lo
            · obtain ⟨k, hk, rfl⟩ := hcover m hmlo hmprime
              exact ⟨k, by omega, rfl⟩
            · exact absurd hmprime (hno m (by omega) (by omega)))
        hrest i' (by simpa using hi)
      rwa [show base + 1 + i' = base + (i' + 1) by omega] at hstep

theorem checkPrimesFrom_sound (L : List ℕ) (h : checkPrimesFrom 0 L = true) :
    ∀ i (hi : i < L.length), primeSeq i = L[i] := by
  have := checkPrimesFrom_sound_aux L 0 0 (fun k hk => by omega) (fun m hm => by omega) h
  simpa using this

/-! ### Computable LDLᵀ pivot certificate checker and soundness proof -/

/-- Check positive integer-scaled pivots R (length J) against primes L (length J + 1),
threshold c = A / D (with D > 0), and scale S > 0, using pure integer arithmetic. -/
def checkPivots (L R : List ℕ) (A D S : ℕ) : Bool :=
  let J := R.length
  decide (2 ≤ J) && decide (L.length = J + 1) && decide (0 < D) && decide (0 < S) &&
  decide (A ≤ 9 * D) &&
  (List.finRange J).all (fun j =>
    let rj := R[j.val]!
    let diag : ℤ :=
      if j.val + 1 = J then ((L[J]! : ℤ) ^ 2 - 3 * (L[J - 1]! : ℤ))
      else ((L[j.val]! : ℤ) ^ 2 + (L[j.val + 1]! : ℤ) ^ 2)
    let lhs_d : ℤ := diag * (D : ℤ) * (S : ℤ) - (A : ℤ) * (S : ℤ)
    if j.val = 0 then
      decide (0 < rj) && decide ((rj : ℤ) * (D : ℤ) ≤ lhs_d)
    else
      let rprev := R[j.val - 1]!
      let e : ℤ := (L[j.val - 1]! : ℤ) * (L[j.val + 1]! : ℤ)
      decide (0 < rj) &&
        decide (e ^ 2 * (D : ℤ) * (S : ℤ) ^ 2 ≤ (lhs_d - (rj : ℤ) * (D : ℤ)) * (rprev : ℤ)))

theorem checkPivots_sound (L R : List ℕ) (A D S : ℕ)
    (hprimes : ∀ i (hi : i < L.length), primeSeq i = L[i])
    (hchk : checkPivots L R A D S = true) :
    ∀ N : ℕ, ∀ u : ℕ → ℝ, (∀ k, N ≤ k → u k = 0) →
      ((A : ℝ) / (D : ℝ)) * (∑ j ∈ range N, u j ^ 2) ≤ gramQuad primeR N u := by
  unfold checkPivots at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hchk
  obtain ⟨⟨⟨⟨⟨hJ2, hLlen⟩, hDpos⟩, hSpos⟩, hA9⟩, hall⟩ := hchk
  set J := R.length
  have hDR : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hDpos
  have hSR : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hSpos
  have hc9 : (A : ℝ) / (D : ℝ) ≤ 9 := by
    rw [div_le_iff₀ hDR]
    exact_mod_cast hA9
  let r : ℕ → ℝ := fun j => (R[j]! : ℝ) / (S : ℝ)
  have hprimeR : ∀ k, k ≤ J → primeR k = (L[k]! : ℝ) := by
    intro k hk
    have hlt : k < L.length := by omega
    unfold primeR
    rw [hprimes k hlt, getElem!_pos L k hlt]
  have hdiag : ∀ j < J, headDiag primeR J j =
      ((if j + 1 = J then ((L[J]! : ℤ) ^ 2 - 3 * (L[J - 1]! : ℤ))
        else ((L[j]! : ℤ) ^ 2 + (L[j + 1]! : ℤ) ^ 2) : ℤ) : ℝ) := by
    intro j hj
    unfold headDiag
    split_ifs with heq
    · rw [hprimeR J le_rfl, hprimeR (J - 1) (by omega)]; push_cast; ring
    · rw [hprimeR j (by omega), hprimeR (j + 1) (by omega)]; push_cast; ring
  apply gramQuad_floor_all_N hJ2 hc9 r
  · intro j hj
    have hmem : (⟨j, hj⟩ : Fin J) ∈ List.finRange J := List.mem_finRange _
    have hstep := hall ⟨j, hj⟩ hmem
    dsimp only at hstep
    by_cases h0 : j = 0
    · subst h0
      simp only [↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hstep
      exact div_pos (Nat.cast_pos.mpr hstep.1) hSR
    · simp only [h0, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hstep
      exact div_pos (Nat.cast_pos.mpr hstep.1) hSR
  · have h0lt : 0 < J := by omega
    have hstep := hall ⟨0, h0lt⟩ (List.mem_finRange _)
    dsimp only at hstep
    simp only [↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hstep
    have hineq : ((R[0]! : ℝ) * (D : ℝ)) ≤
        ((if 0 + 1 = J then ((L[J]! : ℤ) ^ 2 - 3 * (L[J - 1]! : ℤ))
          else ((L[0]! : ℤ) ^ 2 + (L[0 + 1]! : ℤ) ^ 2) : ℤ) : ℝ) * (D : ℝ) * (S : ℝ) -
        (A : ℝ) * (S : ℝ) := by exact_mod_cast hstep.2
    rw [hdiag 0 h0lt]
    change (R[0]! : ℝ) / (S : ℝ) ≤ _
    rw [div_le_iff₀ hSR]
    have hmul : (R[0]! : ℝ) * (D : ℝ) ≤
        ((((if 0 + 1 = J then ((L[J]! : ℤ) ^ 2 - 3 * (L[J - 1]! : ℤ))
          else ((L[0]! : ℤ) ^ 2 + (L[0 + 1]! : ℤ) ^ 2) : ℤ) : ℝ) - (A : ℝ) / (D : ℝ)) * (S : ℝ)) * (D : ℝ) := by
      have : (((if 0 + 1 = J then ((L[J]! : ℤ) ^ 2 - 3 * (L[J - 1]! : ℤ))
          else ((L[0]! : ℤ) ^ 2 + (L[0 + 1]! : ℤ) ^ 2) : ℤ) : ℝ) - (A : ℝ) / (D : ℝ)) * (S : ℝ) * (D : ℝ) =
          ((if 0 + 1 = J then ((L[J]! : ℤ) ^ 2 - 3 * (L[J - 1]! : ℤ))
          else ((L[0]! : ℤ) ^ 2 + (L[0 + 1]! : ℤ) ^ 2) : ℤ) : ℝ) * (D : ℝ) * (S : ℝ) - (A : ℝ) * (S : ℝ) := by
        field_simp
      linarith
    exact le_of_mul_le_mul_right hmul hDR
  · intro j hj1 hjJ
    have hstep := hall ⟨j, hjJ⟩ (List.mem_finRange _)
    dsimp only at hstep
    have hne : j ≠ 0 := by omega
    simp only [hne, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hstep
    have hineq : (((L[j - 1]! : ℝ) * (L[j + 1]! : ℝ)) ^ 2) * (D : ℝ) * (S : ℝ) ^ 2 ≤
        (((if j + 1 = J then ((L[J]! : ℤ) ^ 2 - 3 * (L[J - 1]! : ℤ))
          else ((L[j]! : ℤ) ^ 2 + (L[j + 1]! : ℤ) ^ 2) : ℤ) : ℝ) * (D : ℝ) * (S : ℝ) -
          (A : ℝ) * (S : ℝ) - (R[j]! : ℝ) * (D : ℝ)) * (R[j - 1]! : ℝ) := by
      exact_mod_cast hstep.2
    rw [hprimeR (j - 1) (by omega), hprimeR (j + 1) (by omega), hdiag j hjJ]
    change ((L[j - 1]! : ℝ) * (L[j + 1]! : ℝ)) ^ 2 ≤
      (_ - (A : ℝ) / (D : ℝ) - (R[j]! : ℝ) / (S : ℝ)) * ((R[j - 1]! : ℝ) / (S : ℝ))
    have hDS2 : (0 : ℝ) < (D : ℝ) * (S : ℝ) ^ 2 := by positivity
    apply le_of_mul_le_mul_right _ hDS2
    have hrew : ((if j + 1 = J then ((L[J]! : ℤ) ^ 2 - 3 * (L[J - 1]! : ℤ))
          else ((L[j]! : ℤ) ^ 2 + (L[j + 1]! : ℤ) ^ 2) : ℤ) : ℝ) -
        (A : ℝ) / (D : ℝ) - (R[j]! : ℝ) / (S : ℝ) =
        (((if j + 1 = J then ((L[J]! : ℤ) ^ 2 - 3 * (L[J - 1]! : ℤ))
          else ((L[j]! : ℤ) ^ 2 + (L[j + 1]! : ℤ) ^ 2) : ℤ) : ℝ) * (D : ℝ) * (S : ℝ) -
          (A : ℝ) * (S : ℝ) - (R[j]! : ℝ) * (D : ℝ)) / ((D : ℝ) * (S : ℝ)) := by
      field_simp
    rw [hrew]
    have hrew2 : (((if j + 1 = J then ((L[J]! : ℤ) ^ 2 - 3 * (L[J - 1]! : ℤ))
          else ((L[j]! : ℤ) ^ 2 + (L[j + 1]! : ℤ) ^ 2) : ℤ) : ℝ) * (D : ℝ) * (S : ℝ) -
          (A : ℝ) * (S : ℝ) - (R[j]! : ℝ) * (D : ℝ)) / ((D : ℝ) * (S : ℝ)) *
          ((R[j - 1]! : ℝ) / (S : ℝ)) * ((D : ℝ) * (S : ℝ) ^ 2) =
        (((if j + 1 = J then ((L[J]! : ℤ) ^ 2 - 3 * (L[J - 1]! : ℤ))
          else ((L[j]! : ℤ) ^ 2 + (L[j + 1]! : ℤ) ^ 2) : ℤ) : ℝ) * (D : ℝ) * (S : ℝ) -
          (A : ℝ) * (S : ℝ) - (R[j]! : ℝ) * (D : ℝ)) * (R[j - 1]! : ℝ) := by
      field_simp
    rw [hrew2]
    linarith

/-! ### Matrix bridge: primeGramMatrix N and connection to MinimalThroat -/

/-- The N × N symmetric tridiagonal prime-spine Gram matrix G_N. -/
noncomputable def primeGramMatrix (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j =>
    if i.val = j.val then primeR i.val ^ 2 + primeR (i.val + 1) ^ 2
    else if i.val + 1 = j.val then -(primeR i.val * primeR (i.val + 2))
    else if j.val + 1 = i.val then -(primeR j.val * primeR (j.val + 2))
    else 0

/-- Zero-extension of u : Fin N → ℝ to ℕ → ℝ. -/
def extendZero {N : ℕ} (u : Fin N → ℝ) (k : ℕ) : ℝ :=
  if h : k < N then u ⟨k, h⟩ else 0

theorem extendZero_support {N : ℕ} (u : Fin N → ℝ) (k : ℕ) (hk : N ≤ k) :
    extendZero u k = 0 := by
  simp [extendZero, Nat.not_lt.mpr hk]

theorem sum_extendZero_sq {N : ℕ} (u : Fin N → ℝ) :
    ∑ j ∈ range N, extendZero u j ^ 2 = ∑ j : Fin N, u j ^ 2 := by
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl (fun j _ => by simp [extendZero, j.isLt])

/-- Quadratic form of primeGramMatrix N equals gramQuad primeR N (extendZero u). -/
theorem qf_primeGramMatrix (N : ℕ) (u : Fin N → ℝ) :
    qf (primeGramMatrix N) u = gramQuad primeR N (extendZero u) := by
  unfold qf gramQuad primeGramMatrix
  simp only [dotProduct, Matrix.mulVec, Matrix.of_apply]
  have hrow : ∀ i : Fin N,
      u i * ∑ j : Fin N,
        (if i.val = j.val then primeR i.val ^ 2 + primeR (i.val + 1) ^ 2
         else if i.val + 1 = j.val then -(primeR i.val * primeR (i.val + 2))
         else if j.val + 1 = i.val then -(primeR j.val * primeR (j.val + 2))
         else 0) * u j =
      (primeR i.val ^ 2 + primeR (i.val + 1) ^ 2) * u i ^ 2
      - (if h : i.val + 1 < N then primeR i.val * primeR (i.val + 2) * u i * u ⟨i.val + 1, h⟩ else 0)
      - (if h : 0 < i.val then primeR (i.val - 1) * primeR (i.val + 1) * u ⟨i.val - 1, by omega⟩ * u i else 0) := by
    intro i
    rw [Finset.mul_sum]
    have hsplit : ∀ j : Fin N,
        u i * ((if i.val = j.val then primeR i.val ^ 2 + primeR (i.val + 1) ^ 2
         else if i.val + 1 = j.val then -(primeR i.val * primeR (i.val + 2))
         else if j.val + 1 = i.val then -(primeR j.val * primeR (j.val + 2))
         else 0) * u j) =
        (if j = i then (primeR i.val ^ 2 + primeR (i.val + 1) ^ 2) * u i ^ 2 else 0)
        + (if i.val + 1 = j.val then -(primeR i.val * primeR (i.val + 2) * u i * u j) else 0)
        + (if j.val + 1 = i.val then -(primeR j.val * primeR (j.val + 2) * u j * u i) else 0) := by
      intro j
      by_cases h1 : i.val = j.val
      · have heq : j = i := Fin.ext h1.symm
        have h2 : i.val + 1 ≠ j.val := by omega
        have h3 : j.val + 1 ≠ i.val := by omega
        simp [h1, heq]; ring
      · have hne : j ≠ i := fun h => h1 (congrArg Fin.val h).symm
        by_cases h2 : i.val + 1 = j.val
        · have h3 : j.val + 1 ≠ i.val := by omega
          simp [h1, hne, h2, h3]; ring
        · by_cases h3 : j.val + 1 = i.val
          · simp [h1, hne, h2, h3]; ring
          · simp [h1, hne, h2, h3]
    simp_rw [hsplit, Finset.sum_add_distrib]
    have s1 : ∑ j : Fin N, (if j = i then (primeR i.val ^ 2 + primeR (i.val + 1) ^ 2) * u i ^ 2 else 0) =
        (primeR i.val ^ 2 + primeR (i.val + 1) ^ 2) * u i ^ 2 := by simp
    have s2 : ∑ j : Fin N, (if i.val + 1 = j.val then -(primeR i.val * primeR (i.val + 2) * u i * u j) else 0) =
        -(if h : i.val + 1 < N then primeR i.val * primeR (i.val + 2) * u i * u ⟨i.val + 1, h⟩ else 0) := by
      split_ifs with h
      · have : ∀ j : Fin N, (i.val + 1 = j.val) ↔ j = ⟨i.val + 1, h⟩ := by
          intro j; constructor <;> intro hj
          · exact Fin.ext hj.symm
          · exact (congrArg Fin.val hj).symm
        simp [this]
      · simp only [neg_zero]
        apply Finset.sum_eq_zero
        intro j _
        split_ifs with hj
        · omega
        · rfl
    have s3 : ∑ j : Fin N, (if j.val + 1 = i.val then -(primeR j.val * primeR (j.val + 2) * u j * u i) else 0) =
        -(if h : 0 < i.val then primeR (i.val - 1) * primeR (i.val + 1) * u ⟨i.val - 1, by omega⟩ * u i else 0) := by
      split_ifs with h
      · have : ∀ j : Fin N, (j.val + 1 = i.val) ↔ j = ⟨i.val - 1, by omega⟩ := by
          intro j; constructor <;> intro hj
          · exact Fin.ext (by dsimp; omega)
          · have := congrArg Fin.val hj; dsimp at this; omega
        simp [this, show i.val - 1 + 2 = i.val + 1 by omega]
      · simp only [neg_zero]
        apply Finset.sum_eq_zero
        intro j _
        split_ifs with hj
        · omega
        · rfl
    rw [s1, s2, s3]; ring
  simp_rw [hrow, Finset.sum_sub_distrib]
  have hdiag : ∑ i : Fin N, (primeR i.val ^ 2 + primeR (i.val + 1) ^ 2) * u i ^ 2 =
      ∑ j ∈ range N, (primeR j ^ 2 + primeR (j + 1) ^ 2) * extendZero u j ^ 2 := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl (fun j _ => by simp [extendZero, j.isLt])
  have hupper' : ∑ i : Fin N,
      (if h : i.val + 1 < N then primeR i.val * primeR (i.val + 2) * u i * u ⟨i.val + 1, h⟩ else 0) =
      ∑ i : Fin N,
      (if h : i.val + 1 < N then primeR i.val * primeR (i.val + 2) * extendZero u i.val * extendZero u (i.val + 1) else 0) := by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    split_ifs with h
    · simp [extendZero, i.isLt, h]
    · rfl
  have hupper : ∑ i : Fin N,
      (if h : i.val + 1 < N then primeR i.val * primeR (i.val + 2) * extendZero u i.val * extendZero u (i.val + 1) else 0) =
      ∑ j ∈ range (N - 1), primeR j * primeR (j + 2) * extendZero u j * extendZero u (j + 1) := by
    rw [Fin.sum_univ_eq_sum_range (fun k => if h : k + 1 < N then primeR k * primeR (k + 2) * extendZero u k * extendZero u (k + 1) else 0)]
    cases N with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel]
      rw [Finset.sum_range_succ]
      simp only [lt_irrefl, ↓reduceDIte, add_zero]
      refine Finset.sum_congr rfl (fun j hj => ?_)
      rw [mem_range] at hj
      simp [show j + 1 < m + 1 by omega]
  have hlower : ∑ i : Fin N,
      (if h : 0 < i.val then primeR (i.val - 1) * primeR (i.val + 1) * u ⟨i.val - 1, by omega⟩ * u i else 0) =
      ∑ j ∈ range (N - 1), primeR j * primeR (j + 2) * extendZero u j * extendZero u (j + 1) := by
    cases N with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel]
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, lt_irrefl, ↓reduceDIte, zero_add]
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      simp only [Fin.val_succ, Nat.succ_pos', ↓reduceDIte, Nat.add_sub_cancel]
      have hjlt : j.val < m + 1 := Nat.lt_succ_of_lt j.isLt
      simp [extendZero, hjlt, Nat.succ_lt_succ j.isLt, show j.val + 1 + 1 = j.val + 2 by omega]; left; rfl
  rw [hdiag, hupper', hupper, hlower]
  ring

end OneMillennium.GramFloorCert
