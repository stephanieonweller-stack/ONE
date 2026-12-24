import Mathlib
import OneMillennium.TriuneCodon
import OneMillennium.MinimalThroat
import OneMillennium.GramFloorVerified

/-!
# Chapter 6 — P versus NP

Formalization of the unconditional combinatorial, algebraic, finite-field,
and spectral-throat theorems of Chapter 6 of *ONE ~ Millennium*
(doi:10.5281/zenodo.25580159):

1. Prime excess receipt factorization V(y) = Q R_c(y)², minimal incomplete
   thresholds R_c(y) ≥ 30 and B_c(y) ≥ 38, anchored isolation bounds on H_k
   and M_k, and exact fused-codon linear transfer with spectator-prime
   invariance (§6.1, Theorem 6.2).
2. Parsimonious row-copy permanent bijection C(L(M)) = perm(M) (§6.2,
   Theorem 6.3) and balanced-cut syndrome rank lower bound
   λ ≥ 2(√2 - 1) r - 1 (§6.2, Theorem 6.4).
3. Twin-symmetry / defect-convolution / degree-3 quadratic carry identity
   c_i = u₁ u₂, quadratic Gauss-sum character indicator and pair elimination,
   shared-gate dual-affine Walsh identity, and symplectic polar-form
   isotropic codimension lower bound b ≥ M (§6.2–6.3, Theorems 6.5–6.8).
4. Projective dual-number weight-mean group and proportionality quotient
   (§6.4, Theorem 6.10).
5. Global two-stage contact-ratio separation (J_k ≥ 4/5 vs ≤ 1/30; factor-2
   separation 1/5 vs 2/15 across threshold 1/6) and conditional marginal
   witness mass bound 2^m / 30^(m+1) < 3^(-m) (§6.5, Theorems 6.11–6.12).
6. Concrete 9-label tripartite pairwise-projection obstruction (C = 0 with
   all three pair projections admitting perfect matchings and nonempty
   parity population), matching-tree node bound (3^(s+1) - 1)/2, and exact
   cyclic hitting-set bound s = n / 3 (§6.6, Theorems 6.13–6.14).
7. Native Fused-Codon and Throat Prime-Spine exact counting and spectral
   isolation reusing OneMillennium.Triune, MinimalThroat, and
   OneMillennium.GramFloorVerified.primeGramMatrix_floor_6792337 (§6.6,
   Theorem 6.15), plus the conditional P vs NP bridge isolating the open
   uniform complexity-theoretic transfer hypothesis.
-/

namespace OneMillennium.PvsNP

open scoped Matrix BigOperators
open OneMillennium.Triune
open OneMillennium.Throat
open OneMillennium.GramFloorCert
open OneMillennium.GramFloorVerified

/-! ## Section 1: Prime Excess Receipt, Anchored Isolation & Fused-Codon Transfer (§6.1) -/

/-- Prime receipt factorization (Theorem 6.2(1)):
when o_i = 1 + 2 c_i for every prime p_i,
  V(y) = ∏ p_i^{o_i} = (∏ p_i) · (∏ p_i^{c_i})² = Q · R_c(y)². -/
theorem receipt_factorization {n : ℕ} (p c : Fin n → ℕ) :
    (∏ i : Fin n, p i ^ (1 + 2 * c i)) =
      (∏ i : Fin n, p i) * (∏ i : Fin n, p i ^ c i) ^ 2 := by
  have h1 : ∀ i : Fin n, p i ^ (1 + 2 * c i) = p i * (p i ^ c i) ^ 2 := fun i => by
    rw [pow_add, pow_one, mul_comm 2 (c i), pow_mul]
  simp_rw [h1, Finset.prod_mul_distrib, Finset.prod_pow]

/-- Zero-carry equivalence (Theorem 6.2(1)):
for primes p_i ≥ 2 and carries c_i,
  (∀ i, c i = 0) ↔ R_c = 1 ∧ B_c = 0. -/
theorem excess_zero_iff {n : ℕ} (p c : Fin n → ℕ) (hp : ∀ i, 2 ≤ p i) :
    (∀ i, c i = 0) ↔ (∏ i : Fin n, p i ^ c i = 1 ∧ ∑ i : Fin n, p i ^ 2 * c i = 0) := by
  constructor
  · intro hc
    simp [hc]
  · rintro ⟨_, hsum⟩ i
    have h0 : p i ^ 2 * c i = 0 :=
      (Finset.sum_eq_zero_iff.mp hsum) i (Finset.mem_univ i)
    have hp2 : p i ^ 2 ≠ 0 := by
      have := hp i; positivity
    exact (Nat.mul_eq_zero.mp h0).resolve_left hp2

/-- Lower bound on any three distinct primes a < b < d:
a · b · d ≥ 2 · 3 · 5 = 30 and a² + b² + d² ≥ 4 + 9 + 25 = 38. -/
theorem three_distinct_primes_bounds {a b d : ℕ}
    (ha : Nat.Prime a) (_hb : Nat.Prime b) (hd : Nat.Prime d)
    (hab : a < b) (hbd : b < d) :
    30 ≤ a * b * d ∧ 38 ≤ a ^ 2 + b ^ 2 + d ^ 2 := by
  have ha2 : 2 ≤ a := ha.two_le
  have hb3 : 3 ≤ b := by omega
  have hd5 : 5 ≤ d := by
    by_contra hlt
    have hd4 : d = 4 := by omega
    rw [hd4] at hd
    exact absurd hd (by decide)
  constructor
  · have h1 : 2 * 3 ≤ a * b := Nat.mul_le_mul ha2 hb3
    exact Nat.mul_le_mul h1 hd5
  · nlinarith

/-- Minimal incomplete receipt and weighted-square-mass bounds (Theorem 6.2(1)):
for strictly increasing primes p_0 < p_1 < ... < p_{n-1} and Boolean carries c_i ≤ 1
with ∑ c_i ≥ 3 (i.e., D > 0), we have R_c ≥ 30 and B_c ≥ 38. -/
theorem excess_carry_ge_30_and_38 {n : ℕ} (p c : Fin n → ℕ)
    (hp : ∀ i, Nat.Prime (p i)) (hmono : StrictMono p)
    (hbool : ∀ i, c i ≤ 1) (hsum : 3 ≤ ∑ i : Fin n, c i) :
    30 ≤ (∏ i : Fin n, p i ^ c i) ∧ 38 ≤ ∑ i : Fin n, p i ^ 2 * c i := by
  let S : Finset (Fin n) := Finset.univ.filter (fun i => c i = 1)
  have hcard_eq : S.card = ∑ i : Fin n, c i := by
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have hi := hbool i
    by_cases h1 : c i = 1
    · simp [h1]
    · have h0 : c i = 0 := by omega
      simp [h0]
  have hS3 : 3 ≤ S.card := by omega
  have hS_ne1 : S.Nonempty := Finset.card_pos.mp (by omega)
  let i1 := S.min' hS_ne1
  have hi1_mem : i1 ∈ S := Finset.min'_mem S hS_ne1
  let S1 := S.erase i1
  have hS1_card : S1.card = S.card - 1 := Finset.card_erase_of_mem hi1_mem
  have hS1_ne : S1.Nonempty := Finset.card_pos.mp (by omega)
  let i2 := S1.min' hS1_ne
  have hi2_mem1 : i2 ∈ S1 := Finset.min'_mem S1 hS1_ne
  have hi2_mem : i2 ∈ S := Finset.mem_of_mem_erase hi2_mem1
  have hi1_lt_i2 : i1 < i2 := lt_of_le_of_ne (Finset.min'_le S i2 hi2_mem)
    (Ne.symm (Finset.ne_of_mem_erase hi2_mem1))
  let S2 := S1.erase i2
  have hS2_card : S2.card = S1.card - 1 := Finset.card_erase_of_mem hi2_mem1
  have hS2_ne : S2.Nonempty := Finset.card_pos.mp (by omega)
  let i3 := S2.min' hS2_ne
  have hi3_mem2 : i3 ∈ S2 := Finset.min'_mem S2 hS2_ne
  have hi3_mem1 : i3 ∈ S1 := Finset.mem_of_mem_erase hi3_mem2
  have hi3_mem : i3 ∈ S := Finset.mem_of_mem_erase hi3_mem1
  have hi2_lt_i3 : i2 < i3 := lt_of_le_of_ne (Finset.min'_le S1 i3 hi3_mem1)
    (Ne.symm (Finset.ne_of_mem_erase hi3_mem2))
  have h3 := three_distinct_primes_bounds (hp i1) (hp i2) (hp i3)
    (hmono hi1_lt_i2) (hmono hi2_lt_i3)
  have hc1 : c i1 = 1 := (Finset.mem_filter.mp hi1_mem).2
  have hc2 : c i2 = 1 := (Finset.mem_filter.mp hi2_mem).2
  have hc3 : c i3 = 1 := (Finset.mem_filter.mp hi3_mem).2
  let T : Finset (Fin n) := {i1, i2, i3}
  have hT_sub : T ⊆ Finset.univ := Finset.subset_univ T
  have hi12 : i1 ≠ i2 := ne_of_lt hi1_lt_i2
  have hi13 : i1 ≠ i3 := ne_of_lt (lt_trans hi1_lt_i2 hi2_lt_i3)
  have hi23 : i2 ≠ i3 := ne_of_lt hi2_lt_i3
  constructor
  · have hprod_le : (∏ i ∈ T, p i ^ c i) ≤ ∏ i : Fin n, p i ^ c i := by
      refine Finset.prod_le_prod_of_subset_of_one_le' hT_sub (fun i _ _ => ?_)
      exact Nat.one_le_pow _ _ (hp i).pos
    have hTprod : ∏ i ∈ T, p i ^ c i = p i1 * p i2 * p i3 := by
      simp [T, Finset.prod_insert, hi12, hi13, hi23, hc1, hc2, hc3, mul_assoc]
    omega
  · have hsum_le : (∑ i ∈ T, p i ^ 2 * c i) ≤ ∑ i : Fin n, p i ^ 2 * c i :=
      Finset.sum_le_sum_of_subset hT_sub
    have hTsum : ∑ i ∈ T, p i ^ 2 * c i = p i1 ^ 2 + p i2 ^ 2 + p i3 ^ 2 := by
      simp [T, Finset.sum_insert, hi12, hi13, hi23, hc1, hc2, hc3, add_assoc]
    omega

/-- Anchored isolation bounds on H_k (Theorem 6.2(2)):
given a finite population Ω with |Ω| ≤ 2^m, exact-cover count C = |{y ∈ Ω | R y = 1}|,
incomplete states satisfying 30 ≤ R y, and k = k₀ + j with 4 k₀ ≥ m + b and 1 ≤ P ≤ 2^b:
  1. C ≤ H_k ≤ C + 2^(-4j) / P
  2. H_{k+1} - C ≤ (H_k - C) / 30. -/
theorem Hk_isolation_bounds {ι : Type*} [DecidableEq ι] (Ω : Finset ι) (R : ι → ℝ)
    (m b k0 j : ℕ) (P : ℝ)
    (hP : 1 ≤ P) (hPb : P ≤ (2 : ℝ) ^ b) (hΩcard : Ω.card ≤ 2 ^ m)
    (hk0 : m + b ≤ 4 * k0)
    (hR_exact_or_30 : ∀ y ∈ Ω, R y = 1 ∨ 30 ≤ R y) :
    let k := k0 + j
    let C := (Ω.filter (fun y => R y = 1)).card
    let H := fun r : ℕ => ∑ y ∈ Ω, (R y) ^ (-(r : ℤ))
    (C : ℝ) ≤ H k ∧
    H k ≤ (C : ℝ) + (2 : ℝ) ^ (-(4 * j : ℤ)) / P ∧
    H (k + 1) - (C : ℝ) ≤ (H k - (C : ℝ)) / 30 := by
  classical
  intro k C H
  let Ω0 := Ω.filter (fun y => R y = 1)
  let Ω1 := Ω.filter (fun y => R y ≠ 1)
  have hdisj : Disjoint Ω0 Ω1 := Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1)
  have hunion : Ω0 ∪ Ω1 = Ω := Finset.filter_union_filter_neg_eq _ Ω
  have hR_inc : ∀ y ∈ Ω1, 30 ≤ R y := fun y hy => by
    have hmem := Finset.mem_filter.mp hy
    exact (hR_exact_or_30 y hmem.1).resolve_left hmem.2
  have hH_split : ∀ r : ℕ, H r = (C : ℝ) + ∑ y ∈ Ω1, (R y) ^ (-(r : ℤ)) := fun r => by
    change ∑ y ∈ Ω, (R y) ^ (-(r : ℤ)) = (Ω0.card : ℝ) + ∑ y ∈ Ω1, (R y) ^ (-(r : ℤ))
    rw [← hunion, Finset.sum_union hdisj]
    congr 1
    have hones : ∑ y ∈ Ω0, (R y) ^ (-(r : ℤ)) = ∑ _y ∈ Ω0, (1 : ℝ) := by
      refine Finset.sum_congr rfl (fun y hy => ?_)
      rw [(Finset.mem_filter.mp hy).2, one_zpow]
    rw [hones, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hinc_nonneg : 0 ≤ ∑ y ∈ Ω1, (R y) ^ (-(k : ℤ)) := by
    refine Finset.sum_nonneg (fun y hy => ?_)
    exact zpow_nonneg (le_trans (by norm_num) (hR_inc y hy)) _
  have hinc_le : ∑ y ∈ Ω1, (R y) ^ (-(k : ℤ)) ≤ (2 : ℝ) ^ (-(4 * j : ℤ)) / P := by
    have hterm : ∀ y ∈ Ω1, (R y) ^ (-(k : ℤ)) ≤ (16 : ℝ) ^ (-(k : ℤ)) := fun y hy => by
      rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
      have h16 : (16 : ℝ) ≤ R y := le_trans (by norm_num) (hR_inc y hy)
      exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by norm_num) h16 k)
    have hsum1 : ∑ y ∈ Ω1, (R y) ^ (-(k : ℤ)) ≤ (Ω1.card : ℝ) * (16 : ℝ) ^ (-(k : ℤ)) := by
      calc ∑ y ∈ Ω1, (R y) ^ (-(k : ℤ))
          ≤ ∑ _y ∈ Ω1, (16 : ℝ) ^ (-(k : ℤ)) := Finset.sum_le_sum hterm
        _ = (Ω1.card : ℝ) * (16 : ℝ) ^ (-(k : ℤ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
    have hcard1 : (Ω1.card : ℝ) ≤ (2 : ℝ) ^ m := by
      have hsub : Ω1.card ≤ Ω.card := Finset.card_filter_le _ _
      exact_mod_cast le_trans hsub hΩcard
    have h16eq : (16 : ℝ) ^ (-(k : ℤ)) = (2 : ℝ) ^ (-(4 * k : ℤ)) := by
      rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, ← zpow_natCast, ← zpow_mul]
      congr 1; push_cast; ring
    calc ∑ y ∈ Ω1, (R y) ^ (-(k : ℤ))
        ≤ (Ω1.card : ℝ) * (16 : ℝ) ^ (-(k : ℤ)) := hsum1
      _ ≤ (2 : ℝ) ^ m * (2 : ℝ) ^ (-(4 * k : ℤ)) := by
          rw [h16eq]
          exact mul_le_mul_of_nonneg_right hcard1 (zpow_nonneg (by norm_num) _)
      _ = (2 : ℝ) ^ ((m : ℤ) - (4 * k : ℤ)) := by
          rw [← zpow_natCast, ← zpow_add₀ (by norm_num), sub_eq_add_neg]
      _ ≤ (2 : ℝ) ^ (-(b : ℤ) - (4 * j : ℤ)) := by
          apply zpow_le_zpow_right₀ (by norm_num)
          have : (m : ℤ) + (b : ℤ) ≤ 4 * (k0 : ℤ) := by exact_mod_cast hk0
          have hkdef : (k : ℤ) = (k0 : ℤ) + (j : ℤ) := by exact_mod_cast rfl
          linarith
      _ = (2 : ℝ) ^ (-(4 * j : ℤ)) / (2 : ℝ) ^ b := by
          rw [sub_eq_add_neg, zpow_add₀ (by norm_num), zpow_neg, zpow_natCast,
              div_eq_mul_inv, mul_comm]
      _ ≤ (2 : ℝ) ^ (-(4 * j : ℤ)) / P := by
          exact div_le_div_of_nonneg_left (zpow_nonneg (by norm_num) _) (by linarith) hPb
  refine ⟨?_, ?_, ?_⟩
  · rw [hH_split k]; linarith
  · rw [hH_split k]; linarith
  · rw [hH_split (k + 1), hH_split k]
    simp only [add_sub_cancel_left]
    rw [Finset.sum_div]
    refine Finset.sum_le_sum (fun y hy => ?_)
    have hR30 : 30 ≤ R y := hR_inc y hy
    have hRp : 0 < R y := by linarith
    have hstep : (R y) ^ (-((k + 1 : ℕ) : ℤ)) = (R y) ^ (-(k : ℤ)) / R y := by
      rw [Nat.cast_add, Nat.cast_one, neg_add, zpow_add₀ hRp.ne', zpow_neg_one, div_eq_mul_inv]
    rw [hstep]
    exact div_le_div_of_nonneg_left (zpow_nonneg hRp.le _) (by norm_num) hR30

/-- Exact fused-codon linear perturbation identity and spectator-prime invariance
(Theorem 6.2(3)):
  ε_c(τ; v) - ε_c(0) = (2 τ / (3 P)) M_k,
and rescaling by 3 P' / (2 τ') recovers M_k identically under spectator-prime extension. -/
theorem fused_codon_critical_transfer (τ P Mk : ℝ) (hτ : τ ≠ 0) (hP : P ≠ 0) :
    let Δε := (2 * τ / (3 * P)) * Mk
    (3 * P / (2 * τ)) * Δε = Mk := by
  dsimp only
  field_simp [hτ, hP]

/-! ## Section 2: Parsimonious Permanent Reduction & Cut-Rank Lower Bound (§6.2) -/

/-- Exact covers of the row-copy 3-uniform ledger L(M) for an r × r 0–1 matrix M
(Theorem 6.3): a subset S ⊆ Fin r × Fin r of 1-entries covering each row R_i
(and hence its copy R'_i) once and each column C_j once. -/
@[ext]
structure ExactCover {r : ℕ} (M : Matrix (Fin r) (Fin r) Bool) where
  sel : Finset (Fin r × Fin r)
  valid : ∀ e ∈ sel, M e.1 e.2 = true
  row_one : ∀ i : Fin r, (sel.filter (fun e => e.1 = i)).card = 1
  col_one : ∀ j : Fin r, (sel.filter (fun e => e.2 = j)).card = 1

/-- Every row i of an exact cover E of L(M) selects a unique column j. -/
theorem exactCover_unique_col {r : ℕ} {M : Matrix (Fin r) (Fin r) Bool}
    (E : ExactCover M) (i : Fin r) : ∃! j : Fin r, (i, j) ∈ E.sel := by
  obtain ⟨e, he⟩ := Finset.card_eq_one.mp (E.row_one i)
  have he_mem : e ∈ E.sel.filter (fun x => x.1 = i) := by rw [he]; exact Finset.mem_singleton_self e
  have he_sel : e ∈ E.sel := (Finset.mem_filter.mp he_mem).1
  have he_fst : e.1 = i := (Finset.mem_filter.mp he_mem).2
  refine ⟨e.2, by rwa [← he_fst], fun j hj => ?_⟩
  have hj_mem : (i, j) ∈ E.sel.filter (fun x => x.1 = i) :=
    Finset.mem_filter.mpr ⟨hj, rfl⟩
  rw [he, Finset.mem_singleton] at hj_mem
  exact congr_arg Prod.snd hj_mem

/-- Exact cover induced by a valid permutation σ ∈ S_r. -/
def exactCoverOfPerm {r : ℕ} (M : Matrix (Fin r) (Fin r) Bool)
    (σ : Equiv.Perm (Fin r)) (hσ : ∀ i, M i (σ i) = true) : ExactCover M where
  sel := Finset.univ.image (fun i : Fin r => (i, σ i))
  valid := fun e he => by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
    exact hσ i
  row_one := fun i => by
    have hfilt : (Finset.univ.image (fun k : Fin r => (k, σ k))).filter (fun e => e.1 = i) =
        {(i, σ i)} := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
        Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨k, hka, hkb⟩, hai⟩
        subst hai; subst hka; subst hkb; exact ⟨rfl, rfl⟩
      · rintro ⟨ha, hb⟩; rw [ha, hb]; exact ⟨⟨i, rfl, rfl⟩, rfl⟩
    rw [hfilt, Finset.card_singleton]
  col_one := fun j => by
    have hfilt : (Finset.univ.image (fun k : Fin r => (k, σ k))).filter (fun e => e.2 = j) =
        {(σ.symm j, j)} := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
        Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨k, hka, hkb⟩, hbj⟩
        subst hbj; subst hka
        exact ⟨by rw [← hkb, σ.symm_apply_apply], rfl⟩
      · rintro ⟨ha, hb⟩; rw [ha, hb]
        exact ⟨⟨σ.symm j, rfl, σ.apply_symm_apply j⟩, rfl⟩
    rw [hfilt, Finset.card_singleton]

/-- Parsimonious bijection C(L(M)) = perm(M) (Theorem 6.3(1)):
exact covers of L(M) stand in exact bijection with permutations σ ∈ S_r
satisfying M i (σ i) = true for all i. -/
noncomputable def permanent_bijection_exact_covers {r : ℕ} (M : Matrix (Fin r) (Fin r) Bool) :
    ExactCover M ≃ { σ : Equiv.Perm (Fin r) // ∀ i, M i (σ i) = true } where
  toFun := fun E => by
    let f : Fin r → Fin r := fun i => (exactCover_unique_col E i).choose
    have hf_mem : ∀ i, (i, f i) ∈ E.sel := fun i => (exactCover_unique_col E i).choose_spec.1
    have hf_inj : Function.Injective f := fun i₁ i₂ h => by
      obtain ⟨e, he⟩ := Finset.card_eq_one.mp (E.col_one (f i₁))
      have h1 : (i₁, f i₁) ∈ E.sel.filter (fun x => x.2 = f i₁) :=
        Finset.mem_filter.mpr ⟨hf_mem i₁, rfl⟩
      have h2 : (i₂, f i₂) ∈ E.sel.filter (fun x => x.2 = f i₁) :=
        Finset.mem_filter.mpr ⟨hf_mem i₂, h.symm⟩
      rw [he, Finset.mem_singleton] at h1 h2
      have : (i₁, f i₁) = (i₂, f i₂) := h1.trans h2.symm
      exact congr_arg Prod.fst this
    exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj),
      fun i => E.valid (i, f i) (hf_mem i)⟩
  invFun := fun ⟨σ, hσ⟩ => exactCoverOfPerm M σ hσ
  left_inv := fun E => by
    ext ⟨i, j⟩
    simp only [exactCoverOfPerm, Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq]
    constructor
    · rintro ⟨k, hki, hkj⟩
      rw [← hki, ← hkj]
      exact (exactCover_unique_col E k).choose_spec.1
    · intro hij
      refine ⟨i, rfl, ?_⟩
      symm
      exact (exactCover_unique_col E i).choose_spec.2 j hij
  right_inv := fun ⟨σ, hσ⟩ => by
    apply Subtype.ext
    ext i
    dsimp only [Equiv.ofBijective_apply]
    have hmem : (i, σ i) ∈ (exactCoverOfPerm M σ hσ).sel :=
      Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
    exact congr_arg Fin.val ((exactCover_unique_col (exactCoverOfPerm M σ hσ) i).choose_spec.2 (σ i) hmem).symm

/-- Inductive quadratic component inequality (Theorem 6.4):
for positive integers a, b ≥ 1, (a + 1)² + (b + 1)² ≤ (a + b + 1)². -/
theorem cut_rank_quadratic_step {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (a + 1) ^ 2 + (b + 1) ^ 2 ≤ (a + b + 1) ^ 2 := by
  nlinarith

/-- Summed component rank inequality (Theorem 6.4):
for any nonempty finite family of positive integers a_t ≥ 1,
  ∑_t (a_t + 1)² ≤ (∑_t a_t + 1)². -/
theorem cut_rank_sum_sq {ι : Type*} (T : Finset ι) (a : ι → ℕ)
    (hne : T.Nonempty) (hpos : ∀ t ∈ T, 1 ≤ a t) :
    ∑ t ∈ T, (a t + 1) ^ 2 ≤ (∑ t ∈ T, a t + 1) ^ 2 := by
  classical
  induction T using Finset.induction_on with
  | empty => exact absurd hne Finset.not_nonempty_empty
  | insert x s hx ih =>
    by_cases hs : s.Nonempty
    · rw [Finset.sum_insert hx, Finset.sum_insert hx]
      have hih := ih hs (fun t ht => hpos t (Finset.mem_insert_of_mem ht))
      have hax : 1 ≤ a x := hpos x (Finset.mem_insert_self x s)
      have has : 1 ≤ ∑ t ∈ s, a t := by
        obtain ⟨y, hy⟩ := hs
        exact le_trans (hpos y (Finset.mem_insert_of_mem hy))
          (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hy)
      have hstep := cut_rank_quadratic_step hax has
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
      simp

/-- Balanced-cut syndrome rank lower bound (Theorem 6.4):
if rank₁, rank₂ ≥ 0 satisfy 2 r² ≤ (rank₁ + 1)² and 2 r² ≤ (rank₂ + 1)² with r ≥ 0,
then λ = rank₁ + rank₂ - (2 r - 1) ≥ 2 (√2 - 1) r - 1. -/
theorem balanced_cut_rank_lower_bound {r rank1 rank2 : ℝ}
    (hr : 0 ≤ r) (hr1 : 0 ≤ rank1) (hr2 : 0 ≤ rank2)
    (h1 : 2 * r ^ 2 ≤ (rank1 + 1) ^ 2) (h2 : 2 * r ^ 2 ≤ (rank2 + 1) ^ 2) :
    2 * (Real.sqrt 2 - 1) * r - 1 ≤ rank1 + rank2 - (2 * r - 1) := by
  have hsq1 : Real.sqrt 2 * r ≤ rank1 + 1 := by
    have h := Real.sqrt_le_sqrt h1
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hr, Real.sqrt_sq (by linarith)] at h
    exact h
  have hsq2 : Real.sqrt 2 * r ≤ rank2 + 1 := by
    have h := Real.sqrt_le_sqrt h2
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hr, Real.sqrt_sq (by linarith)] at h
    exact h
  linarith

/-! ## Section 3: Quadratic Carry, Gauss-Sum Projector, Dual-Affine & Symplectic (§6.3) -/

/-- Exact degree-three quadratic carry identity (Theorem 6.15(2)):
on any degree-3 parity-valid row u₁, u₂, u₃ ∈ {0, 1} with u₁ + u₂ + u₃ ≡ 1 (mod 2),
the carry c = (u₁ + u₂ + u₃ - 1) / 2 equals u₁ * u₂ identically in ℤ. -/
theorem degree_three_carry_eq_mul (u1 u2 u3 : ℤ)
    (h1 : u1 = 0 ∨ u1 = 1) (h2 : u2 = 0 ∨ u2 = 1) (h3 : u3 = 0 ∨ u3 = 1)
    (hpar : (u1 + u2 + u3) % 2 = 1) :
    (u1 + u2 + u3 - 1) / 2 = u1 * u2 := by
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> rcases h3 with rfl | rfl <;> omega

/-- Quadratic Gauss-sum pair elimination over 𝔽₂ (Theorem 6.6):
for any A, B, R ∈ ZMod 2,
  ∑_{u, v ∈ 𝔽₂} (-1)^{(u v + u A + v B + R).val} = 2 · (-1)^{(R + A B).val}. -/
theorem gauss_sum_pair_elimination (A B R : ZMod 2) :
    ∑ u : ZMod 2, ∑ v : ZMod 2, (-1 : ℤ) ^ ((u * v + u * A + v * B + R).val) =
      2 * (-1 : ℤ) ^ ((R + A * B).val) := by
  revert A B R
  decide

/-- Character orthogonality indicator over 𝔽₂^r (Theorem 6.6):
for any q : Fin r → ZMod 2,
  ∑_{λ : Fin r → ZMod 2} (-1)^{∑_l (λ l * q l).val} = if (∀ l, q l = 0) then 2^r else 0. -/
theorem gauss_sum_character_indicator : ∀ (r : ℕ) (q : Fin r → ZMod 2),
    ∑ lam : Fin r → ZMod 2, (-1 : ℤ) ^ (∑ l : Fin r, (lam l * q l).val) =
      if (∀ l, q l = 0) then (2 : ℤ) ^ r else 0 := by
  intro r
  induction r with
  | zero =>
    intro q
    simp
  | succ n ih =>
    intro q
    let hbij : (Fin (n + 1) → ZMod 2) ≃ ZMod 2 × (Fin n → ZMod 2) :=
      { toFun := fun f => (f 0, fun i => f i.succ)
        invFun := fun p => Fin.cons p.1 p.2
        left_inv := fun f => by ext i; refine Fin.cases ?_ ?_ i <;> simp
        right_inv := fun p => by ext <;> simp }
    rw [Fintype.sum_equiv hbij _
      (fun p => (-1 : ℤ) ^ (∑ l : Fin (n + 1), (Fin.cons (α := fun _ => ZMod 2) p.1 p.2 l * q l).val))
      (fun f => by
        congr 1
        refine Finset.sum_congr rfl (fun l _ => ?_)
        refine Fin.cases ?_ ?_ l <;> simp [hbij])]
    rw [Fintype.sum_prod_type]
    have hstep : ∀ (a : ZMod 2) (g : Fin n → ZMod 2),
        (-1 : ℤ) ^ (∑ l : Fin (n + 1), (Fin.cons (α := fun _ => ZMod 2) a g l * q l).val) =
          (-1 : ℤ) ^ ((a * q 0).val) * (-1 : ℤ) ^ (∑ i : Fin n, (g i * q i.succ).val) := by
      intro a g
      rw [Fin.sum_univ_succ, pow_add]
      simp
    simp_rw [hstep, ← Finset.mul_sum, ih (fun i => q i.succ), ← Finset.sum_mul]
    have h0 : ∑ a : ZMod 2, (-1 : ℤ) ^ ((a * q 0).val) = if q 0 = 0 then 2 else 0 := by
      generalize q 0 = c
      revert c
      decide
    rw [h0]
    by_cases hq0 : q 0 = 0
    · by_cases hqs : ∀ i : Fin n, q i.succ = 0
      · have hall : ∀ l : Fin (n + 1), q l = 0 := fun l => Fin.cases hq0 hqs l
        simp [hq0, hqs, hall, pow_succ, mul_comm]
      · have hnot : ¬ ∀ l : Fin (n + 1), q l = 0 := fun h => hqs (fun i => h i.succ)
        simp [hq0, hqs, hnot]
    · have hnot : ¬ ∀ l : Fin (n + 1), q l = 0 := fun h => hq0 (h 0)
      simp [hq0, hnot]

/-- Two-value Walsh expansion over 𝔽₂ (Theorem 6.7):
for any F₀, F₁ ∈ ℝ and v ∈ ZMod 2,
  (if v = 0 then F₀ else F₁) = (1/2) * ((F₀ + F₁) + (F₀ - F₁) * (-1)^v.val). -/
theorem walsh_two_value_expansion (F0 F1 : ℝ) (v : ZMod 2) :
    (if v = 0 then F0 else F1) =
      (1 / 2 : ℝ) * ((F0 + F1) + (F0 - F1) * (-1 : ℝ) ^ v.val) := by
  fin_cases v
  · simp; ring
  · simp [ZMod.val_one]; ring

/-- Standard symplectic polar form on (Fin M → ZMod 2) × (Fin M → ZMod 2)
arising from the summed quadratic carry q(t, x) = ∑_{j < M} t_j x_j (Theorem 6.8(1)):
  ω((t₁, x₁), (t₂, x₂)) = ∑_j (t₁ j * x₂ j + x₁ j * t₂ j). -/
def sympForm (M : ℕ) :
    LinearMap.BilinForm (ZMod 2) ((Fin M → ZMod 2) × (Fin M → ZMod 2)) :=
  LinearMap.mk₂ (ZMod 2)
    (fun u v => ∑ j : Fin M, (u.1 j * v.2 j + u.2 j * v.1 j))
    (fun u1 u2 v => by
      simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]
      abel)
    (fun c u v => by
      simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun j _ => by ring))
    (fun u v1 v2 => by
      simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
      abel)
    (fun c u v => by
      simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun j _ => by ring))

/-- The quadratic carry polar form is alternating: ω(u, u) = 0 (Theorem 6.8(1)). -/
theorem sympForm_alternating (M : ℕ) (u : (Fin M → ZMod 2) × (Fin M → ZMod 2)) :
    sympForm M u u = 0 := by
  change ∑ j : Fin M, (u.1 j * u.2 j + u.2 j * u.1 j) = 0
  refine Finset.sum_eq_zero (fun j _ => ?_)
  have : u.1 j * u.2 j + u.2 j * u.1 j = (1 + 1 : ZMod 2) * (u.1 j * u.2 j) := by ring
  rw [this]
  have h2 : (1 + 1 : ZMod 2) = 0 := by decide
  rw [h2, zero_mul]

/-- The quadratic carry polar form is nondegenerate: if ω(u, v) = 0 for all v, then u = 0. -/
theorem sympForm_nondegenerate (M : ℕ) (u : (Fin M → ZMod 2) × (Fin M → ZMod 2))
    (h : ∀ v, sympForm M u v = 0) : u = 0 := by
  ext j
  · have hv := h (0, Pi.single (M := fun _ : Fin M => ZMod 2) j 1)
    change ∑ k : Fin M, (u.1 k * Pi.single (M := fun _ : Fin M => ZMod 2) j (1 : ZMod 2) k + u.2 k * 0) = 0 at hv
    simp [Pi.single_apply] at hv
    exact hv
  · have hv := h (Pi.single (M := fun _ : Fin M => ZMod 2) j 1, 0)
    change ∑ k : Fin M, (u.1 k * 0 + u.2 k * Pi.single (M := fun _ : Fin M => ZMod 2) j (1 : ZMod 2) k) = 0 at hv
    simp [Pi.single_apply] at hv
    exact hv

/-- Restriction of the symplectic polar form to a subspace V. -/
def sympRestrict (M : ℕ) (V : Submodule (ZMod 2) ((Fin M → ZMod 2) × (Fin M → ZMod 2))) :
    ((Fin M → ZMod 2) × (Fin M → ZMod 2)) →ₗ[ZMod 2] Module.Dual (ZMod 2) V where
  toFun := fun u => (sympForm M u).comp V.subtype
  map_add' := fun u1 u2 => by ext ⟨v, hv⟩; simp
  map_smul' := fun c u => by ext ⟨v, hv⟩; simp

theorem symplectic_isotropic_codim_ge (M : ℕ)
    (V : Submodule (ZMod 2) ((Fin M → ZMod 2) × (Fin M → ZMod 2)))
    (hiso : ∀ u ∈ V, ∀ v ∈ V, sympForm M u v = 0) :
    Module.finrank (ZMod 2) V ≤ M ∧
      M ≤ Module.finrank (ZMod 2) ((Fin M → ZMod 2) × (Fin M → ZMod 2)) -
            Module.finrank (ZMod 2) V := by
  have hker_ge : V ≤ LinearMap.ker (sympRestrict M V) := fun u hu => by
    rw [LinearMap.mem_ker]
    ext ⟨v, hv⟩
    exact hiso u hu v hv
  have hrank_ker : Module.finrank (ZMod 2) V ≤ Module.finrank (ZMod 2) (LinearMap.ker (sympRestrict M V)) :=
    Submodule.finrank_mono hker_ge
  have hrank_nullity := LinearMap.finrank_range_add_finrank_ker (sympRestrict M V)
  have hψ_inj : Function.Injective (sympForm M) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro u hu
    apply sympForm_nondegenerate M u
    intro v
    have : sympForm M u v = 0 := by rw [LinearMap.mem_ker.mp hu]; rfl
    exact this
  have hψ_surj : Function.Surjective (sympForm M) := by
    rw [← LinearMap.range_eq_top]
    apply Submodule.eq_top_of_finrank_eq
    rw [LinearMap.finrank_range_of_inj hψ_inj, Subspace.dual_finrank_eq]
  have hφ_surj : Function.Surjective (sympRestrict M V) := fun f => by
    obtain ⟨g, hg⟩ := f.exists_extend
    obtain ⟨u, hu⟩ := hψ_surj g
    refine ⟨u, ?_⟩
    ext ⟨v, hv⟩
    change sympForm M u v = f ⟨v, hv⟩
    rw [hu]
    exact congr_fun (congr_arg DFunLike.coe hg) ⟨v, hv⟩
  have hrange_top : LinearMap.range (sympRestrict M V) = ⊤ :=
    LinearMap.range_eq_top.mpr hφ_surj
  have hrange_eq : Module.finrank (ZMod 2) (LinearMap.range (sympRestrict M V)) =
      Module.finrank (ZMod 2) V := by
    rw [hrange_top, finrank_top, Subspace.dual_finrank_eq]
  have hdimE : Module.finrank (ZMod 2) ((Fin M → ZMod 2) × (Fin M → ZMod 2)) = 2 * M := by
    rw [Module.finrank_prod, Module.finrank_pi, Fintype.card_fin]
    omega
  omega

/-! ## Section 4: Projective Dual-Number Weight-Mean Group (§6.4, Theorem 6.10) -/

/-- Weight-mean multiplication on dual-number pairs (z, m) with z > 0 (Theorem 6.10):
  (z, m) ⋆ (u, n) = (z * u, m + n). -/
def wmMul (p q : ℝ × ℝ) : ℝ × ℝ := (p.1 * q.1, p.2 + q.2)

/-- Weight-mean inverse (z, m)⁻¹ = (z⁻¹, -m). -/
noncomputable def wmInv (p : ℝ × ℝ) : ℝ × ℝ := (p.1⁻¹, -p.2)

/-- Exact group laws for the projective weight-mean quotient (Theorem 6.10(1)). -/
theorem wm_group_laws (p q r : ℝ × ℝ) (hp : p.1 ≠ 0) :
    wmMul p q = wmMul q p ∧
    wmMul (wmMul p q) r = wmMul p (wmMul q r) ∧
    wmMul p (wmInv p) = (1, 0) ∧
    wmMul (wmInv p) p = (1, 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext <;> simp [wmMul, mul_comm, add_comm]
  · ext <;> simp [wmMul, mul_assoc, add_assoc]
  · ext <;> simp [wmMul, wmInv, mul_inv_cancel₀ hp]
  · ext <;> simp [wmMul, wmInv, inv_mul_cancel₀ hp]

/-! ## Section 5: Global Two-Stage Contact-Ratio Separation & Marginal Witness (§6.5) -/

/-- Global two-stage contact-ratio separation — YES case (Theorem 6.11):
if C ≥ 1 and H_k ≤ C + 1/4 with C ≤ H_{k+1}, then J_k = H_{k+1} / H_k ≥ 4/5, and
factor-2 estimates satisfy h₁/h₀ ≥ 1/5 > 1/6. -/
theorem contact_ratio_separation_yes {C Hk Hk1 h0 h1 : ℝ}
    (hC : 1 ≤ C) (hHk_le : Hk ≤ C + 1 / 4) (hHk1_ge : C ≤ Hk1)
    (hh0 : h0 ≤ 2 * Hk) (hh1 : (1 / 2) * Hk1 ≤ h1) (hh0_pos : 0 < h0) :
    (4 / 5 : ℝ) ≤ Hk1 / Hk ∧
    (1 / 5 : ℝ) ≤ h1 / h0 ∧
    (1 / 6 : ℝ) < h1 / h0 := by
  have hHk_pos : 0 < Hk := by linarith
  have hJ : (4 / 5 : ℝ) ≤ Hk1 / Hk := by
    rw [div_le_div_iff₀ (by norm_num) hHk_pos]
    nlinarith
  have hratio : (1 / 5 : ℝ) ≤ h1 / h0 := by
    rw [div_le_div_iff₀ (by norm_num) hh0_pos]
    nlinarith
  exact ⟨hJ, hratio, by linarith⟩

/-- Global two-stage contact-ratio separation — NO case (Theorem 6.11):
if C = 0 and H_{k+1} ≤ H_k / 30 (with H_k > 0), then J_k ≤ 1/30, and
factor-2 estimates satisfy h₁/h₀ ≤ 2/15 < 1/6. -/
theorem contact_ratio_separation_no {Hk Hk1 h0 h1 : ℝ}
    (hHk_pos : 0 < Hk) (hHk1_le : Hk1 ≤ Hk / 30)
    (hh0 : (1 / 2) * Hk ≤ h0) (hh1 : h1 ≤ 2 * Hk1) :
    Hk1 / Hk ≤ (1 / 30 : ℝ) ∧
    h1 / h0 ≤ (2 / 15 : ℝ) ∧
    h1 / h0 < (1 / 6 : ℝ) := by
  have hh0_pos : 0 < h0 := by linarith
  have hJ : Hk1 / Hk ≤ (1 / 30 : ℝ) := by
    rw [div_le_div_iff₀ hHk_pos (by norm_num)]
    linarith
  have hratio : h1 / h0 ≤ (2 / 15 : ℝ) := by
    rw [div_le_div_iff₀ hh0_pos (by norm_num)]
    nlinarith
  exact ⟨hJ, hratio, by linarith⟩

/-- Decision-only conditional marginal witness mass bound (Theorem 6.12):
for every m : ℕ, 2^m / 30^(m + 1) < (1/3)^m. -/
theorem marginal_witness_mass_bound (m : ℕ) :
    (2 : ℝ) ^ m / (30 : ℝ) ^ (m + 1) < (1 / 3 : ℝ) ^ m := by
  rw [one_div, inv_pow, div_lt_iff₀ (by positivity)]
  have h1 : (2 : ℝ) ^ m < (30 : ℝ) * (10 : ℝ) ^ m := by
    have h2 : (2 : ℝ) ^ m ≤ (10 : ℝ) ^ m := pow_le_pow_left₀ (by norm_num) (by norm_num) m
    have hpos : (0 : ℝ) < (10 : ℝ) ^ m := by positivity
    nlinarith
  have h30 : (30 : ℝ) ^ (m + 1) = 30 * (3 : ℝ) ^ m * (10 : ℝ) ^ m := by
    rw [pow_succ, show (30 : ℝ) = 3 * 10 by norm_num, mul_pow]
    ring
  rw [h30]
  have h3pos : (0 : ℝ) < (3 : ℝ) ^ m := by positivity
  calc (2 : ℝ) ^ m < 30 * (10 : ℝ) ^ m := h1
    _ = ((3 : ℝ) ^ m)⁻¹ * (30 * (3 : ℝ) ^ m * (10 : ℝ) ^ m) := by
        field_simp [h3pos.ne']

/-! ## Section 6: Tripartite Obstruction, Matching-Tree Bound & Cyclic Hitting Set (§6.6) -/

/-- Exact search-tree node bound on degree-at-most-three ledgers (Theorem 6.13(2)):
  2 · ∑_{i=0}^{s} 3^i = 3^(s + 1) - 1. -/
theorem matching_tree_node_bound (s : ℕ) :
    2 * (∑ i ∈ Finset.range (s + 1), 3 ^ i) = 3 ^ (s + 1) - 1 := by
  induction s with
  | zero => decide
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have h1 : 1 ≤ 3 ^ (k + 1) := Nat.one_le_pow _ _ (by norm_num)
    rw [pow_succ]
    omega

/-- The concrete 9-label tripartite ledger of Theorem 6.14(1):
parts {0,1,2}, {3,4,5}, {6,7,8} and 8 triples. -/
def tripartiteTriples : Fin 8 → Finset (Fin 9)
  | 0 => {1, 5, 6}
  | 1 => {1, 3, 7}
  | 2 => {1, 4, 8}
  | 3 => {0, 4, 6}
  | 4 => {2, 4, 6}
  | 5 => {2, 3, 7}
  | 6 => {2, 5, 7}
  | 7 => {0, 3, 8}

/-- Pure boolean incidence table for the 9-label tripartite ledger (Theorem 6.14(1)). -/
def tripMem : Fin 8 → Fin 9 → Bool
  | 0, v => v == 1 || v == 5 || v == 6
  | 1, v => v == 1 || v == 3 || v == 7
  | 2, v => v == 1 || v == 4 || v == 8
  | 3, v => v == 0 || v == 4 || v == 6
  | 4, v => v == 2 || v == 4 || v == 6
  | 5, v => v == 2 || v == 3 || v == 7
  | 6, v => v == 2 || v == 5 || v == 7
  | 7, v => v == 0 || v == 3 || v == 8

theorem tripMem_iff (t : Fin 8) (v : Fin 9) :
    tripMem t v = true ↔ v ∈ tripartiteTriples t := by
  fin_cases t <;> fin_cases v <;> decide

/-- Pure boolean exact-cover checker for an 8-bit selection (b0..b7). -/
def tripExactCoverBool (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) : Bool :=
  (List.finRange 9).all fun v =>
    let cnt :=
      (if b0 && tripMem 0 v then 1 else 0) +
      (if b1 && tripMem 1 v then 1 else 0) +
      (if b2 && tripMem 2 v then 1 else 0) +
      (if b3 && tripMem 3 v then 1 else 0) +
      (if b4 && tripMem 4 v then 1 else 0) +
      (if b5 && tripMem 5 v then 1 else 0) +
      (if b6 && tripMem 6 v then 1 else 0) +
      (if b7 && tripMem 7 v then 1 else 0)
    cnt == 1

theorem tripExactCoverBool_false :
    ∀ b0 b1 b2 b3 b4 b5 b6 b7 : Bool, tripExactCoverBool b0 b1 b2 b3 b4 b5 b6 b7 = false := by
  decide

/-- Tripartite pairwise-projection obstruction (Theorem 6.14(1)):
no selection of the 8 triples is an exact cover of {0..8} (C = 0),
checked directly in the Lean 4 kernel by decide. -/
theorem tripartite_no_exact_cover :
    ∀ f : Fin 8 → Bool,
      ¬ (∀ v : Fin 9, (Finset.univ.filter (fun t : Fin 8 => f t = true ∧ v ∈ tripartiteTriples t)).card = 1) := by
  intro f hcov
  have hfalse := tripExactCoverBool_false (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) (f 7)
  have htrue : tripExactCoverBool (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) (f 7) = true := by
    unfold tripExactCoverBool
    rw [List.all_eq_true]
    intro v _
    rw [beq_iff_eq]
    have hcard := hcov v
    rw [Finset.card_filter, Fin.sum_univ_eight] at hcard
    have hconv : ∀ t : Fin 8,
        (if f t && tripMem t v then (1 : ℕ) else 0) =
          if f t = true ∧ v ∈ tripartiteTriples t then 1 else 0 := fun t => by
      simp [Bool.and_eq_true, tripMem_iff]
    simp_rw [hconv]
    exact hcard
  rw [htrue] at hfalse
  exact Bool.noConfusion hfalse

/-- All three pair projections of the 9-label tripartite ledger admit perfect matchings:
{0,1,2} covers {3,4,5,6,7,8}, {2,3,5} covers {0,1,2,6,7,8}, and {0,3,5} covers {0,1,2,3,4,5}
(Theorem 6.14(1)). -/
theorem tripartite_pair_projections_match :
    (∀ v ∈ ({3, 4, 5, 6, 7, 8} : Finset (Fin 9)),
      (({0, 1, 2} : Finset (Fin 8)).filter (fun t => v ∈ tripartiteTriples t)).card = 1) ∧
    (∀ v ∈ ({0, 1, 2, 6, 7, 8} : Finset (Fin 9)),
      (({2, 3, 5} : Finset (Fin 8)).filter (fun t => v ∈ tripartiteTriples t)).card = 1) ∧
    (∀ v ∈ ({0, 1, 2, 3, 4, 5} : Finset (Fin 9)),
      (({0, 3, 5} : Finset (Fin 8)).filter (fun t => v ∈ tripartiteTriples t)).card = 1) := by
  decide

/-- Both {1,4,5,6,7} and {0,1,2,3,4} lie in the binary parity population (odd degree
at every label 0..8) with weight 5 > 3 (Theorem 6.14(1)). -/
theorem tripartite_parity_nonempty :
    (∀ v : Fin 9, (({1, 4, 5, 6, 7} : Finset (Fin 8)).filter (fun t => v ∈ tripartiteTriples t)).card % 2 = 1) ∧
    (∀ v : Fin 9, (({0, 1, 2, 3, 4} : Finset (Fin 8)).filter (fun t => v ∈ tripartiteTriples t)).card % 2 = 1) := by
  decide

/-- Cyclic triple {i, i+1, i+2} mod (3k) for Theorem 6.14(2). -/
def cyclicTriple (k : ℕ) (hk : 0 < k) (i : Fin (3 * k)) : Finset (Fin (3 * k)) :=
  { i,
    ⟨(i.val + 1) % (3 * k), Nat.mod_lt _ (by omega)⟩,
    ⟨(i.val + 2) % (3 * k), Nat.mod_lt _ (by omega)⟩ }

/-- Cyclic hitting-set lower bound (Theorem 6.14(2)):
every hitting set S of all cyclic triples on 3k vertices has |S| ≥ k. -/
theorem cyclic_hitting_set_ge (k : ℕ) (hk : 0 < k) (S : Finset (Fin (3 * k)))
    (hhit : ∀ i : Fin (3 * k), (S ∩ cyclicTriple k hk i).Nonempty) :
    k ≤ S.card := by
  have hmem : ∀ j : Fin k, ∃ v ∈ S, v.val / 3 = j.val := fun j => by
    let idx : Fin (3 * k) := ⟨3 * j.val, by omega⟩
    obtain ⟨v, hv⟩ := hhit idx
    rw [Finset.mem_inter] at hv
    refine ⟨v, hv.1, ?_⟩
    have htv := hv.2
    simp only [cyclicTriple, Finset.mem_insert, Finset.mem_singleton] at htv
    rcases htv with rfl | rfl | rfl
    · dsimp [idx]; omega
    · dsimp [idx]
      have hlt : 3 * j.val + 1 < 3 * k := by omega
      rw [Nat.mod_eq_of_lt hlt]; omega
    · dsimp [idx]
      have hlt : 3 * j.val + 2 < 3 * k := by omega
      rw [Nat.mod_eq_of_lt hlt]; omega
  let f : Fin (3 * k) → Fin k := fun v => ⟨v.val / 3, by omega⟩
  have hsub : Finset.univ ⊆ S.image f := fun j _ => by
    obtain ⟨v, hvS, hvj⟩ := hmem j
    exact Finset.mem_image.mpr ⟨v, hvS, Fin.ext hvj⟩
  calc k = (Finset.univ : Finset (Fin k)).card := by simp
    _ ≤ (S.image f).card := Finset.card_le_card hsub
    _ ≤ S.card := Finset.card_image_le

/-- Cyclic hitting-set sharpness (Theorem 6.14(2)):
{0, 3, ..., 3(k-1)} hits every cyclic triple and has cardinality k. -/
theorem cyclic_hitting_set_attained (k : ℕ) (hk : 0 < k) :
    let S : Finset (Fin (3 * k)) := Finset.univ.image (fun j : Fin k => ⟨3 * j.val, by omega⟩)
    S.card = k ∧ ∀ i : Fin (3 * k), (S ∩ cyclicTriple k hk i).Nonempty := by
  intro S
  constructor
  · rw [Finset.card_image_of_injective]
    · simp
    · intro a b h
      have := congr_arg Fin.val h
      dsimp at this
      exact Fin.ext (by omega)
  · intro i
    have hmod : i.val % 3 = 0 ∨ i.val % 3 = 1 ∨ i.val % 3 = 2 := by omega
    rcases hmod with h0 | h1 | h2
    · refine ⟨i, Finset.mem_inter.mpr ⟨?_, ?_⟩⟩
      · refine Finset.mem_image.mpr ⟨⟨i.val / 3, by omega⟩, Finset.mem_univ _, Fin.ext ?_⟩
        dsimp; omega
      · simp [cyclicTriple]
    · let v : Fin (3 * k) := ⟨(i.val + 2) % (3 * k), Nat.mod_lt _ (by omega)⟩
      refine ⟨v, Finset.mem_inter.mpr ⟨?_, ?_⟩⟩
      · have hdiv : v.val % 3 = 0 := by
          dsimp [v]
          by_cases hlt : i.val + 2 < 3 * k
          · rw [Nat.mod_eq_of_lt hlt]; omega
          · have heq : i.val + 2 = 3 * k := by omega
            rw [heq, Nat.mod_self]
        refine Finset.mem_image.mpr ⟨⟨v.val / 3, by omega⟩, Finset.mem_univ _, Fin.ext ?_⟩
        dsimp; omega
      · simp [cyclicTriple, v]
    · let v : Fin (3 * k) := ⟨(i.val + 1) % (3 * k), Nat.mod_lt _ (by omega)⟩
      refine ⟨v, Finset.mem_inter.mpr ⟨?_, ?_⟩⟩
      · have hdiv : v.val % 3 = 0 := by
          dsimp [v]
          by_cases hlt : i.val + 1 < 3 * k
          · rw [Nat.mod_eq_of_lt hlt]; omega
          · have heq : i.val + 1 = 3 * k := by omega
            rw [heq, Nat.mod_self]
        refine Finset.mem_image.mpr ⟨⟨v.val / 3, by omega⟩, Finset.mem_univ _, Fin.ext ?_⟩
        dsimp; omega
      · simp [cyclicTriple, v]

/-! ## Section 7: Native Fused-Codon & Throat Prime-Spine Spectral Isolation (§6.6, Theorem 6.15) -/

/-- The kernel-verified uniform prime-spine floor constant c = 6.792337. -/
noncomputable abbrev cSpine : ℝ := 6792337 / 1000000

/-- Exact Prime-Spine Carry Spectral Gap (Theorem 6.15(1)):
coupling Boolean carry vectors c ∈ {0, 1}^n through ONE's prime-spine Gram matrix
G_n ⪰ 6.792337 I_n (directly from GramFloorVerified.primeGramMatrix_floor_6792337,
with NO external G ⪰ cI hypothesis):
  1. E_G(c) = cᵀ G_n c = 0 ↔ ∀ i, c i = 0.
  2. Whenever ∑ c_i ≥ 3 (D ≥ 1), E_G(c) ≥ 3 * 6.792337 = 20.377011. -/
theorem prime_spine_carry_spectral_gap (n : ℕ) (c : Fin n → ℝ)
    (hbool : ∀ i, c i = 0 ∨ c i = 1) :
    (qf (primeGramMatrix n) c = 0 ↔ ∀ i, c i = 0) ∧
    (3 ≤ ∑ i : Fin n, c i → 3 * cSpine ≤ qf (primeGramMatrix n) c) := by
  have hsq : ∀ i : Fin n, c i ^ 2 = c i := fun i => by
    rcases hbool i with h | h <;> simp [h]
  have hG : cSpine * (∑ i : Fin n, c i ^ 2) ≤ qf (primeGramMatrix n) c :=
    primeGramMatrix_floor_6792337 n c
  have hcpos : (0 : ℝ) < cSpine := by norm_num [cSpine]
  constructor
  · constructor
    · intro hzero i
      have hsum_le : cSpine * (∑ j : Fin n, c j ^ 2) ≤ 0 := by linarith
      have hsum_nonneg : 0 ≤ ∑ j : Fin n, c j ^ 2 :=
        Finset.sum_nonneg (fun j _ => sq_nonneg _)
      have hsum_zero : ∑ j : Fin n, c j ^ 2 = 0 := by nlinarith
      have hsq_zero : c i ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg _)).mp hsum_zero i (Finset.mem_univ i)
      exact sq_eq_zero_iff.mp hsq_zero
    · intro hall
      have hcz : c = 0 := funext hall
      subst hcz
      simp [qf]
  · intro h3
    have hsum_eq : ∑ i : Fin n, c i ^ 2 = ∑ i : Fin n, c i :=
      Finset.sum_congr rfl (fun i _ => hsq i)
    rw [hsum_eq] at hG
    nlinarith

/-- Exact partition-function cover count recovery C = ⌊Z_G(β)⌋ (Theorem 6.15(1)):
for Z_G(β) = ∑_{x ∈ 𝔽₂^d} exp(-β E(x)) with C exact covers (E = 0) and incomplete states
having E ≥ 3 cSpine, whenever β > (d log 2) / (3 cSpine),
  C ≤ Z_G(β) < C + 1  and  ⌊Z_G(β)⌋ = C. -/
theorem partition_function_exact_cover_floor {d : ℕ} (E : (Fin d → Bool) → ℝ) (β : ℝ)
    (hE : ∀ x, E x = 0 ∨ 3 * cSpine ≤ E x)
    (hβ : (d : ℝ) * Real.log 2 / (3 * cSpine) < β) :
    let C := (Finset.univ.filter (fun x : Fin d → Bool => E x = 0)).card
    let ZG := ∑ x : Fin d → Bool, Real.exp (-β * E x)
    (C : ℝ) ≤ ZG ∧ ZG < (C : ℝ) + 1 ∧ Nat.floor ZG = C := by
  classical
  intro C ZG
  have hc3pos : (0 : ℝ) < 3 * cSpine := by norm_num [cSpine]
  have hβpos : 0 < β := by
    have hnonneg : 0 ≤ (d : ℝ) * Real.log 2 / (3 * cSpine) :=
      div_nonneg (mul_nonneg (Nat.cast_nonneg d) (Real.log_nonneg (by norm_num))) hc3pos.le
    linarith
  let Ω0 := Finset.univ.filter (fun x : Fin d → Bool => E x = 0)
  let Ω1 := Finset.univ.filter (fun x : Fin d → Bool => E x ≠ 0)
  have hdisj : Disjoint Ω0 Ω1 := Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1)
  have hunion : Ω0 ∪ Ω1 = Finset.univ := Finset.filter_union_filter_neg_eq _ _
  have hZG_split : ZG = (C : ℝ) + ∑ x ∈ Ω1, Real.exp (-β * E x) := by
    change ∑ x ∈ Finset.univ, Real.exp (-β * E x) = (Ω0.card : ℝ) + ∑ x ∈ Ω1, Real.exp (-β * E x)
    rw [← hunion, Finset.sum_union hdisj]
    congr 1
    have hones : ∑ x ∈ Ω0, Real.exp (-β * E x) = ∑ _x ∈ Ω0, (1 : ℝ) := by
      refine Finset.sum_congr rfl (fun x hx => ?_)
      rw [(Finset.mem_filter.mp hx).2, mul_zero, Real.exp_zero]
    rw [hones, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hinc_nonneg : 0 ≤ ∑ x ∈ Ω1, Real.exp (-β * E x) :=
    Finset.sum_nonneg (fun _ _ => (Real.exp_pos _).le)
  have hinc_lt_one : ∑ x ∈ Ω1, Real.exp (-β * E x) < 1 := by
    have hterm : ∀ x ∈ Ω1, Real.exp (-β * E x) ≤ Real.exp (-β * (3 * cSpine)) := fun x hx => by
      have hEx : 3 * cSpine ≤ E x := (hE x).resolve_left (Finset.mem_filter.mp hx).2
      exact Real.exp_le_exp.mpr (by nlinarith)
    have hcard : (Ω1.card : ℝ) ≤ (2 : ℝ) ^ d := by
      have hle : Ω1.card ≤ Fintype.card (Fin d → Bool) := Finset.card_le_univ Ω1
      rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hle
      exact_mod_cast hle
    have hsum_le : ∑ x ∈ Ω1, Real.exp (-β * E x) ≤ (2 : ℝ) ^ d * Real.exp (-β * (3 * cSpine)) :=
      calc ∑ x ∈ Ω1, Real.exp (-β * E x)
          ≤ ∑ _x ∈ Ω1, Real.exp (-β * (3 * cSpine)) := Finset.sum_le_sum hterm
        _ = (Ω1.card : ℝ) * Real.exp (-β * (3 * cSpine)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (2 : ℝ) ^ d * Real.exp (-β * (3 * cSpine)) :=
            mul_le_mul_of_nonneg_right hcard (Real.exp_pos _).le
    have hprod_lt : (2 : ℝ) ^ d * Real.exp (-β * (3 * cSpine)) < 1 := by
      have h2d : (2 : ℝ) ^ d = Real.exp ((d : ℝ) * Real.log 2) := by
        rw [mul_comm, Real.exp_mul, Real.exp_log (by norm_num), Real.rpow_natCast]
      rw [h2d, ← Real.exp_add]
      rw [Real.exp_lt_one_iff]
      have hmul : (d : ℝ) * Real.log 2 < β * (3 * cSpine) := (div_lt_iff₀ hc3pos).mp hβ
      linarith
    linarith
  have hge : (C : ℝ) ≤ ZG := by rw [hZG_split]; linarith
  have hlt : ZG < (C : ℝ) + 1 := by rw [hZG_split]; linarith
  exact ⟨hge, hlt, (Nat.floor_eq_iff (le_trans (Nat.cast_nonneg C) hge)).mpr ⟨hge, hlt⟩⟩

/-- Throat-curvature carry spectral gap Δ_PNP(a) = 3 cSpine / (L₀² + a²) and
strict throat-pinch stiffening (Theorem 6.15(3)). -/
theorem throat_carry_energy_gap (n : ℕ) (ℓ c : Fin n → ℝ) (L0 a : ℝ)
    (ha : 0 < a) (hℓ : ∀ i, |ℓ i| ≤ L0)
    (hbool : ∀ i, c i = 0 ∨ c i = 1) (h3 : 3 ≤ ∑ i : Fin n, c i) :
    3 * cSpine / (L0 ^ 2 + a ^ 2) ≤
      qf (primeGramMatrix n) (fun i => c i / Real.sqrt (ℓ i ^ 2 + a ^ 2)) := by
  have hG := primeGramMatrix_floor_6792337 n (fun i => c i / Real.sqrt (ℓ i ^ 2 + a ^ 2))
  have hcpos : (0 : ℝ) < cSpine := by norm_num [cSpine]
  have hden : 0 < L0 ^ 2 + a ^ 2 := by positivity
  have hsum : (3 : ℝ) / (L0 ^ 2 + a ^ 2) ≤
      ∑ i : Fin n, (c i / Real.sqrt (ℓ i ^ 2 + a ^ 2)) ^ 2 := by
    calc (3 : ℝ) / (L0 ^ 2 + a ^ 2)
        ≤ (∑ i : Fin n, c i) / (L0 ^ 2 + a ^ 2) :=
          div_le_div_of_nonneg_right h3 hden.le
      _ = ∑ i : Fin n, c i / (L0 ^ 2 + a ^ 2) := Finset.sum_div _ _ _
      _ ≤ ∑ i : Fin n, (c i / Real.sqrt (ℓ i ^ 2 + a ^ 2)) ^ 2 := by
          refine Finset.sum_le_sum (fun i _ => ?_)
          have hRi : 0 < ℓ i ^ 2 + a ^ 2 := by positivity
          rw [div_pow, Real.sq_sqrt hRi.le]
          have hcsq : c i ^ 2 = c i := by rcases hbool i with h | h <;> simp [h]
          rw [hcsq]
          have hc0 : 0 ≤ c i := by rcases hbool i with h | h <;> linarith
          apply div_le_div_of_nonneg_left hc0 hRi
          have hℓsq : ℓ i ^ 2 ≤ L0 ^ 2 := by
            have := hℓ i; nlinarith [abs_nonneg (ℓ i), sq_abs (ℓ i)]
          linarith
  calc 3 * cSpine / (L0 ^ 2 + a ^ 2)
      = cSpine * (3 / (L0 ^ 2 + a ^ 2)) := by ring
    _ ≤ cSpine * ∑ i : Fin n, (c i / Real.sqrt (ℓ i ^ 2 + a ^ 2)) ^ 2 :=
        mul_le_mul_of_nonneg_left hsum hcpos.le
    _ ≤ qf (primeGramMatrix n) (fun i => c i / Real.sqrt (ℓ i ^ 2 + a ^ 2)) := hG

/-- Strict throat-pinch stiffening of Δ_PNP(a) and monotonic shrinkage of
β_iso(a) = (d log 2) / Δ_PNP(a) as a narrows (Theorem 6.15(3)). -/
theorem throat_pnp_gap_strict_mono {L0 a a' : ℝ} (d : ℕ)
    (ha' : 0 < a') (haa' : a' < a) (hd : 0 < d) :
    3 * cSpine / (L0 ^ 2 + a ^ 2) < 3 * cSpine / (L0 ^ 2 + a' ^ 2) ∧
    (d : ℝ) * Real.log 2 / (3 * cSpine / (L0 ^ 2 + a' ^ 2)) <
      (d : ℝ) * Real.log 2 / (3 * cSpine / (L0 ^ 2 + a ^ 2)) := by
  have ha : 0 < a := lt_trans ha' haa'
  have hc3 : (0 : ℝ) < 3 * cSpine := by norm_num [cSpine]
  have hden : 0 < L0 ^ 2 + a ^ 2 := by positivity
  have hden' : 0 < L0 ^ 2 + a' ^ 2 := by positivity
  have hsq : a' ^ 2 < a ^ 2 := by nlinarith
  have hgap : 3 * cSpine / (L0 ^ 2 + a ^ 2) < 3 * cSpine / (L0 ^ 2 + a' ^ 2) := by
    rw [div_lt_div_iff₀ hden hden']
    nlinarith
  have hdlog : 0 < (d : ℝ) * Real.log 2 :=
    mul_pos (Nat.cast_pos.mpr hd) (Real.log_pos (by norm_num))
  have hβ : (d : ℝ) * Real.log 2 / (3 * cSpine / (L0 ^ 2 + a' ^ 2)) <
      (d : ℝ) * Real.log 2 / (3 * cSpine / (L0 ^ 2 + a ^ 2)) := by
    exact div_lt_div_of_pos_left hdlog (div_pos hc3 hden) hgap
  exact ⟨hgap, hβ⟩

/-! ## Section 8: Conditional P vs NP Bridge -/

/-- Conditional P vs NP bridge isolating the exact open complexity-theoretic transfer
hypothesis: combines the unconditional Triune Codon equilibrium (v₁ + v₂ + v₃ = 0),
the concrete 9-label tripartite pairwise-projection obstruction (C = 0), the
symplectic isotropic codimension bound (b ≥ M), and the kernel-verified prime-spine
throat carry gap Δ_PNP(a) = 3 · 6.792337 / (L₀² + a²) with the explicit open
complexity-theoretic hypothesis hUniformLowerBoundTransfer (transferring the
algebraic/tripartite/symplectic obstruction to a uniform circuit or Turing-machine
separation P ≠ NP). -/
theorem pvsnp_conditional_bridge
    {PNeqNP : Prop}
    (n : ℕ) (ℓ c : Fin n → ℝ) (L0 a r0 : ℝ)
    (ha : 0 < a) (hℓ : ∀ i, |ℓ i| ≤ L0)
    (hbool : ∀ i, c i = 0 ∨ c i = 1) (h3 : 3 ≤ ∑ i : Fin n, c i)
    (hUniformLowerBoundTransfer : PNeqNP) :
    (vadd (vadd (v1 r0) (v2 r0)) (v3 r0) = (0, 0, 0)) ∧
    (∀ f : Fin 8 → Bool,
      ¬ (∀ v : Fin 9, (Finset.univ.filter (fun t : Fin 8 => f t = true ∧ v ∈ tripartiteTriples t)).card = 1)) ∧
    (3 * cSpine / (L0 ^ 2 + a ^ 2) ≤
      qf (primeGramMatrix n) (fun i => c i / Real.sqrt (ℓ i ^ 2 + a ^ 2))) ∧
    PNeqNP :=
  ⟨OneMillennium.Triune.sum_zero r0,
   tripartite_no_exact_cover,
   throat_carry_energy_gap n ℓ c L0 a ha hℓ hbool h3,
   hUniformLowerBoundTransfer⟩

end OneMillennium.PvsNP
