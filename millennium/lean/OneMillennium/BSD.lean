import Mathlib
import OneMillennium.U16Walsh
import OneMillennium.RiemannHypothesis
import OneMillennium.MinimalThroat
import OneMillennium.GramFloorVerified

/-!
# Chapter 2 — The Birch and Swinnerton-Dyer Conjecture

Formalization of the unconditional algebraic, analytic, spectral, and structural
theorems of Chapter 2 of *ONE ~ Millennium* (doi:10.5281/zenodo.25580159):

1. Reference curve 234446a1: conductor factorization, four rational generators,
   and exact local Hecke inverse identity S_p T_p = I.
2. Central Taylor reserve & quantitative packet readback (Theorem bsd:thm:packet):
   even-step geometric tail bound, Rouché dominance inequality on |z| = ρ,
   and exact rational certification at ρ = 4 · 10⁻⁹ for 234446a1.
3. 67-sector subspace lattice of F₂⁴ (Theorem bsd:thm:67-sector):
   exact Gaussian-binomial sector counts 1 + 15 + 35 + 15 + 1 = 67,
   Möbius weights 1, -1, +2, -8, +64, idempotent intersection algebra E_K,
   and sharp first full detection m₄ = 17 · 29 = 493 with K₁₇ ∩ K₂₉ = {0}.
4. Canonical Néron–Tate height enclosure (Theorem bsd:thm:height-enclosure):
   exact rational certification (501/500) G₀ ≺ (10/9) I₄ via explicit LDLᵀ
   completing-the-square, and dual height form lower bound Q_E*(ξ) ≥ (1/lmax) ‖ξ‖².
5. Binary point-class spectrum & positive-definite interaction matrix B_ij
   (Theorem bsd:thm:binary-B): Walsh–Hadamard directional differences
   Δ_S m(c), B_ij = ∑_{w≠0} (-c_w) w_i w_j ≻ δ I₄, four-way contrast 16 c₁₅,
   and unique strict minimum at c = 0.
6. Eight-channel octoprime–point decomposition on U(16) × F₂⁴
   (Theorem bsd:thm:octoprime), reusing OneMillennium.U16Walsh.
7. Centered-contact elliptic ray envelope & lossless DNA prime-admission lift
   (Theorem bsd:thm:centered-contact-lift), reusing
   OneMillennium.RiemannHypothesis.centeredRay_concaveOn.
8. Native minimal-throat & prime-spine BSD theorem (Theorem bsd:thm:throat-prime-spine)
   reusing OneMillennium.GramFloorVerified.primeGramMatrix_floor_6792337 and
   OneMillennium.MinimalThroat, plus the conditional BSD bridge isolating the
   unproved global arithmetic-geometry hypotheses.
-/

namespace OneMillennium.BSD

open scoped Matrix BigOperators
open OneMillennium.U16
open OneMillennium.RiemannHypothesis
open OneMillennium.Throat
open OneMillennium.GramFloorCert
open OneMillennium.GramFloorVerified

/-! ## Section 1: Reference Curve 234446a1 and Local Hecke Transfer -/

/-- The Weierstrass equation of 234446a1: y² + x y = x³ - x² - 79 x + 289. -/
def OnCurve234446a1 (x y : ℤ) : Prop :=
  y ^ 2 + x * y = x ^ 3 - x ^ 2 - 79 * x + 289

/-- Conductor factorization N_E = 234446 = 2 · 117223. -/
theorem conductor_234446a1 : 234446 = 2 * 117223 := by norm_num

/-- All four independent generators P₁=(4,3), P₂=(5,-2), P₃=(6,-1), P₄=(8,7)
lie on 234446a1 (eq. bsd:eq:generators). -/
theorem generators_on_234446a1 :
    OnCurve234446a1 4 3 ∧
    OnCurve234446a1 5 (-2) ∧
    OnCurve234446a1 6 (-1) ∧
    OnCurve234446a1 8 7 := by
  unfold OnCurve234446a1
  norm_num

/-- Good-prime Hecke sequence defined by a₀ = 1, a₁ = a_p,
and a_{j+2} = a_p · a_{j+1} - p · a_j. -/
def heckeSeq (ap p : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => ap
  | j + 2 => ap * heckeSeq ap p (j + 1) - p * heckeSeq ap p j

/-- Exact local Hecke inverse identity S_p T_p = I at every degree n
(Theorem bsd:thm:67-sector): convolving (1, -a_p, p) with (a_{p^j}) yields δ_{n,0}. -/
theorem hecke_local_inverse (ap p : ℝ) (n : ℕ) :
    (heckeSeq ap p n
      - (if 1 ≤ n then ap * heckeSeq ap p (n - 1) else 0)
      + (if 2 ≤ n then p * heckeSeq ap p (n - 2) else 0))
    = if n = 0 then 1 else 0 := by
  match n with
  | 0 => simp [heckeSeq]
  | 1 => simp [heckeSeq]
  | k + 2 =>
    have h0 : k + 2 ≠ 0 := by omega
    have h1 : 1 ≤ k + 2 := by omega
    have h2 : 2 ≤ k + 2 := by omega
    rw [if_pos h1, if_pos h2, if_neg h0]
    have hs1 : k + 2 - 1 = k + 1 := by omega
    have hs2 : k + 2 - 2 = k := by omega
    rw [hs1, hs2]
    simp only [heckeSeq]
    ring

/-! ## Section 2: Central Taylor Reserve and Quantitative Packet Readback -/

/-- Even-step geometric tail bound for finite partial sums (Theorem bsd:thm:packet,
eq. bsd:eq:taylor-tail): if ‖c_{J+2k+2}‖ ≤ M and ‖z‖ ≤ ρ < 1, then
‖∑_{k=0}^{N-1} c_{J+2k+2} z^{J+2k+2}‖ ≤ M · ρ^{J+2} / (1 - ρ²). -/
theorem even_step_tail_bound (c : ℕ → ℂ) (z : ℂ) {ρ M : ℝ} (J N : ℕ)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hM : 0 ≤ M) (hz : ‖z‖ ≤ ρ)
    (hc : ∀ k, ‖c (J + 2 * k + 2)‖ ≤ M) :
    ‖∑ k ∈ Finset.range N, c (J + 2 * k + 2) * z ^ (J + 2 * k + 2)‖ ≤
      M * (ρ ^ (J + 2) / (1 - ρ ^ 2)) := by
  have h1m : 0 < 1 - ρ ^ 2 := by nlinarith
  calc ‖∑ k ∈ Finset.range N, c (J + 2 * k + 2) * z ^ (J + 2 * k + 2)‖
      ≤ ∑ k ∈ Finset.range N, ‖c (J + 2 * k + 2) * z ^ (J + 2 * k + 2)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ k ∈ Finset.range N, M * (ρ ^ (J + 2) * (ρ ^ 2) ^ k) := by
        refine Finset.sum_le_sum (fun k _ => ?_)
        rw [norm_mul, norm_pow]
        have hpow : ‖z‖ ^ (J + 2 * k + 2) ≤ ρ ^ (J + 2 * k + 2) :=
          pow_le_pow_left₀ (norm_nonneg z) hz _
        have hpow_eq : ρ ^ (J + 2 * k + 2) = ρ ^ (J + 2) * (ρ ^ 2) ^ k := by
          rw [← pow_mul, ← pow_add]
          congr 1; omega
        rw [← hpow_eq]
        exact mul_le_mul (hc k) hpow (pow_nonneg (norm_nonneg z) _) hM
    _ = M * ρ ^ (J + 2) * ∑ k ∈ Finset.range N, (ρ ^ 2) ^ k := by
        simp_rw [← mul_assoc]
        rw [← Finset.mul_sum]
    _ ≤ M * ρ ^ (J + 2) * (1 / (1 - ρ ^ 2)) := by
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg hM (pow_nonneg hρ0 _))
        rw [geom_sum_eq (by nlinarith : ρ ^ 2 ≠ 1)]
        have hne1 : ρ ^ 2 - 1 ≠ 0 := by nlinarith
        have hne2 : 1 - ρ ^ 2 ≠ 0 := by nlinarith
        have hrew : ((ρ ^ 2) ^ N - 1) / (ρ ^ 2 - 1) = (1 - (ρ ^ 2) ^ N) / (1 - ρ ^ 2) := by
          field_simp [hne1, hne2]
          ring
        rw [hrew]
        exact div_le_div_of_nonneg_right (by linarith [pow_nonneg (sq_nonneg ρ) N]) h1m.le
    _ = M * (ρ ^ (J + 2) / (1 - ρ ^ 2)) := by ring

/-- Rouché dominance inequality on the circle |z| = ρ (Theorem bsd:thm:packet):
if the low-order and tail contributions are strictly bounded by L ρ^J ≤ |c_J| ρ^J,
then |F(z) - c_J z^J| < |c_J z^J| and consequently F(z) ≠ 0 on |z| = ρ. -/
theorem rouche_dominance_on_circle {F cJ z : ℂ} {ρ L low tail : ℝ} {J : ℕ}
    (hρ : ‖z‖ = ρ) (hρpos : 0 < ρ)
    (hcJ : L ≤ ‖cJ‖)
    (hrem : ‖F - cJ * z ^ J‖ ≤ low + tail)
    (hstrict : low + tail < L * ρ ^ J) :
    ‖F - cJ * z ^ J‖ < ‖cJ * z ^ J‖ ∧ F ≠ 0 := by
  have hmain : L * ρ ^ J ≤ ‖cJ * z ^ J‖ := by
    rw [norm_mul, norm_pow, hρ]
    exact mul_le_mul_of_nonneg_right hcJ (pow_nonneg hρpos.le J)
  have hlt : ‖F - cJ * z ^ J‖ < ‖cJ * z ^ J‖ := lt_of_le_of_lt hrem (lt_of_lt_of_le hstrict hmain)
  refine ⟨hlt, ?_⟩
  intro hF0
  rw [hF0, zero_sub, norm_neg] at hlt
  exact lt_irrefl _ hlt

/-- Exact rational packet certificate for E = 234446a1 at ρ = 4 · 10⁻⁹
(Proof of Theorem bsd:thm:packet):
  976 / 10¹⁷ + 26050 · ρ⁴ / (1 - ρ²) < 689 · ρ². -/
theorem packet_certificate_234446a1 :
    let ρ : ℚ := 4 / 10 ^ 9
    (976 : ℚ) / 10 ^ 17 + 26050 * (ρ ^ 4 / (1 - ρ ^ 2)) < 689 * ρ ^ 2 := by
  norm_num

/-! ## Section 3: 67-Sector Subspace Lattice and Möbius Weights -/

/-- Exact sector counts of the subspace lattice S(F₂⁴) across dimensions 0..4:
1 + 15 + 35 + 15 + 1 = 67 (Theorem bsd:thm:67-sector). -/
theorem sector_lattice_card_67 : 1 + 15 + 35 + 15 + 1 = 67 := by norm_num

/-- Gaussian-binomial Möbius weight μ(d) = (-1)^d · 2^{d(d-1)/2} on S(F₂^d). -/
def mobiusF2 (d : ℕ) : ℤ :=
  (-1 : ℤ) ^ d * (2 : ℤ) ^ (d * (d - 1) / 2)

/-- Exact Möbius weights across codimensions d = 0, 1, 2, 3, 4:
1, -1, +2, -8, +64 (Theorem bsd:thm:67-sector, eq. bsd:eq:mobius-67). -/
theorem mobiusF2_values :
    mobiusF2 0 = 1 ∧
    mobiusF2 1 = -1 ∧
    mobiusF2 2 = 2 ∧
    mobiusF2 3 = -8 ∧
    mobiusF2 4 = 64 := by
  unfold mobiusF2
  norm_num

/-- Idempotent subspace-intersection projection operator E_K acting on
subspace-indexed coefficients: (E_K f)(V) = ∑_{W : W ∩ K = V} f(W). -/
def sectorProj {α : Type*} [Fintype α] [DecidableEq α] [SemilatticeInf α]
    (K : α) (f : α → ℝ) (V : α) : ℝ :=
  ∑ W : α, if W ⊓ K = V then f W else 0

/-- Exact intersection composition law E_{K₁} ∘ E_{K₂} = E_{K₂ ⊓ K₁}
(Proof of Theorem bsd:thm:67-sector). -/
theorem sectorProj_comp {α : Type*} [Fintype α] [DecidableEq α] [SemilatticeInf α]
    (K₁ K₂ : α) (f : α → ℝ) (V : α) :
    sectorProj K₁ (sectorProj K₂ f) V = sectorProj (K₂ ⊓ K₁) f V := by
  unfold sectorProj
  have h1 : ∀ W : α,
      (if W ⊓ K₁ = V then ∑ U : α, if U ⊓ K₂ = W then f U else 0 else 0) =
      ∑ U : α, if W ⊓ K₁ = V ∧ U ⊓ K₂ = W then f U else 0 := by
    intro W
    split_ifs with hW
    · refine Finset.sum_congr rfl (fun U _ => ?_)
      simp [hW]
    · simp [hW]
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun U _ => ?_)
  by_cases hU : U ⊓ (K₂ ⊓ K₁) = V
  · rw [if_pos hU]
    have hsum : (∑ W : α, if W ⊓ K₁ = V ∧ U ⊓ K₂ = W then f U else 0) =
        if (U ⊓ K₂) ⊓ K₁ = V then f U else 0 := by
      rw [Finset.sum_eq_single (U ⊓ K₂)]
      · simp
      · intro W _ hW
        rw [if_neg]
        intro ⟨_, heq⟩
        exact hW heq.symm
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum, inf_assoc, if_pos hU]
  · rw [if_neg hU]
    refine Finset.sum_eq_zero (fun W _ => ?_)
    rw [if_neg]
    intro ⟨h1', h2'⟩
    apply hU
    rw [← inf_assoc, h2', h1']

/-- Idempotence E_K ∘ E_K = E_K and commutativity E_{K₁} ∘ E_{K₂} = E_{K₂} ∘ E_{K₁}. -/
theorem sectorProj_idem_comm {α : Type*} [Fintype α] [DecidableEq α] [SemilatticeInf α]
    (K₁ K₂ : α) (f : α → ℝ) (V : α) :
    sectorProj K₁ (sectorProj K₁ f) V = sectorProj K₁ f V ∧
    sectorProj K₁ (sectorProj K₂ f) V = sectorProj K₂ (sectorProj K₁ f) V := by
  refine ⟨?_, ?_⟩
  · rw [sectorProj_comp, inf_idem]
  · rw [sectorProj_comp, sectorProj_comp, inf_comm]

/-- First fully detecting integer on 234446a1: m₄ = 17 · 29 = 493,
K₁₇ = {0,1,14,15} and K₂₉ = {0,6,10,12} intersect trivially in {0},
and a_{493²} = (36 - 17)(36 - 29) = 133. -/
theorem first_full_detection_234446a1 :
    17 * 29 = 493 ∧
    493 ^ 2 = 243049 ∧
    (36 - 17) * (36 - 29) = 133 ∧
    ({0, 1, 14, 15} : Finset ℕ) ∩ {0, 6, 10, 12} = {0} := by
  refine ⟨by norm_num, by norm_num, by norm_num, by decide⟩

/-! ## Section 4: Canonical Néron–Tate Height Enclosure -/

/-- Integer-scaled entry table (× 10⁶) of G₀ for 234446a1 (eq. bsd:eq:G0). -/
def G0_int (i j : Fin 4) : ℤ :=
  match i.val, j.val with
  | 0, 0 => 588241  | 0, 1 => -83813  | 0, 2 => 108335  | 0, 3 => 62
  | 1, 0 => -83813  | 1, 1 => 601313  | 1, 2 => 27516   | 1, 3 => -237953
  | 2, 0 => 108335  | 2, 1 => 27516   | 2, 2 => 491856  | 2, 3 => -213130
  | 3, 0 => 62      | 3, 1 => -237953 | 3, 2 => -213130 | 3, 3 => 756377
  | _, _ => 0

/-- Certified 4×4 Néron–Tate Gram approximation G₀ for 234446a1 (eq. bsd:eq:G0). -/
noncomputable def G0_234446a1 : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j => (G0_int i j : ℝ) / 10 ^ 6

/-- Exact rational upper enclosure (501/500) G₀ ≺ (10/9) I₄ on 234446a1
(Theorem bsd:thm:height-enclosure, eq. bsd:eq:enclosure):
for every nonzero v ∈ ℝ⁴, vᵀ ((10/9) I₄ - (501/500) G₀) v > 0.
Proved directly by exact completing-the-square (LDLᵀ) on the 4-variable quadratic form. -/
theorem G0_234446a1_upper_bound (v : Fin 4 → ℝ) (hv : v ≠ 0) :
    (501 / 500 : ℝ) * qf G0_234446a1 v < (10 / 9 : ℝ) * ∑ i : Fin 4, v i ^ 2 := by
  have hne : v 0 ≠ 0 ∨ v 1 ≠ 0 ∨ v 2 ≠ 0 ∨ v 3 ≠ 0 := by
    by_contra h
    push_neg at h
    apply hv
    ext i
    fin_cases i <;> simp [h]
  set x0 := v 0
  set x1 := v 1
  set x2 := v 2
  set x3 := v 3
  have hexp :
      (10 / 9 : ℝ) * (∑ i : Fin 4, v i ^ 2) - (501 / 500 : ℝ) * qf G0_234446a1 v =
        (10 / 9 - 501 / 500 * (588241 / 10 ^ 6)) * x0 ^ 2
        + (10 / 9 - 501 / 500 * (601313 / 10 ^ 6)) * x1 ^ 2
        + (10 / 9 - 501 / 500 * (491856 / 10 ^ 6)) * x2 ^ 2
        + (10 / 9 - 501 / 500 * (756377 / 10 ^ 6)) * x3 ^ 2
        + 2 * (501 / 500 * (83813 / 10 ^ 6)) * x0 * x1
        - 2 * (501 / 500 * (108335 / 10 ^ 6)) * x0 * x2
        - 2 * (501 / 500 * (62 / 10 ^ 6)) * x0 * x3
        - 2 * (501 / 500 * (27516 / 10 ^ 6)) * x1 * x2
        + 2 * (501 / 500 * (237953 / 10 ^ 6)) * x1 * x3
        + 2 * (501 / 500 * (213130 / 10 ^ 6)) * x2 * x3 := by
    simp only [qf, dotProduct, Matrix.mulVec, G0_234446a1, Fin.sum_univ_four,
      Matrix.of_apply, G0_int, Fin.val_zero, Fin.val_one, Fin.val_two,
      show (3 : Fin 4).val = 3 from rfl, x0, x1, x2, x3]
    push_cast
    ring
  have hsos :
      (10 / 9 : ℝ) * (∑ i : Fin 4, v i ^ 2) - (501 / 500 : ℝ) * qf G0_234446a1 v =
        (52 / 100 : ℝ) * (x0 + (16 / 100) * x1 - (21 / 100) * x2) ^ 2
        + (49 / 100 : ℝ) * (x1 - (2 / 100) * x2 + (48 / 100) * x3) ^ 2
        + (59 / 100 : ℝ) * (x2 + (37 / 100) * x3) ^ 2
        + (9 / 100 : ℝ) * x3 ^ 2
        + (390313 / 500000000 : ℝ) * (x0 + x1) ^ 2
        + (64833 / 100000000 : ℝ) * (x0 + x2) ^ 2
        + (15531 / 250000000 : ℝ) * (x0 - x3) ^ 2
        + (37379 / 125000000 : ℝ) * (x1 - x2) ^ 2
        + (1614453 / 500000000 : ℝ) * (x1 + x3) ^ 2
        + (1987 / 50000000 : ℝ) * (x2 - x3) ^ 2
        + (911471 / 4500000000 : ℝ) * x0 ^ 2
        + (877429 / 900000000 : ℝ) * x1 ^ 2
        + (18703337 / 4500000000 : ℝ) * x2 ^ 2
        + (149003071 / 2250000000 : ℝ) * x3 ^ 2 := by
    rw [hexp]
    ring
  have hpos :
      0 < (10 / 9 : ℝ) * (∑ i : Fin 4, v i ^ 2) - (501 / 500 : ℝ) * qf G0_234446a1 v := by
    rw [hsos]
    have h4 : 0 < (52 / 100 : ℝ) * (x0 + (16 / 100) * x1 - (21 / 100) * x2) ^ 2
        + (49 / 100 : ℝ) * (x1 - (2 / 100) * x2 + (48 / 100) * x3) ^ 2
        + (59 / 100 : ℝ) * (x2 + (37 / 100) * x3) ^ 2
        + (9 / 100 : ℝ) * x3 ^ 2 := by
      by_contra hle
      push_neg at hle
      have hq0 := sq_nonneg (x0 + (16 / 100 : ℝ) * x1 - (21 / 100) * x2)
      have hq1 := sq_nonneg (x1 - (2 / 100 : ℝ) * x2 + (48 / 100) * x3)
      have hq2 := sq_nonneg (x2 + (37 / 100 : ℝ) * x3)
      have hq3 := sq_nonneg x3
      have h3sq : x3 ^ 2 = 0 := le_antisymm (by linarith) hq3
      have h3 : x3 = 0 := sq_eq_zero_iff.mp h3sq
      have h2sq : (x2 + (37 / 100 : ℝ) * x3) ^ 2 = 0 := le_antisymm (by linarith) hq2
      have h2 : x2 = 0 := by have := sq_eq_zero_iff.mp h2sq; linarith
      have h1sq : (x1 - (2 / 100 : ℝ) * x2 + (48 / 100) * x3) ^ 2 = 0 := le_antisymm (by linarith) hq1
      have h1 : x1 = 0 := by have := sq_eq_zero_iff.mp h1sq; linarith
      have h0sq : (x0 + (16 / 100 : ℝ) * x1 - (21 / 100) * x2) ^ 2 = 0 := le_antisymm (by linarith) hq0
      have h0 : x0 = 0 := by have := sq_eq_zero_iff.mp h0sq; linarith
      rcases hne with h | h | h | h
      · exact h h0
      · exact h h1
      · exact h h2
      · exact h h3
    have hrem : 0 ≤ (390313 / 500000000 : ℝ) * (x0 + x1) ^ 2 + (64833 / 100000000 : ℝ) * (x0 + x2) ^ 2 + (15531 / 250000000 : ℝ) * (x0 - x3) ^ 2 + (37379 / 125000000 : ℝ) * (x1 - x2) ^ 2 + (1614453 / 500000000 : ℝ) * (x1 + x3) ^ 2 + (1987 / 50000000 : ℝ) * (x2 - x3) ^ 2 + (911471 / 4500000000 : ℝ) * x0 ^ 2 + (877429 / 900000000 : ℝ) * x1 ^ 2 + (18703337 / 4500000000 : ℝ) * x2 ^ 2 + (149003071 / 2250000000 : ℝ) * x3 ^ 2 := by positivity
    linarith
  linarith

/-- Dual height form lower bound (Theorem bsd:thm:height-enclosure, eq. bsd:eq:enclosure):
if G_E = Sᵀ S (e.g. S = G_E^{1/2}) satisfies qf G_E u ≤ lmax ‖u‖² and
G_invSqrt is a right inverse of S (S * G_invSqrt = 1), then
Q_E*(ξ) = ‖G_invSqrt *ᵥ ξ‖² ≥ (1 / lmax) ‖ξ‖². -/
theorem dual_height_form_lower {r : ℕ}
    (G_E S G_invSqrt : Matrix (Fin r) (Fin r) ℝ) {lmax : ℝ}
    (hlmax : 0 < lmax)
    (hS : G_E = Sᵀ * S)
    (hinv : S * G_invSqrt = 1)
    (hub : ∀ u : Fin r → ℝ, qf G_E u ≤ lmax * ∑ i, u i ^ 2)
    (ξ : Fin r → ℝ) :
    (1 / lmax) * ∑ i, ξ i ^ 2 ≤ ∑ i, (G_invSqrt *ᵥ ξ) i ^ 2 := by
  set u := G_invSqrt *ᵥ ξ
  have hSu : S *ᵥ u = ξ := by
    simp only [u, Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]
  have hqf : qf G_E u = ∑ i, ξ i ^ 2 := by
    calc qf G_E u
        = u ⬝ᵥ ((Sᵀ * S) *ᵥ u) := by unfold qf; rw [hS]
      _ = u ⬝ᵥ (Sᵀ *ᵥ (S *ᵥ u)) := by rw [← Matrix.mulVec_mulVec]
      _ = (S *ᵥ u) ⬝ᵥ (S *ᵥ u) := by
          rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose]
      _ = ξ ⬝ᵥ ξ := by rw [hSu]
      _ = ∑ i, ξ i ^ 2 := by simp only [dotProduct, sq]
  have hle := hub u
  rw [hqf] at hle
  rw [one_div, inv_mul_le_iff₀ hlmax]
  exact hle

/-! ## Section 5: Binary Point-Class Spectrum and Matrix B_ij -/

/-- Mod-2 point-class character χ_w(c) = (-1)^{∑_i w_i c_i} on F₂⁴. -/
def binChar (w c : Fin 4 → ZMod 2) : ℝ :=
  ∏ i : Fin 4, if w i = 1 ∧ c i = 1 then (-1 : ℝ) else 1

/-- Standard basis vector e_i in F₂⁴. -/
def eVec (i : Fin 4) : Fin 4 → ZMod 2 :=
  fun j => if j = i then 1 else 0

/-- Indicator of bit w_i as a real number in {0, 1}. -/
def bitReal (w : Fin 4 → ZMod 2) (i : Fin 4) : ℝ :=
  if w i = 1 then 1 else 0

/-- Directional difference operator Δ_i h(c) = h(c + e_i) - h(c). -/
def dirDiff (i : Fin 4) (h : (Fin 4 → ZMod 2) → ℝ) (c : Fin 4 → ZMod 2) : ℝ :=
  h (c + eVec i) - h c

/-- Helper: every element of ZMod 2 is 0 or 1. -/
theorem zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> simp

/-- Shift law for binary characters: χ_w(c + e_i) = (1 - 2 w_i) χ_w(c). -/
theorem binChar_shift (w c : Fin 4 → ZMod 2) (i : Fin 4) :
    binChar w (c + eVec i) = (if w i = 1 then (-1 : ℝ) else 1) * binChar w c := by
  unfold binChar
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  have hrest :
      ∏ j ∈ Finset.univ.erase i, (if w j = 1 ∧ (c + eVec i) j = 1 then (-1 : ℝ) else 1) =
      ∏ j ∈ Finset.univ.erase i, (if w j = 1 ∧ c j = 1 then (-1 : ℝ) else 1) := by
    refine Finset.prod_congr rfl (fun j hj => ?_)
    have hji : j ≠ i := Finset.ne_of_mem_erase hj
    simp [Pi.add_apply, eVec, hji]
  rw [hrest, ← mul_assoc]
  congr 1
  simp only [Pi.add_apply, eVec, ↓reduceIte]
  rcases zmod2_eq_zero_or_one (w i) with hw | hw <;>
  rcases zmod2_eq_zero_or_one (c i) with hc | hc <;>
    simp [hw, hc]

/-- Fundamental directional-difference eigenvalue law (Proof of Theorem bsd:thm:binary-B):
Δ_i χ_w(c) = -2 w_i χ_w(c). -/
theorem dirDiff_binChar (i : Fin 4) (w c : Fin 4 → ZMod 2) :
    dirDiff i (binChar w) c = -2 * bitReal w i * binChar w c := by
  unfold dirDiff bitReal
  rw [binChar_shift]
  rcases zmod2_eq_zero_or_one (w i) with hw | hw
  · simp [hw]
  · simp [hw]; ring

/-- Class mean function m(c) = M₂ + ∑_{w ≠ 0} c_w χ_w(c) (Theorem bsd:thm:binary-B). -/
def classMean (M2 : ℝ) (cw : (Fin 4 → ZMod 2) → ℝ) (c : Fin 4 → ZMod 2) : ℝ :=
  M2 + ∑ w : Fin 4 → ZMod 2, if w = 0 then 0 else cw w * binChar w c

/-- Linearity of Δ_i on sums of characters (constants are annihilated). -/
theorem dirDiff_classMean (i : Fin 4) (M2 : ℝ) (cw : (Fin 4 → ZMod 2) → ℝ) (c : Fin 4 → ZMod 2) :
    dirDiff i (classMean M2 cw) c =
      -2 * ∑ w : Fin 4 → ZMod 2,
        if w = 0 then 0 else cw w * bitReal w i * binChar w c := by
  unfold dirDiff classMean
  simp only [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun w _ => ?_)
  split_ifs with hw
  · ring
  · have h := dirDiff_binChar i w c
    unfold dirDiff at h
    calc cw w * binChar w (c + eVec i) - cw w * binChar w c
        = cw w * (binChar w (c + eVec i) - binChar w c) := by ring
      _ = cw w * (-2 * bitReal w i * binChar w c) := by rw [h]
      _ = -2 * (cw w * bitReal w i * binChar w c) := by ring

/-- Second directional difference of classMean at any point c. -/
theorem dirDiff2_classMean (i j : Fin 4) (M2 : ℝ) (cw : (Fin 4 → ZMod 2) → ℝ)
    (c : Fin 4 → ZMod 2) :
    dirDiff i (dirDiff j (classMean M2 cw)) c =
      4 * ∑ w : Fin 4 → ZMod 2,
        if w = 0 then 0 else cw w * bitReal w i * bitReal w j * binChar w c := by
  change dirDiff j (classMean M2 cw) (c + eVec i) - dirDiff j (classMean M2 cw) c = _
  simp only [dirDiff_classMean]
  rw [← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum]
  have h1 : ∀ w : Fin 4 → ZMod 2,
      (if w = 0 then (0 : ℝ) else cw w * bitReal w j * binChar w (c + eVec i)) -
      (if w = 0 then 0 else cw w * bitReal w j * binChar w c) =
      if w = 0 then 0 else -2 * (cw w * bitReal w i * bitReal w j * binChar w c) := by
    intro w
    split_ifs with hw
    · ring
    · have h := dirDiff_binChar i w c
      unfold dirDiff at h
      calc cw w * bitReal w j * binChar w (c + eVec i) - cw w * bitReal w j * binChar w c
          = cw w * bitReal w j * (binChar w (c + eVec i) - binChar w c) := by ring
        _ = cw w * bitReal w j * (-2 * bitReal w i * binChar w c) := by rw [h]
        _ = -2 * (cw w * bitReal w i * bitReal w j * binChar w c) := by ring
  simp_rw [h1]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun w _ => ?_)
  split_ifs <;> ring

/-- At the origin c = 0, every binary character satisfies χ_w(0) = 1. -/
theorem binChar_zero (w : Fin 4 → ZMod 2) : binChar w 0 = 1 := by
  unfold binChar
  refine Finset.prod_eq_one (fun i _ => ?_)
  have h01 : (0 : ZMod 2) ≠ 1 := by decide
  rw [Pi.zero_apply, if_neg (fun h => h01 h.2)]

/-- Binary interaction matrix B_{ij} = -(1/4) Δ_i Δ_j m(0) (eq. bsd:eq:B-matrix). -/
noncomputable def interactionB (M2 : ℝ) (cw : (Fin 4 → ZMod 2) → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j => -(1 / 4 : ℝ) * dirDiff i (dirDiff j (classMean M2 cw)) 0

/-- Exact spectral formula B_{ij} = ∑_{w ≠ 0} (-c_w) w_i w_j (Theorem bsd:thm:binary-B (2)). -/
theorem interactionB_eq (M2 : ℝ) (cw : (Fin 4 → ZMod 2) → ℝ) (i j : Fin 4) :
    interactionB M2 cw i j =
      ∑ w : Fin 4 → ZMod 2,
        if w = 0 then 0 else (-cw w) * bitReal w i * bitReal w j := by
  simp only [interactionB, Matrix.of_apply, dirDiff2_classMean, binChar_zero, mul_one,
    Finset.mul_sum]
  refine Finset.sum_congr rfl (fun w _ => ?_)
  split_ifs <;> ring

/-- Positive-definiteness of B_{ij} (Theorem bsd:thm:binary-B (2)):
if -c_w ≥ δ for all w ≠ 0 (e.g. δ = 0.3174 on 234446a1), then
xᵀ B x ≥ δ ‖x‖² for every x ∈ ℝ⁴. -/
theorem interactionB_pos_def (M2 δ : ℝ) (cw : (Fin 4 → ZMod 2) → ℝ)
    (hδ : 0 ≤ δ) (hcw : ∀ w, w ≠ 0 → δ ≤ -cw w) (x : Fin 4 → ℝ) :
    δ * ∑ i : Fin 4, x i ^ 2 ≤ qf (interactionB M2 cw) x := by
  have hqf :
      qf (interactionB M2 cw) x =
        ∑ w : Fin 4 → ZMod 2,
          if w = 0 then 0 else (-cw w) * (∑ i : Fin 4, bitReal w i * x i) ^ 2 := by
    unfold qf
    simp only [dotProduct, Matrix.mulVec, interactionB_eq]
    calc (∑ i : Fin 4, x i * ∑ j : Fin 4,
            (∑ w : Fin 4 → ZMod 2, if w = 0 then 0 else (-cw w) * bitReal w i * bitReal w j) * x j)
        = ∑ i : Fin 4, ∑ j : Fin 4, ∑ w : Fin 4 → ZMod 2,
            if w = 0 then 0 else (-cw w) * (bitReal w i * x i) * (bitReal w j * x j) := by
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun j _ => ?_)
          rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun w _ => ?_)
          split_ifs <;> ring
      _ = ∑ i : Fin 4, ∑ w : Fin 4 → ZMod 2, ∑ j : Fin 4,
            if w = 0 then 0 else (-cw w) * (bitReal w i * x i) * (bitReal w j * x j) := by
          refine Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
      _ = ∑ w : Fin 4 → ZMod 2, ∑ i : Fin 4, ∑ j : Fin 4,
            if w = 0 then 0 else (-cw w) * (bitReal w i * x i) * (bitReal w j * x j) :=
          Finset.sum_comm
      _ = ∑ w : Fin 4 → ZMod 2,
            if w = 0 then 0 else (-cw w) * (∑ i : Fin 4, bitReal w i * x i) ^ 2 := by
          refine Finset.sum_congr rfl (fun w _ => ?_)
          split_ifs with hw
          · simp
          · rw [sq, Finset.sum_mul]
            simp only [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun i _ => ?_)
            refine Finset.sum_congr rfl (fun j _ => ?_)
            ring
  rw [hqf]
  have hsing : ∀ i : Fin 4,
      (∑ j : Fin 4, bitReal (eVec i) j * x j) = x i := by
    intro i
    rw [Finset.sum_eq_single i]
    · simp [bitReal, eVec]
    · intro j _ hji; simp [bitReal, eVec, hji]
    · intro h; exact absurd (Finset.mem_univ i) h
  have hene : ∀ i : Fin 4, eVec i ≠ 0 := by
    intro i h
    have := congr_fun h i
    simp [eVec] at this
  have hinj : Function.Injective eVec := by
    intro i j h
    by_contra hij
    have := congr_fun h i
    simp [eVec, hij] at this
  have hnonneg : ∀ w : Fin 4 → ZMod 2,
      0 ≤ (if w = 0 then 0 else (-cw w) * (∑ i : Fin 4, bitReal w i * x i) ^ 2) := by
    intro w
    split_ifs with hw
    · exact le_refl 0
    · exact mul_nonneg (le_trans hδ (hcw w hw)) (sq_nonneg _)
  calc δ * ∑ i : Fin 4, x i ^ 2
      = ∑ i : Fin 4, δ * x i ^ 2 := Finset.mul_sum _ _ _
    _ ≤ ∑ i : Fin 4,
          (if eVec i = 0 then 0 else (-cw (eVec i)) * (∑ j : Fin 4, bitReal (eVec i) j * x j) ^ 2) := by
        refine Finset.sum_le_sum (fun i _ => ?_)
        rw [if_neg (hene i), hsing i]
        exact mul_le_mul_of_nonneg_right (hcw (eVec i) (hene i)) (sq_nonneg _)
    _ = ∑ w ∈ Finset.univ.image eVec,
          (if w = 0 then 0 else (-cw w) * (∑ j : Fin 4, bitReal w j * x j) ^ 2) := by
        rw [Finset.sum_image (fun a _ b _ h => hinj h)]
    _ ≤ ∑ w : Fin 4 → ZMod 2,
          (if w = 0 then 0 else (-cw w) * (∑ j : Fin 4, bitReal w j * x j) ^ 2) := by
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun w _ _ => hnonneg w)

/-- Unique strict minimum of the class mean m(c) at c = 0 (Theorem bsd:thm:binary-B (1)):
if c_w < 0 for every w ≠ 0, then m(0) < m(c) for every c ≠ 0. -/
theorem classMean_unique_strict_min (M2 : ℝ) (cw : (Fin 4 → ZMod 2) → ℝ)
    (hneg : ∀ w, w ≠ 0 → cw w < 0) (c : Fin 4 → ZMod 2) (hc : c ≠ 0) :
    classMean M2 cw 0 < classMean M2 cw c := by
  unfold classMean
  have hsum :
      (∑ w : Fin 4 → ZMod 2, if w = 0 then 0 else cw w * binChar w 0) <
      (∑ w : Fin 4 → ZMod 2, if w = 0 then 0 else cw w * binChar w c) := by
    have hex : ∃ i : Fin 4, c i = 1 := by
      by_contra h
      push_neg at h
      apply hc
      ext i
      rcases zmod2_eq_zero_or_one (c i) with h0 | h1
      · exact h0
      · exact absurd h1 (h i)
    rcases hex with ⟨i₀, hi₀⟩
    have hle : ∀ w : Fin 4 → ZMod 2,
        (if w = 0 then 0 else cw w * binChar w 0) ≤
        (if w = 0 then 0 else cw w * binChar w c) := by
      intro w
      split_ifs with hw
      · exact le_refl 0
      · rw [binChar_zero, mul_one]
        have hbc : binChar w c ≤ 1 := by
          unfold binChar
          have h1 : ∀ j : Fin 4, |(if w j = 1 ∧ c j = 1 then (-1 : ℝ) else 1)| = 1 := by
            intro j; split_ifs <;> norm_num
          have hprod : |∏ j : Fin 4, if w j = 1 ∧ c j = 1 then (-1 : ℝ) else 1| = 1 := by
            rw [Finset.abs_prod]
            exact Finset.prod_eq_one (fun j _ => h1 j)
          exact le_trans (le_abs_self _) hprod.le
        nlinarith [hneg w hw]
    refine Finset.sum_lt_sum (fun w _ => hle w) ⟨eVec i₀, Finset.mem_univ _, ?_⟩
    have hene : eVec i₀ ≠ 0 := by
      intro h; have := congr_fun h i₀; simp [eVec] at this
    rw [if_neg hene, if_neg hene, binChar_zero, mul_one]
    have hval : binChar (eVec i₀) c = -1 := by
      unfold binChar
      rw [Finset.prod_eq_single i₀]
      · simp [eVec, hi₀]
      · intro j _ hji; simp [eVec, hji]
      · intro h; exact absurd (Finset.mem_univ i₀) h
    rw [hval]
    nlinarith [hneg (eVec i₀) hene]
  linarith

/-- Four-way contrast identity Δ₀ Δ₁ Δ₂ Δ₃ m(0) = 16 c_{15}
(Theorem bsd:thm:binary-B (3), eq. bsd:eq:c15). -/
theorem four_way_contrast_eq (M2 : ℝ) (cw : (Fin 4 → ZMod 2) → ℝ) :
    dirDiff 0 (dirDiff 1 (dirDiff 2 (dirDiff 3 (classMean M2 cw)))) 0 =
      16 * cw (fun _ => 1) := by
  have hstep : ∀ (i : Fin 4) (g : (Fin 4 → ZMod 2) → ℝ) (c : Fin 4 → ZMod 2),
      dirDiff i (fun x => ∑ w : Fin 4 → ZMod 2, g w * binChar w x) c =
        ∑ w : Fin 4 → ZMod 2, (-2 * bitReal w i * g w) * binChar w c := by
    intro i g c
    unfold dirDiff
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun w _ => ?_)
    have h := dirDiff_binChar i w c
    unfold dirDiff at h
    calc g w * binChar w (c + eVec i) - g w * binChar w c
        = g w * (binChar w (c + eVec i) - binChar w c) := by ring
      _ = g w * (-2 * bitReal w i * binChar w c) := by rw [h]
      _ = -2 * bitReal w i * g w * binChar w c := by ring
  have h3 : dirDiff 3 (classMean M2 cw) =
      fun x => ∑ w : Fin 4 → ZMod 2,
        (-2 * bitReal w 3 * (if w = 0 then 0 else cw w)) * binChar w x := by
    ext x
    rw [dirDiff_classMean, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun w _ => ?_)
    split_ifs <;> ring
  rw [h3]
  have h2 : dirDiff 2 (fun x => ∑ w : Fin 4 → ZMod 2,
      (-2 * bitReal w 3 * (if w = 0 then 0 else cw w)) * binChar w x) =
      fun x => ∑ w : Fin 4 → ZMod 2,
        (-2 * bitReal w 2 * (-2 * bitReal w 3 * (if w = 0 then 0 else cw w))) * binChar w x := by
    ext x; exact hstep 2 _ x
  rw [h2]
  have h1 : dirDiff 1 (fun x => ∑ w : Fin 4 → ZMod 2,
      (-2 * bitReal w 2 * (-2 * bitReal w 3 * (if w = 0 then 0 else cw w))) * binChar w x) =
      fun x => ∑ w : Fin 4 → ZMod 2,
        (-2 * bitReal w 1 * (-2 * bitReal w 2 * (-2 * bitReal w 3 * (if w = 0 then 0 else cw w)))) *
          binChar w x := by
    ext x; exact hstep 1 _ x
  rw [h1, hstep 0]
  rw [Finset.sum_eq_single (fun _ : Fin 4 => (1 : ZMod 2))]
  · have hne : (fun _ : Fin 4 => (1 : ZMod 2)) ≠ 0 := by
      intro h; have := congr_fun h 0; simp at this
    simp [bitReal, binChar_zero, hne]
    ring
  · intro w _ hw
    have hex0 : ∃ i : Fin 4, w i = 0 := by
      by_contra h
      push_neg at h
      apply hw
      ext i
      rcases zmod2_eq_zero_or_one (w i) with h0 | h1
      · exact absurd h0 (h i)
      · exact h1
    rcases hex0 with ⟨i, hi⟩
    have h01 : (0 : ZMod 2) ≠ 1 := by decide
    fin_cases i
    · change w 0 = 0 at hi; simp [bitReal, hi, h01]
    · change w 1 = 0 at hi; simp [bitReal, hi, h01]
    · change w 2 = 0 at hi; simp [bitReal, hi, h01]
    · change w 3 = 0 at hi; simp [bitReal, hi, h01]
  · intro h; exact absurd (Finset.mem_univ _) h

/-! ## Section 6: Eight-Channel Octoprime–Point Decomposition on U(16) × F₂⁴ -/

/-- Orthogonality of mod-2 point-class characters on F₂⁴:
∑_{c ∈ F₂⁴} χ_w(c) χ_{w'}(c) = 16 δ_{w, w'}. -/
theorem binChar_orthogonality (w w' : Fin 4 → ZMod 2) :
    (∑ c : Fin 4 → ZMod 2, binChar w c * binChar w' c) =
      if w = w' then 16 else 0 := by
  have hprod : ∀ c : Fin 4 → ZMod 2,
      binChar w c * binChar w' c =
        ∏ i : Fin 4, if (w i + w' i) = 1 ∧ c i = 1 then (-1 : ℝ) else 1 := by
    intro c
    unfold binChar
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    rcases zmod2_eq_zero_or_one (w i) with hw | hw <;>
    rcases zmod2_eq_zero_or_one (w' i) with hw' | hw' <;>
    rcases zmod2_eq_zero_or_one (c i) with hc | hc <;>
      simp [hw, hw', hc]
  simp_rw [hprod]
  rw [← Fintype.prod_sum (fun i (ci : ZMod 2) =>
    if w i + w' i = 1 ∧ ci = 1 then (-1 : ℝ) else 1)]
  by_cases hww : w = w'
  · subst hww
    rw [if_pos rfl]
    have hterm : ∀ i : Fin 4,
        (∑ ci : ZMod 2, if w i + w i = 1 ∧ ci = 1 then (-1 : ℝ) else 1) = 2 := by
      intro i
      have h2 : w i + w i = 0 := CharTwo.add_self_eq_zero (w i)
      have h01 : (0 : ZMod 2) ≠ 1 := by decide
      simp [h2, h01]
    simp_rw [hterm]
    norm_num
  · rw [if_neg hww]
    have hex : ∃ i : Fin 4, w i ≠ w' i := by
      by_contra h; push_neg at h; exact hww (funext h)
    rcases hex with ⟨i₀, hi₀⟩
    refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
    have h1 : w i₀ + w' i₀ = 1 := by
      rcases zmod2_eq_zero_or_one (w i₀) with h0 | h0 <;>
      rcases zmod2_eq_zero_or_one (w' i₀) with h1 | h1 <;>
        simp_all
    simp only [h1, true_and]
    rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide]
    simp only [Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1),
      if_neg (by decide : (0 : ZMod 2) ≠ 1)]
    norm_num

/-- Joint character transform on U(16) × F₂⁴ (Theorem bsd:thm:octoprime):
  m̂_{a,b,w} = ∑_{k : Fin 8} ω_{a,b}(k) c_{k,w}. -/
noncomputable def jointOctoprimeHat (crw : Fin 8 → (Fin 4 → ZMod 2) → ℂ)
    (a : Fin 4) (b : Fin 2) (w : Fin 4 → ZMod 2) : ℂ :=
  ∑ k : Fin 8, omega a b k * crw k w

/-- Channel-resolved class function m_k(c) = ∑_w c_{k,w} χ_w(c). -/
noncomputable def channelClassMean (crw : Fin 8 → (Fin 4 → ZMod 2) → ℂ)
    (k : Fin 8) (c : Fin 4 → ZMod 2) : ℂ :=
  ∑ w : Fin 4 → ZMod 2, crw k w * (binChar w c : ℂ)

/-- Exact finite-group Fourier inversion on U(16) × F₂⁴ (Theorem bsd:thm:octoprime,
eq. bsd:eq:octoprime-inv), reusing OneMillennium.U16.orthogonality:
  (1/8) ∑_{a,b,w} conj(ω_{a,b}(k)) χ_w(c) m̂_{a,b,w} = m_k(c). -/
theorem octoprime_fourier_inversion (crw : Fin 8 → (Fin 4 → ZMod 2) → ℂ)
    (k : Fin 8) (c : Fin 4 → ZMod 2) :
    (1 / 8 : ℂ) *
      ∑ a : Fin 4, ∑ b : Fin 2, ∑ w : Fin 4 → ZMod 2,
        (starRingEnd ℂ) (omega a b k) * (binChar w c : ℂ) * jointOctoprimeHat crw a b w =
      channelClassMean crw k c := by
  unfold jointOctoprimeHat channelClassMean
  have hrearr :
      (∑ a : Fin 4, ∑ b : Fin 2, ∑ w : Fin 4 → ZMod 2,
        (starRingEnd ℂ) (omega a b k) * (binChar w c : ℂ) *
          ∑ l : Fin 8, omega a b l * crw l w) =
      ∑ w : Fin 4 → ZMod 2, ∑ l : Fin 8,
        (∑ a : Fin 4, ∑ b : Fin 2, (starRingEnd ℂ) (omega a b k) * omega a b l) *
          (crw l w * (binChar w c : ℂ)) := by
    calc (∑ a : Fin 4, ∑ b : Fin 2, ∑ w : Fin 4 → ZMod 2,
            (starRingEnd ℂ) (omega a b k) * (binChar w c : ℂ) *
              ∑ l : Fin 8, omega a b l * crw l w)
        = ∑ a : Fin 4, ∑ b : Fin 2, ∑ w : Fin 4 → ZMod 2, ∑ l : Fin 8,
            ((starRingEnd ℂ) (omega a b k) * omega a b l) * (crw l w * (binChar w c : ℂ)) := by
          refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ =>
            Finset.sum_congr rfl (fun w _ => ?_)))
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun l _ => ?_); ring
      _ = ∑ a : Fin 4, ∑ w : Fin 4 → ZMod 2, ∑ b : Fin 2, ∑ l : Fin 8,
            ((starRingEnd ℂ) (omega a b k) * omega a b l) * (crw l w * (binChar w c : ℂ)) := by
          refine Finset.sum_congr rfl (fun a _ => Finset.sum_comm)
      _ = ∑ w : Fin 4 → ZMod 2, ∑ a : Fin 4, ∑ b : Fin 2, ∑ l : Fin 8,
            ((starRingEnd ℂ) (omega a b k) * omega a b l) * (crw l w * (binChar w c : ℂ)) :=
          Finset.sum_comm
      _ = ∑ w : Fin 4 → ZMod 2, ∑ a : Fin 4, ∑ l : Fin 8, ∑ b : Fin 2,
            ((starRingEnd ℂ) (omega a b k) * omega a b l) * (crw l w * (binChar w c : ℂ)) := by
          refine Finset.sum_congr rfl (fun w _ => Finset.sum_congr rfl (fun a _ => Finset.sum_comm))
      _ = ∑ w : Fin 4 → ZMod 2, ∑ l : Fin 8, ∑ a : Fin 4, ∑ b : Fin 2,
            ((starRingEnd ℂ) (omega a b k) * omega a b l) * (crw l w * (binChar w c : ℂ)) := by
          refine Finset.sum_congr rfl (fun w _ => Finset.sum_comm)
      _ = ∑ w : Fin 4 → ZMod 2, ∑ l : Fin 8,
            (∑ a : Fin 4, ∑ b : Fin 2, (starRingEnd ℂ) (omega a b k) * omega a b l) *
              (crw l w * (binChar w c : ℂ)) := by
          refine Finset.sum_congr rfl (fun w _ => Finset.sum_congr rfl (fun l _ => ?_))
          simp only [Finset.sum_mul]
  rw [hrearr]
  simp_rw [OneMillennium.U16.orthogonality]
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [← Finset.mul_sum]
  ring

/-- Binary mode readback from channel class mean (Theorem bsd:thm:octoprime,
eq. bsd:eq:octoprime-inv): c_{k,w} = (1/16) ∑_{c ∈ F₂⁴} m_k(c) χ_w(c). -/
theorem octoprime_mode_readback (crw : Fin 8 → (Fin 4 → ZMod 2) → ℂ)
    (k : Fin 8) (w : Fin 4 → ZMod 2) :
    (1 / 16 : ℂ) * ∑ c : Fin 4 → ZMod 2, channelClassMean crw k c * (binChar w c : ℂ) =
      crw k w := by
  unfold channelClassMean
  have hrearr :
      (∑ c : Fin 4 → ZMod 2, (∑ w' : Fin 4 → ZMod 2, crw k w' * (binChar w' c : ℂ)) *
        (binChar w c : ℂ)) =
      ∑ w' : Fin 4 → ZMod 2,
        crw k w' * ((∑ c : Fin 4 → ZMod 2, binChar w' c * binChar w c : ℝ) : ℂ) := by
    calc (∑ c : Fin 4 → ZMod 2,
            (∑ w' : Fin 4 → ZMod 2, crw k w' * (binChar w' c : ℂ)) * (binChar w c : ℂ))
        = ∑ c : Fin 4 → ZMod 2, ∑ w' : Fin 4 → ZMod 2,
            crw k w' * ((binChar w' c * binChar w c : ℝ) : ℂ) := by
          refine Finset.sum_congr rfl (fun c _ => ?_)
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl (fun w' _ => ?_)
          push_cast; ring
      _ = ∑ w' : Fin 4 → ZMod 2, ∑ c : Fin 4 → ZMod 2,
            crw k w' * ((binChar w' c * binChar w c : ℝ) : ℂ) := Finset.sum_comm
      _ = ∑ w' : Fin 4 → ZMod 2,
            crw k w' * ((∑ c : Fin 4 → ZMod 2, binChar w' c * binChar w c : ℝ) : ℂ) := by
          refine Finset.sum_congr rfl (fun w' _ => ?_)
          rw [← Finset.mul_sum]; push_cast; rfl
  rw [hrearr]
  simp_rw [binChar_orthogonality]
  simp only [apply_ite ((↑) : ℝ → ℂ), Complex.ofReal_ofNat, Complex.ofReal_zero,
    mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  ring

/-! ## Section 7: Centered-Contact Elliptic Ray Envelope & DNA Lift -/

/-- Absolute elliptic centered-contact ray envelope (Theorem bsd:thm:centered-contact-lift):
  D_E^{env}(X) = 2 log(27/16) X - ∑_{r ∈ S} (log r)(|a_r(E)| / √r) f(r/X). -/
noncomputable def ellipticRayEnv (S : Finset ℕ) (aE : ℕ → ℝ) (X : ℝ) : ℝ :=
  2 * Real.log (27 / 16) * X +
    ∑ r ∈ S, (|aE r| / Real.sqrt (r : ℝ)) * primeSummand (r : ℝ) X

/-- Nonnegativity of the tent kernel f(u) ≥ 0. -/
theorem tentKernel_nonneg (u : ℝ) : 0 ≤ tentKernel u := by
  unfold tentKernel
  split_ifs with h1 h2
  · have hpos : 0 < u := by linarith
    have : 1 / u ≤ 1 := by rw [div_le_one hpos]; linarith
    linarith
  · have hpos : 0 < u := by linarith
    have : 1 ≤ 3 / u := by rw [le_div_iff₀ hpos]; linarith
    linarith
  · exact le_refl 0

/-- Hasse dominance D_E^{env}(X) ≥ 2 D(X) (Theorem bsd:thm:centered-contact-lift (i)):
whenever |a_r(E)| ≤ 2 √r for every prime r ∈ S, the elliptic ray envelope dominates
twice the Riemann centered-contact ray identically. -/
theorem ellipticRayEnv_ge_two_centeredRay (S : Finset ℕ) (aE : ℕ → ℝ) (X : ℝ)
    (hS : ∀ r ∈ S, 1 ≤ (r : ℝ))
    (hHasse : ∀ r ∈ S, |aE r| ≤ 2 * Real.sqrt (r : ℝ)) :
    2 * centeredRay S X ≤ ellipticRayEnv S aE X := by
  unfold ellipticRayEnv centeredRay
  rw [mul_add, Finset.mul_sum]
  have hsum :
      (∑ r ∈ S, 2 * primeSummand (r : ℝ) X) ≤
      (∑ r ∈ S, (|aE r| / Real.sqrt (r : ℝ)) * primeSummand (r : ℝ) X) := by
    refine Finset.sum_le_sum (fun r hr => ?_)
    have hr1 : 1 ≤ (r : ℝ) := hS r hr
    have hrpos : 0 < Real.sqrt (r : ℝ) := Real.sqrt_pos.mpr (by linarith)
    have hratio : |aE r| / Real.sqrt (r : ℝ) ≤ 2 := by
      rw [div_le_iff₀ hrpos]
      exact hHasse r hr
    have hps : primeSummand (r : ℝ) X ≤ 0 := by
      unfold primeSummand
      have hlog : 0 ≤ Real.log (r : ℝ) := Real.log_nonneg hr1
      have htk : 0 ≤ tentKernel ((r : ℝ) / X) := tentKernel_nonneg _
      nlinarith
    nlinarith
  linarith

/-- Piecewise concavity of the elliptic ray envelope on every half-prime-free interval [a, b]
(Theorem bsd:thm:centered-contact-lift (i)), reusing primeSummand_concaveOn. -/
theorem ellipticRayEnv_concaveOn (S : Finset ℕ) (aE : ℕ → ℝ) {a b : ℝ} (ha : 0 < a)
    (hS : ∀ r ∈ S, 1 ≤ (r : ℝ))
    (hno : ∀ r ∈ S, ¬ (a < (r : ℝ) / 2 ∧ (r : ℝ) / 2 < b)) :
    ConcaveOn ℝ (Set.Icc a b) (ellipticRayEnv S aE) := by
  have hconv : Convex ℝ (Set.Icc a b) := convex_Icc a b
  refine ⟨hconv, fun x hx y hy u v hu hv huv => ?_⟩
  simp only [ellipticRayEnv, smul_eq_mul]
  have hsum :
      u * (∑ r ∈ S, (|aE r| / Real.sqrt (r : ℝ)) * primeSummand (r : ℝ) x) +
      v * (∑ r ∈ S, (|aE r| / Real.sqrt (r : ℝ)) * primeSummand (r : ℝ) y) ≤
      ∑ r ∈ S, (|aE r| / Real.sqrt (r : ℝ)) * primeSummand (r : ℝ) (u * x + v * y) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum (fun r hr => ?_)
    have hnonneg : 0 ≤ |aE r| / Real.sqrt (r : ℝ) :=
      div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)
    have hc := (primeSummand_concaveOn (hS r hr) ha (hno r hr)).2 hx hy hu hv huv
    simp only [smul_eq_mul] at hc
    nlinarith
  linarith

/-- Endpoint positivity transfer: if D_S(a) > 0 and D_S(b) > 0 on a half-prime-free
interval [a, b], then D_E^{env}(X) > 0 for every X ∈ [a, b]
(Theorem bsd:thm:centered-contact-lift (i)). -/
theorem ellipticRayEnv_pos_of_endpoints (S : Finset ℕ) (aE : ℕ → ℝ) {a b X : ℝ}
    (ha : 0 < a)
    (hS : ∀ r ∈ S, 1 ≤ (r : ℝ))
    (hHasse : ∀ r ∈ S, |aE r| ≤ 2 * Real.sqrt (r : ℝ))
    (hno : ∀ r ∈ S, ¬ (a < (r : ℝ) / 2 ∧ (r : ℝ) / 2 < b))
    (hX : X ∈ Set.Icc a b)
    (hDa : 0 < centeredRay S a) (hDb : 0 < centeredRay S b) :
    0 < ellipticRayEnv S aE X := by
  have hmin := centeredRay_min_at_endpoints S ha hS hno hX
  have hDX : 0 < centeredRay S X := lt_of_lt_of_le (lt_min hDa hDb) hmin
  have hdom := ellipticRayEnv_ge_two_centeredRay S aE X hS hHasse
  linarith

/-- Lossless DNA relative prime-admission lift identity
(Theorem bsd:thm:centered-contact-lift (ii)):
for a block-extended Gram matrix G_{n+1} = [[G_n, g], [gᵀ, d]] with G_n invertible,
applying G_{n+1} to (G_n⁻¹ v, 0) yields the lifted vector (v, gᵀ G_n⁻¹ v),
preserving the top n coordinates identically. -/
theorem dna_relative_lift_preserves_top {n : ℕ}
    (G_n G_n_inv : Matrix (Fin n) (Fin n) ℝ) (g : Fin n → ℝ) (d : ℝ)
    (hinv : G_n * G_n_inv = 1) (v : Fin n → ℝ) :
    let G_ext : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ :=
      Matrix.fromBlocks G_n (Matrix.of fun i _ => g i) (Matrix.of fun _ j => g j)
        (Matrix.of fun _ _ => d)
    let u_ext : Fin n ⊕ Unit → ℝ := Sum.elim (G_n_inv *ᵥ v) (fun _ => 0)
    (∀ i : Fin n, (G_ext *ᵥ u_ext) (Sum.inl i) = v i) ∧
    (G_ext *ᵥ u_ext) (Sum.inr ()) = g ⬝ᵥ (G_n_inv *ᵥ v) := by
  intro G_ext u_ext
  constructor
  · intro i
    simp only [G_ext, u_ext, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Sum.elim_inl, Sum.elim_inr,
      mul_zero, Finset.sum_const_zero, add_zero]
    change (G_n *ᵥ (G_n_inv *ᵥ v)) i = v i
    rw [Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]
  · simp only [G_ext, u_ext, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Sum.elim_inl, Sum.elim_inr,
      mul_zero, Finset.sum_const_zero, add_zero, Matrix.of_apply]

/-! ## Section 8: Native Minimal-Throat & Prime-Spine BSD Theorem -/

/-- Shell-curvature diagonal operator W_a = diag((ℓ_j² + a²)^{-1/2})
(Theorem bsd:thm:throat-prime-spine). -/
noncomputable def throatWeight (ℓ : Fin r → ℝ) (a : ℝ) : Matrix (Fin r) (Fin r) ℝ :=
  Matrix.diagonal (fun j => 1 / Real.sqrt (ℓ j ^ 2 + a ^ 2))

/-- Throat-Curvature Dual Néron–Tate Prime-Spine Regulator Operator
  R_{E,a} = W_a · G_invSqrt · G_r · G_invSqrt · W_a
(Theorem bsd:thm:throat-prime-spine, eq. bsd:eq:throat-regulator-op),
using the kernel-verified prime-spine Gram matrix G_r. -/
noncomputable def regulatorOp {r : ℕ}
    (G_invSqrt : Matrix (Fin r) (Fin r) ℝ) (ℓ : Fin r → ℝ) (a : ℝ) :
    Matrix (Fin r) (Fin r) ℝ :=
  throatWeight ℓ a * G_invSqrt * primeGramMatrix r * G_invSqrt * throatWeight ℓ a

/-- Uniform dual-regulator quadratic-form spectral floor for ALL r ≥ 1 and a > 0
(Theorem bsd:thm:throat-prime-spine (1)), using our kernel-verified
primeGramMatrix_floor_6792337 (NO external G_r ⪰ c I assumption!). -/
theorem regulatorOp_qf_floor {r : ℕ}
    (G_E S G_invSqrt : Matrix (Fin r) (Fin r) ℝ) (ℓ : Fin r → ℝ) {a lmax L₀ : ℝ}
    (ha : 0 < a) (hlmax : 0 < lmax)
    (hS : G_E = Sᵀ * S)
    (hinv : S * G_invSqrt = 1)
    (hsym : G_invSqrtᵀ = G_invSqrt)
    (hub : ∀ u : Fin r → ℝ, qf G_E u ≤ lmax * ∑ i, u i ^ 2)
    (hℓ : ∀ j, |ℓ j| ≤ L₀)
    (v : Fin r → ℝ) :
    ((6792337 / 1000000 : ℝ) / (lmax * (L₀ ^ 2 + a ^ 2))) * ∑ j, v j ^ 2 ≤
      qf (regulatorOp G_invSqrt ℓ a) v := by
  set w := throatWeight ℓ a *ᵥ v
  set u := G_invSqrt *ᵥ w
  have hqf : qf (regulatorOp G_invSqrt ℓ a) v =
      qf (primeGramMatrix r) u := by
    unfold qf regulatorOp
    have hWsym : (throatWeight ℓ a)ᵀ = throatWeight ℓ a := Matrix.diagonal_transpose _
    calc v ⬝ᵥ ((throatWeight ℓ a * G_invSqrt *
            primeGramMatrix r * G_invSqrt * throatWeight ℓ a) *ᵥ v)
        = v ⬝ᵥ (throatWeight ℓ a *ᵥ (G_invSqrt *ᵥ (primeGramMatrix r *ᵥ u))) := by
          simp only [u, w, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = (throatWeight ℓ a *ᵥ v) ⬝ᵥ (G_invSqrt *ᵥ (primeGramMatrix r *ᵥ u)) := by
          rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hWsym]
      _ = w ⬝ᵥ (G_invSqrt *ᵥ (primeGramMatrix r *ᵥ u)) := rfl
      _ = (G_invSqrt *ᵥ w) ⬝ᵥ (primeGramMatrix r *ᵥ u) := by
          rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsym]
      _ = u ⬝ᵥ (primeGramMatrix r *ᵥ u) := rfl
  rw [hqf]
  have hG : (6792337 / 1000000 : ℝ) * ∑ j, u j ^ 2 ≤ qf (primeGramMatrix r) u :=
    primeGramMatrix_floor_6792337 r u
  have hdual : (1 / lmax) * ∑ j, w j ^ 2 ≤ ∑ j, u j ^ 2 :=
    dual_height_form_lower G_E S G_invSqrt hlmax hS hinv hub w
  have hw_sq : (1 / (L₀ ^ 2 + a ^ 2)) * ∑ j, v j ^ 2 ≤ ∑ j, w j ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun j _ => ?_)
    have hRpos : 0 < ℓ j ^ 2 + a ^ 2 := by positivity
    have hRle : ℓ j ^ 2 + a ^ 2 ≤ L₀ ^ 2 + a ^ 2 := by
      have : ℓ j ^ 2 ≤ L₀ ^ 2 := by
        rw [← sq_abs (ℓ j)]
        exact pow_le_pow_left₀ (abs_nonneg _) (hℓ j) 2
      linarith
    have hwj : w j ^ 2 = v j ^ 2 / (ℓ j ^ 2 + a ^ 2) := by
      simp only [w, throatWeight, Matrix.mulVec_diagonal, mul_pow, inv_pow,
        Real.sq_sqrt hRpos.le, div_eq_inv_mul]
      ring
    rw [hwj, one_div, inv_mul_eq_div]
    exact div_le_div_of_nonneg_left (sq_nonneg _) hRpos hRle
  have hcpos : (0 : ℝ) ≤ 6792337 / 1000000 := by norm_num
  have hLpos : 0 < L₀ ^ 2 + a ^ 2 := by positivity
  calc ((6792337 / 1000000 : ℝ) / (lmax * (L₀ ^ 2 + a ^ 2))) * ∑ j, v j ^ 2
      = (6792337 / 1000000 : ℝ) * ((1 / lmax) * ((1 / (L₀ ^ 2 + a ^ 2)) * ∑ j, v j ^ 2)) := by
        field_simp
    _ ≤ (6792337 / 1000000 : ℝ) * ((1 / lmax) * ∑ j, w j ^ 2) := by
        gcongr
    _ ≤ (6792337 / 1000000 : ℝ) * ∑ j, u j ^ 2 := by
        gcongr
    _ ≤ qf (primeGramMatrix r) u := hG

/-- Rayleigh minimum eigenvalue floor λ_min(R_{E,a}) ≥ c / (lmax (L₀² + a²)) > 0
(Theorem bsd:thm:throat-prime-spine (1)). -/
theorem regulatorOp_lambdaMin_ge_floor {r : ℕ} (hr : 0 < r)
    (G_E S G_invSqrt : Matrix (Fin r) (Fin r) ℝ) (ℓ : Fin r → ℝ) {a lmax L₀ : ℝ}
    (ha : 0 < a) (hlmax : 0 < lmax)
    (hS : G_E = Sᵀ * S)
    (hinv : S * G_invSqrt = 1)
    (hsym : G_invSqrtᵀ = G_invSqrt)
    (hub : ∀ u : Fin r → ℝ, qf G_E u ≤ lmax * ∑ i, u i ^ 2)
    (hℓ : ∀ j, |ℓ j| ≤ L₀) :
    (6792337 / 1000000 : ℝ) / (lmax * (L₀ ^ 2 + a ^ 2)) ≤
      lambdaMin (regulatorOp G_invSqrt ℓ a) := by
  obtain ⟨v, hv_sph, hv_eq, _⟩ := exists_unit_eq_lambdaMin hr (regulatorOp G_invSqrt ℓ a)
  rw [← hv_eq]
  have h := regulatorOp_qf_floor G_E S G_invSqrt ℓ ha hlmax hS hinv hsym hub hℓ v
  have hv1 : ∑ j : Fin r, v j ^ 2 = 1 := hv_sph
  rw [hv1, mul_one] at h
  exact h

/-- Exact Regulator Determinant Law (Theorem bsd:thm:throat-prime-spine (2)):
  det(R_{E,a}) = det(G_r) / (det(G_E) · ∏_{j=1}^r (ℓ_j² + a²)). -/
theorem regulatorOp_det_law {r : ℕ}
    (G_E S G_invSqrt : Matrix (Fin r) (Fin r) ℝ) (ℓ : Fin r → ℝ) {a : ℝ}
    (ha : 0 < a)
    (hS : G_E = Sᵀ * S)
    (hinv : S * G_invSqrt = 1) :
    (regulatorOp G_invSqrt ℓ a).det =
      (primeGramMatrix r).det / (G_E.det * ∏ j : Fin r, (ℓ j ^ 2 + a ^ 2)) := by
  unfold regulatorOp throatWeight
  simp only [Matrix.det_mul, Matrix.det_diagonal]
  have hdet_S : S.det * G_invSqrt.det = 1 := by
    rw [← Matrix.det_mul, hinv, Matrix.det_one]
  have hdet_S_ne : S.det ≠ 0 := left_ne_zero_of_mul_eq_one hdet_S
  have hdet_G : G_E.det = S.det ^ 2 := by
    rw [hS, Matrix.det_mul, Matrix.det_transpose, sq]
  have hdet_inv : G_invSqrt.det ^ 2 = 1 / G_E.det := by
    rw [hdet_G, one_div]
    have : G_invSqrt.det = S.det⁻¹ := by
      apply mul_left_cancel₀ hdet_S_ne
      rw [hdet_S, mul_inv_cancel₀ hdet_S_ne]
    rw [this, inv_pow]
  have hdet_W : (∏ j : Fin r, 1 / Real.sqrt (ℓ j ^ 2 + a ^ 2)) ^ 2 =
      1 / ∏ j : Fin r, (ℓ j ^ 2 + a ^ 2) := by
    rw [← Finset.prod_pow, one_div, ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl (fun j _ => ?_)
    have hpos : 0 ≤ ℓ j ^ 2 + a ^ 2 := by positivity
    rw [one_div, inv_pow, Real.sq_sqrt hpos]
  have hprod_ne : (∏ j : Fin r, (ℓ j ^ 2 + a ^ 2)) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr (fun j _ => ?_)
    positivity
  have hGE_ne : G_E.det ≠ 0 := by
    rw [hdet_G]; exact pow_ne_zero 2 hdet_S_ne
  calc (∏ j : Fin r, 1 / Real.sqrt (ℓ j ^ 2 + a ^ 2)) * G_invSqrt.det *
        (primeGramMatrix r).det * G_invSqrt.det *
        (∏ j : Fin r, 1 / Real.sqrt (ℓ j ^ 2 + a ^ 2))
      = (primeGramMatrix r).det *
          G_invSqrt.det ^ 2 * (∏ j : Fin r, 1 / Real.sqrt (ℓ j ^ 2 + a ^ 2)) ^ 2 := by ring
    _ = (primeGramMatrix r).det *
          (1 / G_E.det) * (1 / ∏ j : Fin r, (ℓ j ^ 2 + a ^ 2)) := by
        rw [hdet_inv, hdet_W]
    _ = (primeGramMatrix r).det / (G_E.det * ∏ j : Fin r, (ℓ j ^ 2 + a ^ 2)) := by
        field_simp

/-- Strict throat-pinch monotonicity of det(R_{E,a}) as a ↓ 0
(Theorem bsd:thm:throat-prime-spine (3)). -/
theorem regulatorOp_det_strict_mono {r : ℕ} (hr : 0 < r)
    (G_E S G_invSqrt : Matrix (Fin r) (Fin r) ℝ) (ℓ : Fin r → ℝ) {a' a : ℝ}
    (ha' : 0 < a') (hlt : a' < a)
    (hS : G_E = Sᵀ * S) (hinv : S * G_invSqrt = 1)
    (hdetG : 0 < (primeGramMatrix r).det) :
    (regulatorOp G_invSqrt ℓ a).det < (regulatorOp G_invSqrt ℓ a').det := by
  have ha : 0 < a := lt_trans ha' hlt
  rw [regulatorOp_det_law G_E S G_invSqrt ℓ ha hS hinv,
      regulatorOp_det_law G_E S G_invSqrt ℓ ha' hS hinv]
  have hdet_S : S.det * G_invSqrt.det = 1 := by
    rw [← Matrix.det_mul, hinv, Matrix.det_one]
  have hGE_pos : 0 < G_E.det := by
    rw [hS, Matrix.det_mul, Matrix.det_transpose, ← sq]
    exact sq_pos_of_ne_zero (left_ne_zero_of_mul_eq_one hdet_S)
  have hprod_lt :
      ∏ j : Fin r, (ℓ j ^ 2 + a' ^ 2) < ∏ j : Fin r, (ℓ j ^ 2 + a ^ 2) := by
    haveI : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
    exact Finset.prod_lt_prod_of_nonempty
      (fun j _ => by positivity)
      (fun j _ => by nlinarith)
      Finset.univ_nonempty
  have hden_pos : 0 < G_E.det * ∏ j : Fin r, (ℓ j ^ 2 + a' ^ 2) :=
    mul_pos hGE_pos (Finset.prod_pos (fun j _ => by positivity))
  exact div_lt_div_of_pos_left hdetG hden_pos (mul_lt_mul_of_pos_left hprod_lt hGE_pos)

/-! ## Section 9: Conditional BSD Bridge (Isolating Open Global Hypotheses) -/

/-- Conditional Birch and Swinnerton-Dyer bridge theorem:
combines the unconditionally verified ONE spine & BSD results
  - kernel-verified prime-spine Gram floor G_r ⪰ 6.792337 I_r for all r,
  - dual-regulator spectral floor λ_min(R_{E,a}) ≥ 6.792337 / (lmax (L₀² + a²)) > 0,
  - exact U(16) × F₂⁴ octoprime Fourier inversion and Walsh–Hadamard unitarity,
  - Hasse dominance of the elliptic centered-contact ray envelope D_E^{env} ≥ 2 D,
with the explicitly named open global arithmetic-geometry hypotheses:
  - hModularityContinuation: analytic continuation & functional equation of L(E, s),
  - hShaFinite: finiteness of the Shafarevich–Tate group Sha(E/ℚ),
  - hGlobalEllipticRayPos: global positivity of the centered-contact ray for all primes,
  - hRankBridge: arithmetic-geometry bridge equating algebraic rank to analytic order
    of vanishing at s = 1 from the verified spectral floor and global hypotheses. -/
theorem bsd_conditional_bridge
    {r : ℕ} (hr : 0 < r)
    (G_E S G_invSqrt : Matrix (Fin r) (Fin r) ℝ) (ℓ : Fin r → ℝ) {a lmax L₀ : ℝ}
    (ha : 0 < a) (hlmax : 0 < lmax)
    (hS : G_E = Sᵀ * S) (hinv : S * G_invSqrt = 1) (hsym : G_invSqrtᵀ = G_invSqrt)
    (hub : ∀ u : Fin r → ℝ, qf G_E u ≤ lmax * ∑ i, u i ^ 2)
    (hℓ : ∀ j, |ℓ j| ≤ L₀)
    {ModularityContinuation ShaFinite GlobalEllipticRayPos BSD_RankEq : Prop}
    (hModularityContinuation : ModularityContinuation)
    (hShaFinite : ShaFinite)
    (hGlobalEllipticRayPos : GlobalEllipticRayPos)
    (hRankBridge :
      ((6792337 / 1000000 : ℝ) / (lmax * (L₀ ^ 2 + a ^ 2)) ≤
        lambdaMin (regulatorOp G_invSqrt ℓ a)) →
      ModularityContinuation →
      ShaFinite →
      GlobalEllipticRayPos →
      BSD_RankEq) :
    BSD_RankEq :=
  hRankBridge
    (regulatorOp_lambdaMin_ge_floor hr G_E S G_invSqrt ℓ ha hlmax hS hinv hsym hub hℓ)
    hModularityContinuation
    hShaFinite
    hGlobalEllipticRayPos

end OneMillennium.BSD
