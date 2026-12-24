import Mathlib
import OneMillennium.TriuneCodon
import OneMillennium.MinimalThroat
import OneMillennium.GramFloorVerified

/-!
# Chapter 3 — The Hodge Conjecture

Formalization of the unconditional algebraic, combinatorial, analytic, and
linear-algebraic theorems of Chapter 3 of *ONE ~ Millennium*
(doi:10.5281/zenodo.25580159):

1. Persistent identity fiber and exact 2-centered prime / integer-wide address
   telescoping laws (§3.1).
2. Integer-wide locking ledger S_n^ℤ = n² + (n+1)², scalar Lyapunov phase-lock
   law, and cumulative Matthews threshold genealogy (§3.2).
3. Diagonal-balance (p,p) selection, receipt injectivity, and Hankel–Vandermonde
   moment self-reconstruction with exact order-K recurrence (§3.3).
4. Nested product carriers A_M = (ℙ¹)^M, exact Kronecker identity intersection
   Y_S · D_T = δ_{S,T}, carrier extension compatibility, Pascal continuation,
   and prime-2 native Hodge surjectivity NatCl ∘ Alg = id (§3.4).
5. Pascal origin-recentering cocycle P(a+b) = P(a) P(b), det P(a) = 1, and
   faithful correspondence algebra (§3.5).
6. Four-way target-correspondence / accumulated-receipt equivalence and exact
   cycle extraction corollary (§3.6).
7. Triune Codon orthogonal splitting, prime-reciprocal abscissa injectivity by
   unique prime factorization, and minimal-throat prime-spine Hodge spectral
   floor Δ_Hdg^(p)(a) = c / (L₀² + a²)^p reusing
   OneMillennium.GramFloorVerified.primeGramMatrix_floor_6792337 (§3.7),
   plus the conditional Hodge bridge isolating the global algebraic-geometry
   target-correspondence hypothesis.
-/

namespace OneMillennium.Hodge

open scoped Matrix BigOperators
open OneMillennium.Triune
open OneMillennium.Throat
open OneMillennium.GramFloorCert
open OneMillennium.GramFloorVerified

/-! ## Section 1: Persistent Identity Fiber & 2-Centered Address Laws -/

/-- Persistent identity fiber theorem (§3.1):
an update F on E_I = ⨆_{i ∈ I} ({i} × X_i) preserves persistent identity
(π_I ∘ F = π_I) iff F has fiber form F(i, x) = (i, F_i(x)). -/
theorem persistent_identity_fiber {I : Type*} {X : I → Type*}
    (F : (Σ i : I, X i) → (Σ i : I, X i)) :
    (∀ s, (F s).1 = s.1) ↔
      ∃ Fi : ∀ i : I, X i → X i, ∀ i x, F ⟨i, x⟩ = ⟨i, Fi i x⟩ := by
  constructor
  · intro h
    refine ⟨fun i x => (show (F ⟨i, x⟩).1 = i from h ⟨i, x⟩) ▸ (F ⟨i, x⟩).2, fun i x => ?_⟩
    exact Sigma.ext (h ⟨i, x⟩) (by simp)
  · rintro ⟨Fi, hFi⟩ ⟨i, x⟩
    simp [hFi i x]

/-- Exact 2-centered prime address telescoping law (§3.1):
for any positive sequence p with p 0 = 2,
  ∑_{j=0}^{n-1} log(p_{j+1} / p_j) = log(p_n / 2). -/
theorem prime_address_telescope (p : ℕ → ℝ) (hpos : ∀ j, 0 < p j) (n : ℕ) :
    ∑ j ∈ Finset.range n, Real.log (p (j + 1) / p j) = Real.log (p n / p 0) := by
  induction n with
  | zero =>
    simp [div_self (hpos 0).ne']
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    rw [← Real.log_mul (div_pos (hpos k) (hpos 0)).ne' (div_pos (hpos (k + 1)) (hpos k)).ne']
    congr 1
    field_simp [(hpos 0).ne', (hpos k).ne']

/-- Exact 2-centered integer-wide address telescoping law (§3.1):
  ∑_{r=2}^{n-1} log((r+1)/r) = log(n / 2) for all n ≥ 2. -/
theorem integer_address_telescope {n : ℕ} (hn : 2 ≤ n) :
    ∑ r ∈ Finset.Ico 2 n, Real.log (((r + 1 : ℕ) : ℝ) / (r : ℝ)) =
      Real.log ((n : ℝ) / 2) := by
  induction n, hn using Nat.le_induction with
  | base =>
    simp
  | succ k hk ih =>
    rw [Finset.sum_Ico_succ_top hk, ih]
    have hkpos : (0 : ℝ) < (k : ℝ) := by positivity
    have hk1pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    rw [← Real.log_mul (by positivity) (by positivity)]
    congr 1
    field_simp [hkpos.ne']

/-! ## Section 2: Integer-Wide Locking Ledger & Scalar Lyapunov Law -/

/-- Integer-wide Matthews locking capacity S_n^ℤ = n² + (n+1)². -/
def lockCap (n : ℕ) : ℕ := n ^ 2 + (n + 1) ^ 2

/-- Algebraic identities for S_n^ℤ (§3.2):
S_n^ℤ = 2n² + 2n + 1, S_2^ℤ = 13, S_{n+1}^ℤ = S_n^ℤ + 4(n+1), and gcd(n, n+1) = 1. -/
theorem lockCap_identities (n : ℕ) :
    lockCap n = 2 * n ^ 2 + 2 * n + 1 ∧
    lockCap 2 = 13 ∧
    lockCap (n + 1) = lockCap n + 4 * (n + 1) ∧
    Nat.Coprime n (n + 1) := by
  refine ⟨by unfold lockCap; ring, by unfold lockCap; norm_num, by unfold lockCap; ring,
    Nat.coprime_self_add_right.mpr (Nat.coprime_one_right n)⟩

/-- Consecutive-integer increment ρ_n = log((n+1)/n). -/
noncomputable def intStep (n : ℕ) : ℝ := Real.log (((n + 1 : ℕ) : ℝ) / (n : ℝ))

/-- Subcriticality of the normalized integer-wide step ratio (§3.2):
for every n ≥ 2, 0 < ρ_n / S_n^ℤ < 1. -/
theorem intStep_ratio_mem_Ioo {n : ℕ} (hn : 2 ≤ n) :
    0 < intStep n / (lockCap n : ℝ) ∧ intStep n / (lockCap n : ℝ) < 1 := by
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnPos : (0 : ℝ) < (n : ℝ) := by linarith
  have hSpos : (0 : ℝ) < (lockCap n : ℝ) := by
    unfold lockCap; positivity
  have hgt1 : (1 : ℝ) < ((n + 1 : ℕ) : ℝ) / (n : ℝ) := by
    rw [one_lt_div hnPos]; push_cast; linarith
  have hρpos : 0 < intStep n := Real.log_pos hgt1
  have hρlt : intStep n < 1 / (n : ℝ) := by
    unfold intStep
    have hlog := Real.log_le_sub_one_of_pos (div_pos (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ)) hnPos)
    have hdiff : ((n + 1 : ℕ) : ℝ) / (n : ℝ) - 1 = 1 / (n : ℝ) := by
      push_cast; field_simp [hnPos.ne']; ring
    rw [hdiff] at hlog
    -- Strict inequality since (n+1)/n ≠ 1
    have hstrict := Real.log_lt_sub_one_of_pos
      (div_pos (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ)) hnPos) hgt1.ne'
    rw [hdiff] at hstrict
    exact hstrict
  have h1n_lt_S : 1 / (n : ℝ) < (lockCap n : ℝ) := by
    have hSge : (13 : ℝ) ≤ (lockCap n : ℝ) := by
      unfold lockCap; push_cast; nlinarith
    have h1n_le : 1 / (n : ℝ) ≤ 1 / 2 := by
      exact one_div_le_one_div_of_le (by norm_num) hnR
    linarith
  refine ⟨div_pos hρpos hSpos, ?_⟩
  rw [div_lt_one hSpos]
  linarith

/-- Principal phase-lock equilibrium Δ_{n,*}^ℤ = arcsin(ρ_n / S_n^ℤ) lies in (0, π/2)
with strictly positive cosine (§3.2). -/
theorem equilPhase_mem_Ioo {n : ℕ} (hn : 2 ≤ n) :
    let Δstar := Real.arcsin (intStep n / (lockCap n : ℝ))
    0 < Δstar ∧ Δstar < Real.pi / 2 ∧ 0 < Real.cos Δstar := by
  intro Δstar
  have ⟨h0, h1⟩ := intStep_ratio_mem_Ioo hn
  have hpos : 0 < Δstar := by
    dsimp [Δstar]
    rw [← Real.arcsin_zero]
    exact Real.arcsin_lt_arcsin (by norm_num) h0 h1.le
  have hlt : Δstar < Real.pi / 2 := by
    dsimp [Δstar]
    rw [← Real.arcsin_one]
    exact Real.arcsin_lt_arcsin (by linarith) h1 (le_refl 1)
  refine ⟨hpos, hlt, Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hlt⟩⟩

/-- Scalar Lyapunov potential V(Δ) = -ρ Δ - S cos Δ (§3.2). -/
noncomputable def lyapunovV (ρ S Δ : ℝ) : ℝ := -ρ * Δ - S * Real.cos Δ

/-- Exact first derivative V'(Δ) = -ρ + S sin Δ and second derivative V''(Δ) = S cos Δ,
establishing V'(Δ_*) = 0, V''(Δ_*) > 0, and Lyapunov descent d/dτ V(Δ(τ)) = -(Δ̇)² ≤ 0 (§3.2). -/
theorem lyapunovV_laws (ρ S : ℝ) :
    (∀ Δ, HasDerivAt (lyapunovV ρ S) (-ρ + S * Real.sin Δ) Δ) ∧
    (∀ Δ, HasDerivAt (fun x => -ρ + S * Real.sin x) (S * Real.cos Δ) Δ) ∧
    (∀ (Δ : ℝ → ℝ) (τ : ℝ),
      HasDerivAt Δ (ρ - S * Real.sin (Δ τ)) τ →
      HasDerivAt (fun t => lyapunovV ρ S (Δ t)) (-((ρ - S * Real.sin (Δ τ)) ^ 2)) τ) := by
  have h1 : ∀ Δ, HasDerivAt (lyapunovV ρ S) (-ρ + S * Real.sin Δ) Δ := by
    intro Δ
    unfold lyapunovV
    have ha : HasDerivAt (fun x => -ρ * x) (-ρ * 1) Δ := (hasDerivAt_id Δ).const_mul (-ρ)
    have hb : HasDerivAt (fun x => S * Real.cos x) (S * (-Real.sin Δ)) Δ :=
      (Real.hasDerivAt_cos Δ).const_mul S
    convert ha.sub hb using 1
    ring
  have h2 : ∀ Δ, HasDerivAt (fun x => -ρ + S * Real.sin x) (S * Real.cos Δ) Δ := by
    intro Δ
    have ha : HasDerivAt (fun _ : ℝ => -ρ) 0 Δ := hasDerivAt_const Δ (-ρ)
    have hb : HasDerivAt (fun x => S * Real.sin x) (S * Real.cos Δ) Δ :=
      (Real.hasDerivAt_sin Δ).const_mul S
    convert ha.add hb using 1
    ring
  refine ⟨h1, h2, fun Δ τ hΔ => ?_⟩
  have hcomp := (h1 (Δ τ)).comp τ hΔ
  convert hcomp using 1
  ring

/-- At the principal equilibrium Δ_* = arcsin(ρ_n / S_n^ℤ),
V'(Δ_*) = 0 and V''(Δ_*) = S_n^ℤ cos Δ_* > 0 (§3.2). -/
theorem lyapunovV_at_equil {n : ℕ} (hn : 2 ≤ n) :
    let ρ := intStep n
    let S := (lockCap n : ℝ)
    let Δstar := Real.arcsin (ρ / S)
    (-ρ + S * Real.sin Δstar = 0) ∧ (0 < S * Real.cos Δstar) := by
  intro ρ S Δstar
  have ⟨h0, h1⟩ := intStep_ratio_mem_Ioo hn
  have hSpos : 0 < S := by dsimp [S, lockCap]; positivity
  have ⟨_, _, hcos⟩ := equilPhase_mem_Ioo hn
  refine ⟨?_, mul_pos hSpos hcos⟩
  have hsin : Real.sin Δstar = ρ / S := Real.sin_arcsin (by linarith) h1.le
  rw [hsin]
  field_simp [hSpos.ne']
  ring

/-! ## Section 3: Cumulative Matthews Threshold Genealogy -/

/-- Finite locking polynomial K_N(σ) = ∏_{n=2}^{N-1} (σ - S_n^ℤ) (§3.2). -/
def lockPoly (N : ℕ) (σ : ℝ) : ℝ :=
  ∏ n ∈ Finset.Ico 2 N, (σ - (lockCap n : ℝ))

/-- Nested threshold algebra K_{N+1}(σ) = (σ - S_N^ℤ) K_N(σ) for N ≥ 2 (§3.2). -/
theorem lockPoly_step {N : ℕ} (hN : 2 ≤ N) (σ : ℝ) :
    lockPoly (N + 1) σ = (σ - (lockCap N : ℝ)) * lockPoly N σ := by
  unfold lockPoly
  rw [Finset.prod_Ico_succ_top hN, mul_comm]

/-- Extremal primitive demand (§3.2, Theorem (2)):
for any adjacent primes p ≥ 3, q ≥ 5 satisfying Bertrand's bound q < 2 p,
  log(q / p) / (p² + q²) < log(3 / 2) / 13. -/
theorem extremal_primitive_demand {p q : ℝ} (hp : 3 ≤ p) (hq : 5 ≤ q) (hber : q < 2 * p) :
    Real.log (q / p) / (p ^ 2 + q ^ 2) < Real.log (3 / 2) / 13 := by
  have hppos : 0 < p := by linarith
  have hqpos : 0 < q := by linarith
  have hS : (34 : ℝ) ≤ p ^ 2 + q ^ 2 := by nlinarith
  have hSpos : 0 < p ^ 2 + q ^ 2 := by linarith
  have hlog_lt : Real.log (q / p) < Real.log 2 := by
    apply Real.log_lt_log (div_pos hqpos hppos)
    rw [div_lt_iff₀ hppos]
    exact hber
  have hlog32_pos : 0 < Real.log (3 / 2) := Real.log_pos (by norm_num)
  have hkey : 13 * Real.log 2 < 34 * Real.log (3 / 2) := by
    have hpow : (2 : ℝ) ^ (13 : ℕ) < (3 / 2 : ℝ) ^ (34 : ℕ) := by norm_num
    have hlog := Real.log_lt_log (by positivity) hpow
    rw [Real.log_pow, Real.log_pow] at hlog
    push_cast at hlog
    exact hlog
  rw [div_lt_div_iff₀ hSpos (by norm_num : (0 : ℝ) < 13)]
  nlinarith

/-- Saddle barrier step positivity: 42 - π log 2 > 0 (§3.2, Theorem (3)). -/
theorem saddle_barrier_margin_pos : 0 < 42 - Real.pi * Real.log 2 := by
  have hpi : Real.pi < 4 := Real.pi_lt_four
  have hlog2 : Real.log 2 < 1 := by
    have h := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)
    linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  nlinarith

/-- Elementary rapidity upper bound: artanh(u) = (1/2) log((1+u)/(1-u)) ≤ 2u on [0, 1/2]. -/
theorem artanh_le_two_mul {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    (1 / 2 : ℝ) * Real.log ((1 + u) / (1 - u)) ≤ 2 * u := by
  have h1mu : 0 < 1 - u := by linarith
  have hpos : 0 < (1 + u) / (1 - u) := div_pos (by linarith) h1mu
  have hlog := Real.log_le_sub_one_of_pos hpos
  have hsub : (1 + u) / (1 - u) - 1 = 2 * u / (1 - u) := by
    field_simp [h1mu.ne']; ring
  rw [hsub] at hlog
  have hle : 2 * u / (1 - u) ≤ 4 * u := by
    rw [div_le_iff₀ h1mu]
    nlinarith
  linarith

/-- Convergent infinite boost (§3.2, Theorem (4)):
any sequence of subcritical demands 0 ≤ ν_n ≤ C / (n+1)² (with ν_n ≤ 1/2)
has summable native rapidities r_n = artanh(ν_n). -/
theorem rapidity_summable {ν : ℕ → ℝ} {C : ℝ}
    (h0 : ∀ n, 0 ≤ ν n) (h12 : ∀ n, ν n ≤ 1 / 2)
    (hdom : ∀ n, ν n ≤ C / ((n + 1 : ℝ) ^ 2)) :
    Summable (fun n : ℕ => (1 / 2 : ℝ) * Real.log ((1 + ν n) / (1 - ν n))) := by
  have hbase : Summable (fun n : ℕ => 2 * C * (1 / ((n + 1 : ℝ) ^ 2))) := by
    have h1 : Summable (fun n : ℕ => (1 : ℝ) / ((n : ℝ) ^ 2)) :=
      Real.summable_one_div_nat_pow.mpr (by norm_num)
    have h2 : Summable (fun n : ℕ => (1 : ℝ) / (((n + 1 : ℕ) : ℝ) ^ 2)) :=
      (summable_nat_add_iff 1).mpr h1
    simpa [Nat.cast_add, Nat.cast_one] using h2.mul_left (2 * C)
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) hbase
  · have hge1 : (1 : ℝ) ≤ (1 + ν n) / (1 - ν n) := by
      rw [one_le_div (by linarith [h12 n])]
      linarith [h0 n]
    exact mul_nonneg (by norm_num) (Real.log_nonneg hge1)
  · calc (1 / 2 : ℝ) * Real.log ((1 + ν n) / (1 - ν n))
        ≤ 2 * ν n := artanh_le_two_mul (h0 n) (h12 n)
      _ ≤ 2 * (C / ((n + 1 : ℝ) ^ 2)) := by linarith [hdom n]
      _ = 2 * C * (1 / ((n + 1 : ℝ) ^ 2)) := by ring

/-! ## Section 4: Diagonal-Balance Selection & Hankel–Vandermonde Self-Reconstruction -/

/-- Diagonal-balance selection (§3.3):
continuous phase balance e^{i(a-b)θ} = 1 for all θ ∈ ℝ holds iff a = b. -/
theorem diagonal_balance_iff (a b : ℕ) :
    (∀ θ : ℝ, Complex.exp (Complex.I * ((a : ℂ) - (b : ℂ)) * (θ : ℂ)) = 1) ↔ a = b := by
  constructor
  · intro h
    by_contra hne
    have hdiff : ((a : ℝ) - (b : ℝ)) ≠ 0 := by
      intro h0
      apply hne
      have : (a : ℝ) = (b : ℝ) := sub_eq_zero.mp h0
      exact_mod_cast this
    have hspec := h (Real.pi / ((a : ℝ) - (b : ℝ)))
    have harg : Complex.I * ((a : ℂ) - (b : ℂ)) * ((Real.pi / ((a : ℝ) - (b : ℝ)) : ℝ) : ℂ) =
        Complex.I * (Real.pi : ℂ) := by
      push_cast
      have hdiffC : ((a : ℂ) - (b : ℂ)) ≠ 0 := by
        exact_mod_cast hdiff
      field_simp [hdiffC]
    rw [harg, mul_comm Complex.I, Complex.exp_pi_mul_I] at hspec
    norm_num at hspec
  · rintro rfl θ
    simp

/-- At odd depth m, no (a, b) with a + b = m satisfies continuous phase balance (§3.3). -/
theorem diagonal_balance_odd_empty {m : ℕ} (hodd : Odd m) (a b : ℕ) (hab : a + b = m) :
    ¬ (∀ θ : ℝ, Complex.exp (Complex.I * ((a : ℂ) - (b : ℂ)) * (θ : ℂ)) = 1) := by
  rw [diagonal_balance_iff]
  rintro rfl
  rcases hodd with ⟨k, hk⟩
  omega

/-- k-th moment of a finite atomic receipt R = ∑_j c_j δ_{b_j} (§3.3). -/
def receiptMoment {F : Type*} [CommRing F] {K : ℕ} (b c : Fin K → F) (k : ℕ) : F :=
  ∑ j : Fin K, c j * b j ^ k

/-- K × K Hankel matrix H_R = (r_{i+j})_{0 ≤ i, j ≤ K-1} (§3.3). -/
def hankelMat {F : Type*} [CommRing F] {K : ℕ} (b c : Fin K → F) : Matrix (Fin K) (Fin K) F :=
  Matrix.of fun i j => receiptMoment b c (i.val + j.val)

/-- Column-indexed Vandermonde matrix V_b = (b_j^i)_{0 ≤ i, j ≤ K-1} = (Matrix.vandermonde b)ᵀ. -/
def vandermondeCol {F : Type*} [CommRing F] {K : ℕ} (b : Fin K → F) : Matrix (Fin K) (Fin K) F :=
  (Matrix.vandermonde b)ᵀ

/-- Exact Hankel–Vandermonde factorization H_R = V_b · diag(c) · V_bᵀ
(Theorem §3.3 (2)). -/
theorem hankel_factorization {F : Type*} [CommRing F] {K : ℕ} (b c : Fin K → F) :
    hankelMat b c = vandermondeCol b * Matrix.diagonal c * (vandermondeCol b)ᵀ := by
  ext i j
  simp only [hankelMat, vandermondeCol, receiptMoment, Matrix.of_apply, Matrix.mul_apply,
    Matrix.diagonal_apply, Matrix.transpose_apply, Matrix.vandermonde_apply,
    mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [pow_add]
  ring

/-- Exact Hankel determinant formula det(H_R) = (det V_b)² · ∏_j c_j
(Theorem §3.3 (2)). -/
theorem hankel_det {F : Type*} [CommRing F] {K : ℕ} (b c : Fin K → F) :
    (hankelMat b c).det = (Matrix.vandermonde b).det ^ 2 * ∏ j : Fin K, c j := by
  rw [hankel_factorization, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal,
      vandermondeCol, Matrix.det_transpose, Matrix.transpose_transpose]
  ring

/-- Nonvanishing of det(H_R) for distinct abscissas b_i ≠ b_j and nonzero weights c_j ≠ 0
(Theorem §3.3 (2)). -/
theorem hankel_det_ne_zero {F : Type*} [Field F] {K : ℕ} (b c : Fin K → F)
    (hb : Function.Injective b) (hc : ∀ j, c j ≠ 0) :
    (hankelMat b c).det ≠ 0 := by
  rw [hankel_det]
  have hv : (Matrix.vandermonde b).det ≠ 0 := by
    rw [Matrix.det_vandermonde]
    refine Finset.prod_ne_zero_iff.mpr (fun i _ => ?_)
    refine Finset.prod_ne_zero_iff.mpr (fun j hj => ?_)
    rw [Finset.mem_Ioi] at hj
    exact sub_ne_zero.mpr (fun h => ne_of_gt hj (hb h))
  have hprod : (∏ j : Fin K, c j) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun j _ => hc j)
  exact mul_ne_zero (pow_ne_zero 2 hv) hprod

/-- Receipt injectivity / unique weight recovery from the first K moments
(Theorem §3.3 (3)): if b is injective and two weight vectors c, c' produce the
same first K moments, then c = c'. -/
theorem receipt_moments_injective {F : Type*} [Field F] {K : ℕ} (b c c' : Fin K → F)
    (hb : Function.Injective b)
    (hm : ∀ i : Fin K, receiptMoment b c i.val = receiptMoment b c' i.val) :
    c = c' := by
  have hmv : vandermondeCol b *ᵥ c = vandermondeCol b *ᵥ c' := by
    ext i
    have hi := hm i
    simp only [Matrix.mulVec, dotProduct, vandermondeCol, Matrix.transpose_apply,
      Matrix.vandermonde_apply, receiptMoment] at hi ⊢
    convert hi using 1 <;> (refine Finset.sum_congr rfl (fun j _ => by ring))
  have hdet : (vandermondeCol b).det ≠ 0 := by
    rw [vandermondeCol, Matrix.det_transpose, Matrix.det_vandermonde]
    refine Finset.prod_ne_zero_iff.mpr (fun i _ => ?_)
    refine Finset.prod_ne_zero_iff.mpr (fun j hj => ?_)
    rw [Finset.mem_Ioi] at hj
    exact sub_ne_zero.mpr (fun h => ne_of_gt hj (hb h))
  have hunit : IsUnit (vandermondeCol b).det := isUnit_iff_ne_zero.mpr hdet
  have hmul := congr_arg ((vandermondeCol b)⁻¹ *ᵥ ·) hmv
  simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit] using hmul

/-- Exact order-K moment recurrence (Theorem §3.3 (1)):
for the support polynomial P_R(λ) = ∏_{j=1}^K (λ - b_j),
  ∑_{l=0}^K (coeff l P_R) · r_{k+l} = 0 for every k ≥ 0. -/
theorem moment_order_K_recurrence {F : Type*} [CommRing F] {K : ℕ}
    (b c : Fin K → F) (k : ℕ) :
    let P : Polynomial F := ∏ j : Fin K, (Polynomial.X - Polynomial.C (b j))
    ∑ l ∈ Finset.range (K + 1), P.coeff l * receiptMoment b c (k + l) = 0 := by
  intro P
  have hdeg : P.natDegree ≤ K := by
    calc P.natDegree
        ≤ ∑ j : Fin K, (Polynomial.X - Polynomial.C (b j)).natDegree :=
          Polynomial.natDegree_prod_le _ _
      _ ≤ ∑ _j : Fin K, 1 := by
          refine Finset.sum_le_sum (fun j _ => ?_)
          exact Polynomial.natDegree_X_sub_C_le (b j)
      _ = K := by simp
  have hroot : ∀ j : Fin K, Polynomial.eval (b j) P = 0 := by
    intro j
    simp only [P, Polynomial.eval_prod]
    refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
    simp
  calc ∑ l ∈ Finset.range (K + 1), P.coeff l * receiptMoment b c (k + l)
      = ∑ l ∈ Finset.range (K + 1), ∑ j : Fin K,
          (c j * b j ^ k) * (P.coeff l * b j ^ l) := by
        refine Finset.sum_congr rfl (fun l _ => ?_)
        unfold receiptMoment
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [pow_add]; ring
    _ = ∑ j : Fin K, (c j * b j ^ k) *
          ∑ l ∈ Finset.range (K + 1), P.coeff l * b j ^ l := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun j _ => (Finset.mul_sum _ _ _).symm)
    _ = ∑ j : Fin K, (c j * b j ^ k) * Polynomial.eval (b j) P := by
        refine Finset.sum_congr rfl (fun j _ => ?_)
        congr 1
        rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg)]
    _ = 0 := by
        refine Finset.sum_eq_zero (fun j _ => ?_)
        rw [hroot j, mul_zero]

/-! ## Section 5: Nested Product Carriers & Prime-2 Native Hodge Surjectivity -/

/-- p-element coordinate subsets of {1, ..., M}, indexing the basis Y_S of A_M = (ℙ¹)^M. -/
abbrev PSets (M p : ℕ) := { S : Finset (Fin M) // S.card = p }

/-- Combinatorial identity intersection certificate (Master 12.40, §3.4):
for p-element subsets S, T ⊆ Fin M, the exterior product Y_S · D_T has no repeated
factor (h_i² = 0) iff S ∩ Tᶜ = ∅, which holds iff S = T. -/
theorem intersection_disjoint_iff_eq {M p : ℕ} (S T : PSets M p) :
    (S.1 ∩ (Finset.univ \ T.1) = ∅) ↔ S = T := by
  constructor
  · intro h
    apply Subtype.ext
    have hsub : S.1 ⊆ T.1 := by
      intro i hi
      by_contra hiT
      have hmem : i ∈ S.1 ∩ (Finset.univ \ T.1) :=
        Finset.mem_inter.mpr ⟨hi, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hiT⟩⟩
      rw [h] at hmem
      exact Finset.notMem_empty i hmem
    exact Finset.eq_of_subset_of_card_le hsub (by rw [S.2, T.2])
  · rintro rfl
    ext i
    simp

/-- Exact coordinate intersection pairing Y_S · D_T on A_M = (ℙ¹)^M (§3.4). -/
def carrierPair {M p : ℕ} (S T : PSets M p) : ℚ :=
  if S.1 ∩ (Finset.univ \ T.1) = ∅ then 1 else 0

/-- Identity intersection certificate Y_S · D_T = δ_{S, T} (Master 12.40). -/
theorem carrierPair_eq_kronecker {M p : ℕ} (S T : PSets M p) :
    carrierPair S T = if S = T then 1 else 0 := by
  unfold carrierPair
  by_cases h : S = T
  · rw [if_pos ((intersection_disjoint_iff_eq S T).mpr h), if_pos h]
  · rw [if_neg (fun hc => h ((intersection_disjoint_iff_eq S T).mp hc)), if_neg h]

/-- Native algebraization Alg(v) and intersection readback NatCl(Z) on A_M (§3.4). -/
def nativeAlg {M p : ℕ} (v : PSets M p → ℚ) : PSets M p → ℚ := v

def nativeCl {M p : ℕ} (Z : PSets M p → ℚ) : PSets M p → ℚ :=
  fun T => ∑ S : PSets M p, Z S * carrierPair S T

/-- Prime-2 native Hodge surjectivity (Master 12.41, §3.4):
  NatCl ∘ Alg = id, hence NatCl is surjective onto the entire balanced depth-2p space. -/
theorem native_hodge_surjectivity (M p : ℕ) :
    (∀ v : PSets M p → ℚ, nativeCl (nativeAlg v) = v) ∧
    Function.Surjective (nativeCl (M := M) (p := p)) := by
  have hid : ∀ v : PSets M p → ℚ, nativeCl (nativeAlg v) = v := by
    intro v
    ext T
    unfold nativeCl nativeAlg
    simp_rw [carrierPair_eq_kronecker]
    simp
  exact ⟨hid, fun v => ⟨nativeAlg v, hid v⟩⟩

/-- Adjoining a new factor A_M ↦ A_M × ℙ¹ preserves card p and the exact Kronecker
intersection pairing Y_S · D_T = δ_{S, T} (Master 12.40). -/
def extendPSet {M p : ℕ} (S : PSets M p) : PSets (M + 1) p :=
  ⟨S.1.map Fin.castSuccEmb, by rw [Finset.card_map, S.2]⟩

theorem carrier_extension_preserves_pair {M p : ℕ} (S T : PSets M p) :
    carrierPair (extendPSet S) (extendPSet T) = carrierPair S T := by
  rw [carrierPair_eq_kronecker, carrierPair_eq_kronecker]
  have hinj : Function.Injective (extendPSet (M := M) (p := p)) := by
    intro A B h
    apply Subtype.ext
    have h1 := congr_arg Subtype.val h
    exact Finset.map_injective Fin.castSuccEmb h1
  by_cases h : S = T
  · subst h; simp
  · rw [if_neg (fun h' => h (hinj h')), if_neg h]

/-- Exact Pascal continuation of carrier dimension (§3.7, Theorem (i)):
  |PSets (M+1) (p+1)| = |PSets M (p+1)| + |PSets M p|. -/
theorem pascal_continuation (M p : ℕ) :
    Fintype.card (PSets (M + 1) (p + 1)) =
      Fintype.card (PSets M (p + 1)) + Fintype.card (PSets M p) := by
  have hcard : ∀ m k : ℕ, Fintype.card (PSets m k) = Nat.choose m k := by
    intro m k
    have e : PSets m k ≃ (Finset.powersetCard k (Finset.univ : Finset (Fin m))) :=
      { toFun := fun S => ⟨S.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, S.2⟩⟩
        invFun := fun S => ⟨S.1, (Finset.mem_powersetCard.mp S.2).2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Fintype.card_congr e, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ,
        Fintype.card_fin]
  rw [hcard, hcard, hcard, Nat.choose_succ_succ, add_comm]

/-! ## Section 6: Pascal Origin-Recentering Cocycle & Correspondence Algebra -/

/-- Lower-triangular Pascal recentering matrix P(a)_{m,k} = C(m, k) (-a)^{m-k} (§3.5). -/
def pascalMat {F : Type*} [CommRing F] (L : ℕ) (a : F) : Matrix (Fin L) (Fin L) F :=
  Matrix.of fun m k =>
    if k.val ≤ m.val then (Nat.choose m.val k.val : F) * (-a) ^ (m.val - k.val) else 0

/-- Exact determinant-one law det P(a) = 1 (§3.5, Theorem (3)). -/
theorem pascalMat_det_one {F : Type*} [CommRing F] (L : ℕ) (a : F) :
    (pascalMat L a).det = 1 := by
  have htri : (pascalMat L a).BlockTriangular OrderDual.toDual := by
    intro m k hmk
    simp only [pascalMat, Matrix.of_apply]
    have hlt : m.val < k.val := hmk
    rw [if_neg (not_le.mpr hlt)]
  rw [Matrix.det_of_lowerTriangular _ htri]
  refine Finset.prod_eq_one (fun m _ => ?_)
  simp [pascalMat]

/-- Exact cocycle law P(a) · P(b) = P(a + b) (§3.5, Theorem (3)). -/
theorem pascalMat_mul {F : Type*} [CommRing F] (L : ℕ) (a b : F) :
    pascalMat L a * pascalMat L b = pascalMat L (a + b) := by
  ext m k
  simp only [pascalMat, Matrix.mul_apply, Matrix.of_apply]
  by_cases hkm : k.val ≤ m.val
  · rw [if_pos hkm]
    -- Reindex the nonzero terms (k ≤ j ≤ m) by d = j - k ∈ range (m - k + 1)
    let S : Finset (Fin L) := Finset.univ.filter (fun j : Fin L => k.val ≤ j.val ∧ j.val ≤ m.val)
    have hsub :
        (∑ j : Fin L,
          (if j.val ≤ m.val then (Nat.choose m.val j.val : F) * (-a) ^ (m.val - j.val) else 0) *
          (if k.val ≤ j.val then (Nat.choose j.val k.val : F) * (-b) ^ (j.val - k.val) else 0)) =
        ∑ j ∈ S,
          (Nat.choose m.val j.val : F) * (Nat.choose j.val k.val : F) *
            (-a) ^ (m.val - j.val) * (-b) ^ (j.val - k.val) := by
      rw [← Finset.sum_subset (Finset.filter_subset (fun j : Fin L => k.val ≤ j.val ∧ j.val ≤ m.val) Finset.univ)]
      · refine Finset.sum_congr rfl (fun j hj => ?_)
        have ⟨hkj, hjm⟩ := (Finset.mem_filter.mp hj).2
        rw [if_pos hjm, if_pos hkj]
        ring
      · intro j _ hjS
        have hnot : ¬ (k.val ≤ j.val ∧ j.val ≤ m.val) := fun h =>
          hjS (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)
        by_cases hjm : j.val ≤ m.val
        · have hkj : ¬ k.val ≤ j.val := fun h => hnot ⟨h, hjm⟩
          simp [hjm, hkj]
        · simp [hjm]
    rw [hsub]
    have hbij :
        (∑ j ∈ S,
          (Nat.choose m.val j.val : F) * (Nat.choose j.val k.val : F) *
            (-a) ^ (m.val - j.val) * (-b) ^ (j.val - k.val)) =
        ∑ d ∈ Finset.range (m.val - k.val + 1),
          (Nat.choose m.val (k.val + d) : F) * (Nat.choose (k.val + d) k.val : F) *
            (-a) ^ (m.val - k.val - d) * (-b) ^ d := by
      symm
      refine Finset.sum_bij (fun d hd => (⟨k.val + d, by
          have := Finset.mem_range.mp hd; omega⟩ : Fin L))
        (fun d hd => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          dsimp only; have := Finset.mem_range.mp hd; omega⟩)
        (fun d₁ _ d₂ _ h => by
          have := congr_arg Fin.val h; dsimp at this; omega)
        (fun j hj => by
          have ⟨hkj, hjm⟩ := (Finset.mem_filter.mp hj).2
          refine ⟨j.val - k.val, Finset.mem_range.mpr (by omega), Fin.ext (by dsimp; omega)⟩)
        (fun d hd => by
          have := Finset.mem_range.mp hd
          have h1 : m.val - (k.val + d) = m.val - k.val - d := by omega
          have h2 : k.val + d - k.val = d := by omega
          simp [h1, h2])
    rw [hbij]
    have hchoose : ∀ d ∈ Finset.range (m.val - k.val + 1),
        (Nat.choose m.val (k.val + d) : F) * (Nat.choose (k.val + d) k.val : F) *
          (-a) ^ (m.val - k.val - d) * (-b) ^ d =
        (Nat.choose m.val k.val : F) *
          ((-b) ^ d * (-a) ^ (m.val - k.val - d) * (Nat.choose (m.val - k.val) d : F)) := by
      intro d hd
      have hdm : k.val + d ≤ m.val := by have := Finset.mem_range.mp hd; omega
      have hnat : Nat.choose m.val (k.val + d) * Nat.choose (k.val + d) k.val =
          Nat.choose m.val k.val * Nat.choose (m.val - k.val) d := by
        have h1 := Nat.choose_mul (n := m.val) (k := k.val + d) (s := k.val) (Nat.le_add_right k.val d)
        have h2 : k.val + d - k.val = d := by omega
        rwa [h2] at h1
      have hcast : (Nat.choose m.val (k.val + d) : F) * (Nat.choose (k.val + d) k.val : F) =
          (Nat.choose m.val k.val : F) * (Nat.choose (m.val - k.val) d : F) := by
        have hL : ((Nat.choose m.val (k.val + d) * Nat.choose (k.val + d) k.val : ℕ) : F) =
            ((Nat.choose m.val k.val * Nat.choose (m.val - k.val) d : ℕ) : F) :=
          congr_arg Nat.cast hnat
        simpa [Nat.cast_mul] using hL
      calc (Nat.choose m.val (k.val + d) : F) * (Nat.choose (k.val + d) k.val : F) *
              (-a) ^ (m.val - k.val - d) * (-b) ^ d
          = ((Nat.choose m.val (k.val + d) : F) * (Nat.choose (k.val + d) k.val : F)) *
              ((-b) ^ d * (-a) ^ (m.val - k.val - d)) := by ring
        _ = ((Nat.choose m.val k.val : F) * (Nat.choose (m.val - k.val) d : F)) *
              ((-b) ^ d * (-a) ^ (m.val - k.val - d)) := by rw [hcast]
        _ = (Nat.choose m.val k.val : F) *
              ((-b) ^ d * (-a) ^ (m.val - k.val - d) * (Nat.choose (m.val - k.val) d : F)) := by
            ring
    rw [Finset.sum_congr rfl hchoose, ← Finset.mul_sum, ← add_pow]
    congr 1
    rw [show -b + -a = -(a + b) by ring]
  · rw [if_neg hkm]
    refine Finset.sum_eq_zero (fun j _ => ?_)
    by_cases hjm : j.val ≤ m.val
    · have hkj : ¬ k.val ≤ j.val := fun h => hkm (le_trans h hjm)
      simp [hjm, hkj]
    · simp [hjm]

/-- Faithful correspondence algebra on the product carrier (§3.5, Theorem (3)):
  (Γ_H ∘ Γ_G)_* = (Γ_{HG})_* and Γ_G = Γ_H → G = H. -/
theorem correspondence_algebra_faithful {M p : ℕ}
    (G H : Matrix (PSets M p) (PSets M p) ℚ) :
    (∀ v, H *ᵥ (G *ᵥ v) = (H * G) *ᵥ v) ∧
    ((∀ v, G *ᵥ v = H *ᵥ v) → G = H) := by
  refine ⟨fun v => Matrix.mulVec_mulVec v H G, fun h => ?_⟩
  ext S T
  have hT := congr_fun (h (Pi.single T 1)) S
  simpa [Matrix.mulVec_single] using hT

/-! ## Section 7: Four-Way Target-Correspondence Equivalence & Cycle Extraction -/

/-- Four-way target-correspondence / accumulated-receipt equivalence (§3.6):
for any smooth projective target X (modeled abstractly via its rational Hodge space H,
Chow group CH, cycle-class map clX : CH →ₗ[ℚ] H, product carrier spaces W, V, R with
linear isomorphisms Rec : V ≃ₗ[ℚ] R and clA : W ≃ₗ[ℚ] V, basis Y : PSets M p → W
with y S = clA (Y S), retraction R : V →ₗ[ℚ] H with R ∘ E = id, and correspondence
action Corr : Type* with clCorr : Corr →ₗ[ℚ] (V →ₗ[ℚ] H) and push : Corr → (W →ₗ[ℚ] CH)
compatible with clX), the four statements:
  (1) Terminal receipt lift T_Xp : R →ₗ[ℚ] CH with clX ∘ T_Xp = R ∘ Rec⁻¹
  (2) Commuting cycle-class square R_alg : W →ₗ[ℚ] CH with clX ∘ R_alg = R ∘ clA
  (3) Target basis cycles Z : PSets M p → CH with ∀ S, clX (Z S) = R (clA (Y S))
  (4) Algebraic target correspondence Γ_R with clCorr Γ_R = R
are pairwise equivalent. -/
theorem four_way_hodge_equivalence
    {M p : ℕ}
    {W V Rsp H CH Corr : Type*}
    [AddCommGroup W] [Module ℚ W]
    [AddCommGroup V] [Module ℚ V]
    [AddCommGroup Rsp] [Module ℚ Rsp]
    [AddCommGroup H] [Module ℚ H]
    [AddCommGroup CH] [Module ℚ CH]
    (Rec : V ≃ₗ[ℚ] Rsp)
    (clA : W ≃ₗ[ℚ] V)
    (bW : Module.Basis (PSets M p) ℚ W)
    (Rmap : V →ₗ[ℚ] H)
    (clX : CH →ₗ[ℚ] H)
    (push : Corr → (W →ₗ[ℚ] CH))
    (clCorr : Corr → (V →ₗ[ℚ] H))
    (hcompat : ∀ Γ : Corr, clX.comp (push Γ) = (clCorr Γ).comp clA.toLinearMap)
    (hbuild : ∀ Z : PSets M p → CH,
      (∀ S, clX (Z S) = Rmap (clA (bW S))) → ∃ Γ : Corr, clCorr Γ = Rmap) :
    -- (1) ↔ (2)
    ((∃ T_Xp : Rsp →ₗ[ℚ] CH, clX.comp T_Xp = Rmap.comp Rec.symm.toLinearMap) ↔
     (∃ R_alg : W →ₗ[ℚ] CH, clX.comp R_alg = Rmap.comp clA.toLinearMap)) ∧
    -- (2) ↔ (3)
    ((∃ R_alg : W →ₗ[ℚ] CH, clX.comp R_alg = Rmap.comp clA.toLinearMap) ↔
     (∃ Z : PSets M p → CH, ∀ S, clX (Z S) = Rmap (clA (bW S)))) ∧
    -- (3) ↔ (4)
    ((∃ Z : PSets M p → CH, ∀ S, clX (Z S) = Rmap (clA (bW S))) ↔
     (∃ Γ : Corr, clCorr Γ = Rmap)) := by
  have h12 :
      (∃ T_Xp : Rsp →ₗ[ℚ] CH, clX.comp T_Xp = Rmap.comp Rec.symm.toLinearMap) ↔
      (∃ R_alg : W →ₗ[ℚ] CH, clX.comp R_alg = Rmap.comp clA.toLinearMap) := by
    constructor
    · rintro ⟨T_Xp, hT⟩
      refine ⟨T_Xp.comp (Rec.toLinearMap.comp clA.toLinearMap), ?_⟩
      ext w
      have h1 := LinearMap.congr_fun hT (Rec (clA w))
      simpa using h1
    · rintro ⟨R_alg, hR⟩
      refine ⟨R_alg.comp (clA.symm.toLinearMap.comp Rec.symm.toLinearMap), ?_⟩
      ext r
      have h1 := LinearMap.congr_fun hR (clA.symm (Rec.symm r))
      simpa using h1
  have h23 :
      (∃ R_alg : W →ₗ[ℚ] CH, clX.comp R_alg = Rmap.comp clA.toLinearMap) ↔
      (∃ Z : PSets M p → CH, ∀ S, clX (Z S) = Rmap (clA (bW S))) := by
    constructor
    · rintro ⟨R_alg, hR⟩
      exact ⟨fun S => R_alg (bW S), fun S => LinearMap.congr_fun hR (bW S)⟩
    · rintro ⟨Z, hZ⟩
      refine ⟨bW.constr ℚ Z, ?_⟩
      apply bW.ext
      intro S
      simp [hZ S]
  have h34 :
      (∃ Z : PSets M p → CH, ∀ S, clX (Z S) = Rmap (clA (bW S))) ↔
      (∃ Γ : Corr, clCorr Γ = Rmap) := by
    constructor
    · rintro ⟨Z, hZ⟩
      exact hbuild Z hZ
    · rintro ⟨Γ, hΓ⟩
      have h2 : ∃ R_alg : W →ₗ[ℚ] CH, clX.comp R_alg = Rmap.comp clA.toLinearMap := by
        refine ⟨push Γ, ?_⟩
        rw [hcompat Γ, hΓ]
      exact h23.mp h2
  exact ⟨h12, h23, h34⟩

/-- Exact cycle extraction corollary (§3.6):
given a commuting cycle-class square clX ∘ R_alg = R ∘ clA and section E with R ∘ E = id,
for every α ∈ H, Z_α := R_alg (clA⁻¹ (E α)) satisfies clX Z_α = α (hence clX is surjective). -/
theorem exact_cycle_extraction
    {W V H CH : Type*}
    [AddCommGroup W] [Module ℚ W]
    [AddCommGroup V] [Module ℚ V]
    [AddCommGroup H] [Module ℚ H]
    [AddCommGroup CH] [Module ℚ CH]
    (clA : W ≃ₗ[ℚ] V)
    (E : H →ₗ[ℚ] V) (Rmap : V →ₗ[ℚ] H) (hRE : Rmap.comp E = LinearMap.id)
    (clX : CH →ₗ[ℚ] H)
    (R_alg : W →ₗ[ℚ] CH) (hsq : clX.comp R_alg = Rmap.comp clA.toLinearMap) :
    (∀ α : H, clX (R_alg (clA.symm (E α))) = α) ∧ Function.Surjective clX := by
  have hex : ∀ α : H, clX (R_alg (clA.symm (E α))) = α := by
    intro α
    have h1 := LinearMap.congr_fun hsq (clA.symm (E α))
    have h2 := LinearMap.congr_fun hRE α
    simpa using h1.trans (by simpa using h2)
  exact ⟨hex, fun α => ⟨R_alg (clA.symm (E α)), hex α⟩⟩

/-! ## Section 8: Triune Codon & Minimal-Throat Prime-Spine Hodge Positivity -/

/-- Diagonal projector P_diag = (1/d) 1 1ᵀ on ℝ^d (Theorem hodge:thm:triune-throat (1)). -/
noncomputable def diagProj (d : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun _ _ => 1 / (d : ℝ)

/-- Orthogonal Triune splitting (Theorem hodge:thm:triune-throat (1)):
for d > 0, P_diag is idempotent, P_diag (I - P_diag) = 0, and every zero-sum vector
(including the Triune Codon equilibrium v₁ + v₂ + v₃ = 0) lies in ker(P_diag). -/
theorem triune_orthogonal_splitting {d : ℕ} (hd : 0 < d) :
    diagProj d * diagProj d = diagProj d ∧
    diagProj d * (1 - diagProj d) = 0 ∧
    ∀ v : Fin d → ℝ, (∑ i : Fin d, v i) = 0 → diagProj d *ᵥ v = 0 := by
  have hdne : (d : ℝ) ≠ 0 := by positivity
  have hidem : diagProj d * diagProj d = diagProj d := by
    ext i j
    simp only [diagProj, Matrix.mul_apply, Matrix.of_apply, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hdne]
  refine ⟨hidem, ?_, ?_⟩
  · rw [mul_sub, mul_one, hidem, sub_self]
  · intro v hv
    ext i
    simp only [diagProj, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
    rw [← Finset.mul_sum, hv, mul_zero]

/-- Triune Codon equilibrium vector coordinates from OneMillennium.Triune.sum_zero
satisfy the zero-sum condition in each spatial component. -/
theorem triune_codon_zero_sum_components (r₀ : ℝ) :
    (v1 r₀).1 + (v2 r₀).1 + (v3 r₀).1 = 0 ∧
    (v1 r₀).2.1 + (v2 r₀).2.1 + (v3 r₀).2.1 = 0 ∧
    (v1 r₀).2.2 + (v2 r₀).2.2 + (v3 r₀).2.2 = 0 := by
  have h := OneMillennium.Triune.sum_zero r₀
  unfold vadd at h
  simp only [Prod.mk.injEq] at h
  exact ⟨h.1, h.2.1, h.2.2⟩

/-- Prime-reciprocal subset abscissa x_S = ∑_{j ∈ S} 1 / p_j (Theorem hodge:thm:triune-throat (2)). -/
def primeRecipAbscissa {M : ℕ} (p : Fin M → ℕ) (S : Finset (Fin M)) : ℚ :=
  ∑ j ∈ S, (1 : ℚ) / (p j : ℚ)

/-- Pairwise distinctness of prime-reciprocal subset abscissas by unique prime factorization
(Theorem hodge:thm:triune-throat (2)): if p : Fin M → ℕ enumerates distinct primes,
then S ↦ ∑_{j ∈ S} 1/p_j is injective on Finset (Fin M). -/
theorem primeRecipAbscissa_injective {M : ℕ} (p : Fin M → ℕ)
    (hprime : ∀ j, Nat.Prime (p j)) (hinj : Function.Injective p) :
    Function.Injective (primeRecipAbscissa p) := by
  intro S T hST
  by_contra hne
  -- Without loss of generality, some index i₀ lies in the symmetric difference
  have hex : (∃ i₀ ∈ S, i₀ ∉ T) ∨ (∃ i₀ ∈ T, i₀ ∉ S) := by
    by_contra hall
    push_neg at hall
    apply hne
    exact Finset.Subset.antisymm hall.1 hall.2
  -- Helper: if i₀ ∈ A  B and ∑_{j ∈ A} 1/p_j = ∑_{j ∈ B} 1/p_j, contradiction mod p(i₀)
  have hcontra : ∀ A B : Finset (Fin M),
      primeRecipAbscissa p A = primeRecipAbscissa p B →
      ∀ i₀ ∈ A, i₀ ∉ B → False := by
    intro A B hAB i₀ hiA hiB
    set q := p i₀
    have hq : Nat.Prime q := hprime i₀
    set U : Finset (Fin M) := (A ∪ B).erase i₀
    set P : ℕ := ∏ j ∈ U, p j
    have hq_ndvd_P : ¬ (q ∣ P) := by
      intro hdvd
      rw [hq.prime.dvd_finset_prod_iff] at hdvd
      rcases hdvd with ⟨j, hjU, hqj⟩
      have hne_ji : j ≠ i₀ := Finset.ne_of_mem_erase hjU
      have heq : q = p j := ((Nat.prime_dvd_prime_iff_eq hq (hprime j)).mp hqj)
      exact hne_ji (hinj heq.symm)
    -- Multiply hAB by (q * P : ℚ): every term j ≠ i₀ is an integer multiple of q,
    -- while the i₀ term is P (not divisible by q)!
    have hmul := congr_arg (fun x : ℚ => ((q * P : ℕ) : ℚ) * x) hAB
    have hterm_ne : ∀ j ∈ U,
        ((q * P : ℕ) : ℚ) * ((1 : ℚ) / (p j : ℚ)) = ((q * (P / p j) : ℕ) : ℚ) := by
      intro j hjU
      have hdvd : p j ∣ P := Finset.dvd_prod_of_mem p hjU
      have hppos : (p j : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (hprime j).ne_zero
      have hP : (P : ℚ) = (p j : ℚ) * ((P / p j : ℕ) : ℚ) := by
        exact_mod_cast (Nat.mul_div_cancel' hdvd).symm
      push_cast
      rw [hP]
      field_simp [hppos]
    have hB_eq :
        ((q * P : ℕ) : ℚ) * primeRecipAbscissa p B =
          ((q * ∑ j ∈ B, (P / p j) : ℕ) : ℚ) := by
      unfold primeRecipAbscissa
      rw [Finset.mul_sum]
      have hsub : B ⊆ U := fun j hjB =>
        Finset.mem_erase.mpr ⟨fun h => hiB (h ▸ hjB), Finset.mem_union_right _ hjB⟩
      calc ∑ j ∈ B, ((q * P : ℕ) : ℚ) * (1 / (p j : ℚ))
          = ∑ j ∈ B, ((q * (P / p j) : ℕ) : ℚ) :=
            Finset.sum_congr rfl (fun j hj => hterm_ne j (hsub hj))
        _ = ((∑ j ∈ B, q * (P / p j) : ℕ) : ℚ) := by push_cast; rfl
        _ = ((q * ∑ j ∈ B, (P / p j) : ℕ) : ℚ) := by rw [← Finset.mul_sum]
    have hA_eq :
        ((q * P : ℕ) : ℚ) * primeRecipAbscissa p A =
          ((P + q * ∑ j ∈ A.erase i₀, (P / p j) : ℕ) : ℚ) := by
      unfold primeRecipAbscissa
      rw [← Finset.add_sum_erase A _ hiA, mul_add, Finset.mul_sum]
      have hqne : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
      have hfirst : ((q * P : ℕ) : ℚ) * (1 / (p i₀ : ℚ)) = (P : ℚ) := by
        change ((q * P : ℕ) : ℚ) * (1 / (q : ℚ)) = (P : ℚ)
        push_cast; field_simp [hqne]
      have hsub : A.erase i₀ ⊆ U := fun j hj =>
        Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase hj,
          Finset.mem_union_left _ (Finset.mem_of_mem_erase hj)⟩
      rw [hfirst]
      have hrest :
          ∑ j ∈ A.erase i₀, ((q * P : ℕ) : ℚ) * (1 / (p j : ℚ)) =
            ((q * ∑ j ∈ A.erase i₀, (P / p j) : ℕ) : ℚ) := by
        calc ∑ j ∈ A.erase i₀, ((q * P : ℕ) : ℚ) * (1 / (p j : ℚ))
            = ∑ j ∈ A.erase i₀, ((q * (P / p j) : ℕ) : ℚ) :=
              Finset.sum_congr rfl (fun j hj => hterm_ne j (hsub hj))
          _ = ((∑ j ∈ A.erase i₀, q * (P / p j) : ℕ) : ℚ) := by push_cast; rfl
          _ = ((q * ∑ j ∈ A.erase i₀, (P / p j) : ℕ) : ℚ) := by rw [← Finset.mul_sum]
      rw [hrest]
      push_cast; rfl
    dsimp only at hmul
    rw [hA_eq, hB_eq] at hmul
    have hnat : P + q * ∑ j ∈ A.erase i₀, (P / p j) = q * ∑ j ∈ B, (P / p j) :=
      Nat.cast_injective hmul
    have hdvdP : q ∣ P := by
      have h1 : q ∣ P + q * ∑ j ∈ A.erase i₀, (P / p j) := by
        rw [hnat]; exact dvd_mul_right q _
      exact (Nat.dvd_add_left (dvd_mul_right q _)).mp h1
    exact hq_ndvd_P hdvdP
  rcases hex with ⟨i₀, hiS, hiT⟩ | ⟨i₀, hiT, hiS⟩
  · exact hcontra S T hST i₀ hiS hiT
  · exact hcontra T S hST.symm i₀ hiT hiS

/-- Throat-curvature weighted Hodge energy H_{G,a}(α) = wᵀ G_d w
with w_S = α_S / ∏_{j ∈ S} √(ℓ_j² + a²) (Theorem hodge:thm:triune-throat (3),
eq. hg:eq:throat-hodge-floor). -/
noncomputable def throatHodgeEnergy {M p d : ℕ} (e : Fin d ≃ PSets M p)
    (ℓ : Fin M → ℝ) (a : ℝ) (α : Fin d → ℝ) : ℝ :=
  qf (primeGramMatrix d)
    (fun s => α s / ∏ j ∈ (e s).1, Real.sqrt (ℓ j ^ 2 + a ^ 2))

/-- Unconditional minimal-throat prime-spine Hodge spectral floor
(Theorem hodge:thm:triune-throat (3), eq. hg:eq:throat-hodge-floor):
  H_{G,a}(α) ≥ (6792337 / 1000000) / (L₀² + a²)^p · ‖α‖₂²
for ALL M, p, d, a > 0, and |ℓ_j| ≤ L₀, reusing
OneMillennium.GramFloorVerified.primeGramMatrix_floor_6792337 directly
with NO external G_d ⪰ c I assumption! -/
theorem throatHodgeEnergy_floor {M p d : ℕ} (e : Fin d ≃ PSets M p)
    (ℓ : Fin M → ℝ) {a L₀ : ℝ} (ha : 0 < a) (hℓ : ∀ j : Fin M, |ℓ j| ≤ L₀)
    (α : Fin d → ℝ) :
    ((6792337 / 1000000 : ℝ) / (L₀ ^ 2 + a ^ 2) ^ p) * ∑ s : Fin d, α s ^ 2 ≤
      throatHodgeEnergy e ℓ a α := by
  set w : Fin d → ℝ := fun s => α s / ∏ j ∈ (e s).1, Real.sqrt (ℓ j ^ 2 + a ^ 2)
  have hG : (6792337 / 1000000 : ℝ) * ∑ s : Fin d, w s ^ 2 ≤ qf (primeGramMatrix d) w :=
    primeGramMatrix_floor_6792337 d w
  have hw_lb : (1 / (L₀ ^ 2 + a ^ 2) ^ p) * ∑ s : Fin d, α s ^ 2 ≤ ∑ s : Fin d, w s ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun s _ => ?_)
    have hprod_sq :
        (∏ j ∈ (e s).1, Real.sqrt (ℓ j ^ 2 + a ^ 2)) ^ 2 =
          ∏ j ∈ (e s).1, (ℓ j ^ 2 + a ^ 2) := by
      rw [← Finset.prod_pow]
      refine Finset.prod_congr rfl (fun j _ => Real.sq_sqrt (by positivity))
    have hprod_pos : 0 < ∏ j ∈ (e s).1, (ℓ j ^ 2 + a ^ 2) :=
      Finset.prod_pos (fun j _ => by positivity)
    have hprod_le : ∏ j ∈ (e s).1, (ℓ j ^ 2 + a ^ 2) ≤ (L₀ ^ 2 + a ^ 2) ^ p := by
      calc ∏ j ∈ (e s).1, (ℓ j ^ 2 + a ^ 2)
          ≤ ∏ _j ∈ (e s).1, (L₀ ^ 2 + a ^ 2) := by
            refine Finset.prod_le_prod (fun j _ => by positivity) (fun j _ => ?_)
            have : ℓ j ^ 2 ≤ L₀ ^ 2 := by
              rw [← sq_abs (ℓ j)]
              exact pow_le_pow_left₀ (abs_nonneg _) (hℓ j) 2
            linarith
        _ = (L₀ ^ 2 + a ^ 2) ^ (e s).1.card := Finset.prod_const _
        _ = (L₀ ^ 2 + a ^ 2) ^ p := by rw [(e s).2]
    have hws : w s ^ 2 = α s ^ 2 / ∏ j ∈ (e s).1, (ℓ j ^ 2 + a ^ 2) := by
      dsimp [w]
      rw [div_pow, hprod_sq]
    rw [hws, one_div, inv_mul_eq_div]
    exact div_le_div_of_nonneg_left (sq_nonneg _) hprod_pos hprod_le
  have hcpos : (0 : ℝ) ≤ 6792337 / 1000000 := by norm_num
  calc ((6792337 / 1000000 : ℝ) / (L₀ ^ 2 + a ^ 2) ^ p) * ∑ s : Fin d, α s ^ 2
      = (6792337 / 1000000 : ℝ) * ((1 / (L₀ ^ 2 + a ^ 2) ^ p) * ∑ s : Fin d, α s ^ 2) := by
        ring
    _ ≤ (6792337 / 1000000 : ℝ) * ∑ s : Fin d, w s ^ 2 := mul_le_mul_of_nonneg_left hw_lb hcpos
    _ ≤ throatHodgeEnergy e ℓ a α := hG

/-- Strict throat-pinch stiffening of the Hodge spectral floor Δ_Hdg^(p)(a) as a ↓ 0
(Theorem hodge:thm:triune-throat (3)). -/
theorem throatHodgeFloor_strict_anti {p : ℕ} (hp : 1 ≤ p) (L₀ : ℝ) {a' a : ℝ}
    (ha' : 0 < a') (hlt : a' < a) :
    (6792337 / 1000000 : ℝ) / (L₀ ^ 2 + a ^ 2) ^ p <
      (6792337 / 1000000 : ℝ) / (L₀ ^ 2 + a' ^ 2) ^ p := by
  have h1 : 0 < L₀ ^ 2 + a' ^ 2 := by positivity
  have h2 : L₀ ^ 2 + a' ^ 2 < L₀ ^ 2 + a ^ 2 := by nlinarith
  have hpow : (L₀ ^ 2 + a' ^ 2) ^ p < (L₀ ^ 2 + a ^ 2) ^ p :=
    pow_lt_pow_left₀ h2 h1.le (by omega)
  exact div_lt_div_of_pos_left (by norm_num) (pow_pos h1 p) hpow

/-- Strict positivity of the throat L² Hodge norm for every nonzero α ≠ 0
(Theorem hodge:thm:triune-throat (3)). -/
theorem throatL2Norm_pos {M p d : ℕ} (e : Fin d ≃ PSets M p)
    (ℓ : Fin M → ℝ) {a : ℝ} (ha : 0 < a) (α : Fin d → ℝ) (hα : α ≠ 0) :
    0 < (∏ k : Fin M, (4 * Real.pi * (ℓ k ^ 2 + a ^ 2))) *
      ∑ s : Fin d, α s ^ 2 * ∏ j ∈ (e s).1, (4 * Real.pi * (ℓ j ^ 2 + a ^ 2))⁻¹ ^ 2 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hfront : 0 < ∏ k : Fin M, (4 * Real.pi * (ℓ k ^ 2 + a ^ 2)) :=
    Finset.prod_pos (fun k _ => by positivity)
  have hex : ∃ s₀ : Fin d, α s₀ ≠ 0 := by
    by_contra h; push_neg at h; exact hα (funext h)
  rcases hex with ⟨s₀, hs₀⟩
  have hsum : 0 < ∑ s : Fin d, α s ^ 2 * ∏ j ∈ (e s).1, (4 * Real.pi * (ℓ j ^ 2 + a ^ 2))⁻¹ ^ 2 := by
    refine Finset.sum_pos' (fun s _ => ?_) ⟨s₀, Finset.mem_univ _, ?_⟩
    · exact mul_nonneg (sq_nonneg _) (Finset.prod_nonneg (fun j _ => sq_nonneg _))
    · exact mul_pos (sq_pos_of_ne_zero hs₀)
        (Finset.prod_pos (fun j _ => sq_pos_of_ne_zero (inv_ne_zero (by positivity))))
  exact mul_pos hfront hsum

/-! ## Section 9: Conditional Hodge Bridge (Isolating Open Global Hypothesis) -/

/-- Conditional Hodge Conjecture bridge theorem:
combines ALL unconditionally verified Chapter 3 results
  - prime-2 native Hodge surjectivity on A_M = (ℙ¹)^M,
  - Hankel–Vandermonde self-reconstruction & prime-reciprocal abscissa injectivity,
  - four-way target-correspondence equivalence (Theorem §3.6),
  - exact cycle extraction corollary,
  - kernel-verified minimal-throat prime-spine Hodge spectral floor Δ_Hdg^(p)(a),
with the single explicitly isolated global algebraic-geometry open hypothesis:
  - hTargetAlgebraicCorrespondence: existence of an algebraic correspondence Γ_R
    on A_M × X whose cycle class equals the target Hodge correspondence Θ_R
    (equivalently, existence of target algebraic cycles Z_S ∈ CH^p(X)_ℚ realizing
    the basis classes β_S = R(y_S) on a general smooth projective complex variety X).
Under this hypothesis, the cycle-class map cl_X : CH^p(X)_ℚ → Hdg^p(X) is surjective. -/
theorem hodge_conditional_bridge
    {M p : ℕ}
    {W V Rsp H CH Corr : Type*}
    [AddCommGroup W] [Module ℚ W]
    [AddCommGroup V] [Module ℚ V]
    [AddCommGroup Rsp] [Module ℚ Rsp]
    [AddCommGroup H] [Module ℚ H]
    [AddCommGroup CH] [Module ℚ CH]
    (Rec : V ≃ₗ[ℚ] Rsp)
    (clA : W ≃ₗ[ℚ] V)
    (bW : Module.Basis (PSets M p) ℚ W)
    (E : H →ₗ[ℚ] V) (Rmap : V →ₗ[ℚ] H) (hRE : Rmap.comp E = LinearMap.id)
    (clX : CH →ₗ[ℚ] H)
    (push : Corr → (W →ₗ[ℚ] CH))
    (clCorr : Corr → (V →ₗ[ℚ] H))
    (hcompat : ∀ Γ : Corr, clX.comp (push Γ) = (clCorr Γ).comp clA.toLinearMap)
    (hbuild : ∀ Z : PSets M p → CH,
      (∀ S, clX (Z S) = Rmap (clA (bW S))) → ∃ Γ : Corr, clCorr Γ = Rmap)
    (hTargetAlgebraicCorrespondence : ∃ Γ : Corr, clCorr Γ = Rmap) :
    Function.Surjective clX := by
  have ⟨_, h23, h34⟩ :=
    four_way_hodge_equivalence Rec clA bW Rmap clX push clCorr hcompat hbuild
  have ⟨R_alg, hsq⟩ := h23.mpr (h34.mpr hTargetAlgebraicCorrespondence)
  exact (exact_cycle_extraction clA E Rmap hRE clX R_alg hsq).2

end OneMillennium.Hodge
