import Mathlib

/-!
# Triune Codon equilibrium (ONE ~ Millennium, Ch. 1, §"The Originating Triune Codon", eq. rh:eq:triune-vec)

The three equilateral displacement vectors in the affine plane X₃ = 1 ⊂ ℝ³ anchored at
Y₀ = (0,0,1)ᵀ:
  v₁ = r₀(1,0,0)ᵀ,  v₂ = r₀(-1/2, √3/2, 0)ᵀ,  v₃ = r₀(-1/2, -√3/2, 0)ᵀ.
The source states: ‖vᵢ‖ = r₀, v₁+v₂+v₃ = 0, vᵢ·vⱼ = -r₀²/2 for i ≠ j (angle 120°),
C₁ ∩ C₂ ∩ C₃ = {Y₀}, and Cᵢ ∩ Cⱼ = {Y₀, Y₀ - v_k}.

Vectors are plain coordinate triples (x, y, z) to keep the algebra transparent.
-/

open Real

namespace OneMillennium.Triune

/-- Points of ℝ³ as coordinate triples. -/
abbrev V3 := ℝ × ℝ × ℝ

def dot (a b : V3) : ℝ := a.1 * b.1 + a.2.1 * b.2.1 + a.2.2 * b.2.2
noncomputable def nrm (a : V3) : ℝ := Real.sqrt (dot a a)
def vadd (a b : V3) : V3 := (a.1 + b.1, a.2.1 + b.2.1, a.2.2 + b.2.2)
def vsub (a b : V3) : V3 := (a.1 - b.1, a.2.1 - b.2.1, a.2.2 - b.2.2)

/-- The State of Being Y₀ = (0,0,1)ᵀ. -/
def Y0 : V3 := (0, 0, 1)

noncomputable def v1 (r₀ : ℝ) : V3 := (r₀, 0, 0)
noncomputable def v2 (r₀ : ℝ) : V3 := (-r₀ / 2, r₀ * Real.sqrt 3 / 2, 0)
noncomputable def v3 (r₀ : ℝ) : V3 := (-r₀ / 2, -(r₀ * Real.sqrt 3 / 2), 0)

/-- The affine circle Cᵢ = {X : X₃ = 1, ‖X - Y₀ - vᵢ‖ = r₀}. -/
def OnCircle (r₀ : ℝ) (v X : V3) : Prop := X.2.2 = 1 ∧ nrm (vsub (vsub X Y0) v) = r₀

theorem sq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)

theorem norm_v1 {r₀ : ℝ} (h : 0 ≤ r₀) : nrm (v1 r₀) = r₀ := by
  simp only [nrm, dot, v1]; rw [show r₀ * r₀ + 0 * 0 + 0 * 0 = r₀ ^ 2 by ring]; exact Real.sqrt_sq h

theorem norm_v2 {r₀ : ℝ} (h : 0 ≤ r₀) : nrm (v2 r₀) = r₀ := by
  simp only [nrm, dot, v2]
  rw [show -r₀ / 2 * (-r₀ / 2) + r₀ * Real.sqrt 3 / 2 * (r₀ * Real.sqrt 3 / 2) + 0 * 0 = r₀ ^ 2 by
    nlinarith [sq3]]
  exact Real.sqrt_sq h

theorem norm_v3 {r₀ : ℝ} (h : 0 ≤ r₀) : nrm (v3 r₀) = r₀ := by
  simp only [nrm, dot, v3]
  rw [show -r₀ / 2 * (-r₀ / 2) + -(r₀ * Real.sqrt 3 / 2) * -(r₀ * Real.sqrt 3 / 2) + 0 * 0 = r₀ ^ 2 by
    nlinarith [sq3]]
  exact Real.sqrt_sq h

/-- Equilibrium: v₁ + v₂ + v₃ = 0. -/
theorem sum_zero (r₀ : ℝ) : vadd (vadd (v1 r₀) (v2 r₀)) (v3 r₀) = (0, 0, 0) := by
  simp [vadd, v1, v2, v3]; ring

theorem dot_v1_v2 (r₀ : ℝ) : dot (v1 r₀) (v2 r₀) = -(r₀ ^ 2) / 2 := by
  simp [dot, v1, v2]; ring

theorem dot_v1_v3 (r₀ : ℝ) : dot (v1 r₀) (v3 r₀) = -(r₀ ^ 2) / 2 := by
  simp [dot, v1, v3]; ring

theorem dot_v2_v3 (r₀ : ℝ) : dot (v2 r₀) (v3 r₀) = -(r₀ ^ 2) / 2 := by
  simp only [dot, v2, v3]
  nlinarith [sq3]

/-- The cosine of the angle between distinct codon vectors is -1/2, i.e. the angle is 120°. -/
theorem cos_angle {r₀ : ℝ} (h : 0 < r₀) :
    dot (v1 r₀) (v2 r₀) / (nrm (v1 r₀) * nrm (v2 r₀)) = -(1 / 2) ∧
    dot (v1 r₀) (v3 r₀) / (nrm (v1 r₀) * nrm (v3 r₀)) = -(1 / 2) ∧
    dot (v2 r₀) (v3 r₀) / (nrm (v2 r₀) * nrm (v3 r₀)) = -(1 / 2) := by
  rw [norm_v1 h.le, norm_v2 h.le, norm_v3 h.le, dot_v1_v2, dot_v1_v3, dot_v2_v3]
  have hr : r₀ ≠ 0 := ne_of_gt h
  refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> ring

/-- The pairwise angle is exactly 120° = 2π/3 (via arccos of the cosine). -/
theorem angle_120 {r₀ : ℝ} (h : 0 < r₀) :
    Real.arccos (dot (v1 r₀) (v2 r₀) / (nrm (v1 r₀) * nrm (v2 r₀))) = 2 * Real.pi / 3 := by
  rw [(cos_angle h).1]
  have hneg : Real.arccos (-(1 / 2)) = Real.pi - Real.arccos (1 / 2) := Real.arccos_neg _
  rw [hneg, ← Real.cos_pi_div_three,
    Real.arccos_cos (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
  ring

/-- Y₀ lies on every circle Cᵢ. -/
theorem Y0_on_C1 {r₀ : ℝ} (h : 0 ≤ r₀) : OnCircle r₀ (v1 r₀) Y0 := by
  refine ⟨rfl, ?_⟩
  have : vsub (vsub Y0 Y0) (v1 r₀) = (-r₀, 0, 0) := by simp [vsub, Y0, v1]
  rw [this]
  simp only [nrm, dot]; rw [show -r₀ * -r₀ + 0 * 0 + 0 * 0 = r₀ ^ 2 by ring]; exact Real.sqrt_sq h

theorem Y0_on_C2 {r₀ : ℝ} (h : 0 ≤ r₀) : OnCircle r₀ (v2 r₀) Y0 := by
  refine ⟨rfl, ?_⟩
  have e : nrm (vsub (vsub Y0 Y0) (v2 r₀)) = nrm (v2 r₀) := by
    simp [nrm, dot, vsub, Y0]
  rw [e, norm_v2 h]

theorem Y0_on_C3 {r₀ : ℝ} (h : 0 ≤ r₀) : OnCircle r₀ (v3 r₀) Y0 := by
  refine ⟨rfl, ?_⟩
  have e : nrm (vsub (vsub Y0 Y0) (v3 r₀)) = nrm (v3 r₀) := by
    simp [nrm, dot, vsub, Y0]
  rw [e, norm_v3 h]

/-- Squared norm on coordinate triples. -/
def nsq (a : V3) : ℝ := dot a a

theorem dot_self_nonneg (a : V3) : 0 ≤ dot a a := by
  unfold dot; nlinarith [sq_nonneg a.1, sq_nonneg a.2.1, sq_nonneg a.2.2]

theorem nsq_eq_sq_nrm (a : V3) : nsq a = nrm a ^ 2 := by
  unfold nsq nrm; rw [Real.sq_sqrt (dot_self_nonneg a)]

/-! ### Pairwise circle intersections, proved explicitly from the coordinates. -/

/-- C₁ ∩ C₂ = {Y₀, Y₀ - v₃}. -/
theorem inter_C1_C2 {r₀ : ℝ} (h : 0 < r₀) (X : V3) :
    (OnCircle r₀ (v1 r₀) X ∧ OnCircle r₀ (v2 r₀) X) ↔ (X = Y0 ∨ X = vsub Y0 (v3 r₀)) := by
  obtain ⟨x, y, z⟩ := X
  have hs := sq3
  constructor
  · rintro ⟨⟨hz, h1⟩, ⟨_, h2⟩⟩
    simp only at hz
    subst hz
    have h1' : nsq (vsub (vsub (x, y, 1) Y0) (v1 r₀)) = r₀ ^ 2 := by
      rw [nsq_eq_sq_nrm, h1]
    have h2' : nsq (vsub (vsub (x, y, 1) Y0) (v2 r₀)) = r₀ ^ 2 := by
      rw [nsq_eq_sq_nrm, h2]
    simp only [nsq, dot, vsub, Y0, v1, v2] at h1' h2'
    have e1 : x ^ 2 + y ^ 2 = 2 * r₀ * x := by nlinarith [h1']
    have e2 : x ^ 2 + y ^ 2 + r₀ * x - r₀ * Real.sqrt 3 * y = 0 := by nlinarith [h2', hs]
    have e3 : r₀ * (3 * x - Real.sqrt 3 * y) = 0 := by nlinarith [e1, e2]
    have e4 : 3 * x = Real.sqrt 3 * y := by
      rcases mul_eq_zero.mp e3 with h' | h'
      · exact absurd h' (ne_of_gt h)
      · linarith
    have e5 : y ^ 2 = 3 * x ^ 2 := by nlinarith [congrArg (fun t => t ^ 2) e4, hs]
    have e6 : x * (2 * x - r₀) = 0 := by nlinarith [e1, e5]
    rcases mul_eq_zero.mp e6 with hx | hx
    · left
      have hy : y = 0 := by rw [hx] at e5; nlinarith [sq_nonneg y]
      simp [Y0, hx, hy]
    · right
      have hx' : x = r₀ / 2 := by linarith
      have hy : y = r₀ * Real.sqrt 3 / 2 := by rw [hx'] at e4; nlinarith [hs]
      simp [vsub, Y0, v3, hx', hy]; ring
  · rintro (hX | hX)
    · rw [hX]; exact ⟨Y0_on_C1 h.le, Y0_on_C2 h.le⟩
    rw [hX]
    · constructor
      · refine ⟨by simp [vsub, Y0, v3], ?_⟩
        have hq : nsq (vsub (vsub (vsub Y0 (v3 r₀)) Y0) (v1 r₀)) = r₀ ^ 2 := by
          simp only [nsq, dot, vsub, Y0, v1, v3]; nlinarith [hs]
        show nrm _ = r₀
        unfold nrm
        rw [show dot _ _ = r₀ ^ 2 from hq]
        exact Real.sqrt_sq h.le
      · refine ⟨by simp [vsub, Y0, v3], ?_⟩
        have hq : nsq (vsub (vsub (vsub Y0 (v3 r₀)) Y0) (v2 r₀)) = r₀ ^ 2 := by
          simp only [nsq, dot, vsub, Y0, v2, v3]; nlinarith [hs]
        show nrm _ = r₀
        unfold nrm
        rw [show dot _ _ = r₀ ^ 2 from hq]
        exact Real.sqrt_sq h.le


/-- C₁ ∩ C₃ = {Y₀, Y₀ - v₂}. -/
theorem inter_C1_C3 {r₀ : ℝ} (h : 0 < r₀) (X : V3) :
    (OnCircle r₀ (v1 r₀) X ∧ OnCircle r₀ (v3 r₀) X) ↔ (X = Y0 ∨ X = vsub Y0 (v2 r₀)) := by
  obtain ⟨x, y, z⟩ := X
  have hs := sq3
  constructor
  · rintro ⟨⟨hz, h1⟩, ⟨_, h2⟩⟩
    simp only at hz
    subst hz
    have h1' : nsq (vsub (vsub (x, y, 1) Y0) (v1 r₀)) = r₀ ^ 2 := by
      rw [nsq_eq_sq_nrm, h1]
    have h2' : nsq (vsub (vsub (x, y, 1) Y0) (v3 r₀)) = r₀ ^ 2 := by
      rw [nsq_eq_sq_nrm, h2]
    simp only [nsq, dot, vsub, Y0, v1, v2, v3] at h1' h2'
    have e1 : x ^ 2 + y ^ 2 = 2 * r₀ * x := by nlinarith [h1']
    have e2 : x ^ 2 + y ^ 2 + r₀ * x + r₀ * Real.sqrt 3 * y = 0 := by nlinarith [h2', hs]
    have e3 : r₀ * (3 * x + Real.sqrt 3 * y) = 0 := by nlinarith [e1, e2]
    have e4 : 3 * x = -(Real.sqrt 3 * y) := by
      rcases mul_eq_zero.mp e3 with h' | h'
      · exact absurd h' (ne_of_gt h)
      · linarith
    have e5 : y ^ 2 = 3 * x ^ 2 := by nlinarith [congrArg (fun t => t ^ 2) e4, hs]
    have e6 : x * (2 * x - r₀) = 0 := by nlinarith [e1, e5]
    rcases mul_eq_zero.mp e6 with hx | hx
    · left
      have hy : y = 0 := by rw [hx] at e5; nlinarith [sq_nonneg y]
      simp [Y0, hx, hy]
    · right
      have hx' : x = r₀ / 2 := by linarith
      have hy : y = -(r₀ * Real.sqrt 3 / 2) := by rw [hx'] at e4; nlinarith [hs]
      simp [vsub, Y0, v2, hx', hy]; ring
  · rintro (hX | hX)
    · rw [hX]; exact ⟨Y0_on_C1 h.le, Y0_on_C3 h.le⟩
    rw [hX]
    constructor
    · refine ⟨by simp [vsub, Y0, v2], ?_⟩
      have hq : nsq (vsub (vsub (vsub Y0 (v2 r₀)) Y0) (v1 r₀)) = r₀ ^ 2 := by
        simp only [nsq, dot, vsub, Y0, v1, v2]; nlinarith [hs]
      show nrm _ = r₀
      unfold nrm
      rw [show dot _ _ = r₀ ^ 2 from hq]
      exact Real.sqrt_sq h.le
    · refine ⟨by simp [vsub, Y0, v2], ?_⟩
      have hq : nsq (vsub (vsub (vsub Y0 (v2 r₀)) Y0) (v3 r₀)) = r₀ ^ 2 := by
        simp only [nsq, dot, vsub, Y0, v2, v3]; nlinarith [hs]
      show nrm _ = r₀
      unfold nrm
      rw [show dot _ _ = r₀ ^ 2 from hq]
      exact Real.sqrt_sq h.le

/-- C₂ ∩ C₃ = {Y₀, Y₀ - v₁}. -/
theorem inter_C2_C3 {r₀ : ℝ} (h : 0 < r₀) (X : V3) :
    (OnCircle r₀ (v2 r₀) X ∧ OnCircle r₀ (v3 r₀) X) ↔ (X = Y0 ∨ X = vsub Y0 (v1 r₀)) := by
  obtain ⟨x, y, z⟩ := X
  have hs := sq3
  constructor
  · rintro ⟨⟨hz, h1⟩, ⟨_, h2⟩⟩
    simp only at hz
    subst hz
    have h1' : nsq (vsub (vsub (x, y, 1) Y0) (v2 r₀)) = r₀ ^ 2 := by
      rw [nsq_eq_sq_nrm, h1]
    have h2' : nsq (vsub (vsub (x, y, 1) Y0) (v3 r₀)) = r₀ ^ 2 := by
      rw [nsq_eq_sq_nrm, h2]
    simp only [nsq, dot, vsub, Y0, v1, v2, v3] at h1' h2'
    have e2 : x ^ 2 + y ^ 2 + r₀ * x - r₀ * Real.sqrt 3 * y = 0 := by nlinarith [h1', hs]
    have e3 : x ^ 2 + y ^ 2 + r₀ * x + r₀ * Real.sqrt 3 * y = 0 := by nlinarith [h2', hs]
    have hy : y = 0 := by
      have hyy : r₀ * (2 * Real.sqrt 3 * y) = 0 := by nlinarith [e2, e3]
      rcases mul_eq_zero.mp hyy with h' | h'
      · exact absurd h' (ne_of_gt h)
      · have h3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
        rcases mul_eq_zero.mp h' with h'' | h''
        · linarith
        · exact h''
    have e4 : x * (x + r₀) = 0 := by rw [hy] at e2; nlinarith [e2]
    rcases mul_eq_zero.mp e4 with hx | hx
    · left; simp [Y0, hx, hy]
    · right
      have hx' : x = -r₀ := by linarith
      simp [vsub, Y0, v1, hx', hy]
  · rintro (hX | hX)
    · rw [hX]; exact ⟨Y0_on_C2 h.le, Y0_on_C3 h.le⟩
    rw [hX]
    constructor
    · refine ⟨by simp [vsub, Y0, v1], ?_⟩
      have hq : nsq (vsub (vsub (vsub Y0 (v1 r₀)) Y0) (v2 r₀)) = r₀ ^ 2 := by
        simp only [nsq, dot, vsub, Y0, v1, v2]; nlinarith [hs]
      show nrm _ = r₀
      unfold nrm
      rw [show dot _ _ = r₀ ^ 2 from hq]
      exact Real.sqrt_sq h.le
    · refine ⟨by simp [vsub, Y0, v1], ?_⟩
      have hq : nsq (vsub (vsub (vsub Y0 (v1 r₀)) Y0) (v3 r₀)) = r₀ ^ 2 := by
        simp only [nsq, dot, vsub, Y0, v1, v3]; nlinarith [hs]
      show nrm _ = r₀
      unfold nrm
      rw [show dot _ _ = r₀ ^ 2 from hq]
      exact Real.sqrt_sq h.le

/-- The three affine circles meet in the unique common origin: C₁ ∩ C₂ ∩ C₃ = {Y₀}. -/
theorem triple_inter {r₀ : ℝ} (h : 0 < r₀) (X : V3) :
    (OnCircle r₀ (v1 r₀) X ∧ OnCircle r₀ (v2 r₀) X ∧ OnCircle r₀ (v3 r₀) X) ↔ X = Y0 := by
  have hs := sq3
  constructor
  · rintro ⟨h1, h2, h3⟩
    rcases (inter_C1_C2 h X).mp ⟨h1, h2⟩ with hX | hX
    · exact hX
    · exfalso
      rw [hX] at h3
      have hz : nrm (vsub (vsub (vsub Y0 (v3 r₀)) Y0) (v3 r₀)) = r₀ := h3.2
      have hq : nsq (vsub (vsub (vsub Y0 (v3 r₀)) Y0) (v3 r₀)) = 4 * r₀ ^ 2 := by
        simp only [nsq, dot, vsub, Y0, v3]; nlinarith [hs]
      rw [nsq_eq_sq_nrm, hz] at hq
      nlinarith
  · rintro rfl
    exact ⟨Y0_on_C1 h.le, Y0_on_C2 h.le, Y0_on_C3 h.le⟩

/-- The pairwise fusion points are distinct from Y₀ (so each pair meets in exactly two points). -/
theorem fusion_points_distinct {r₀ : ℝ} (h : 0 < r₀) :
    vsub Y0 (v1 r₀) ≠ Y0 ∧ vsub Y0 (v2 r₀) ≠ Y0 ∧ vsub Y0 (v3 r₀) ≠ Y0 := by
  refine ⟨?_, ?_, ?_⟩
  · intro e; have := congrArg Prod.fst e; simp [vsub, Y0, v1] at this; linarith
  · intro e; have := congrArg Prod.fst e; simp [vsub, Y0, v2] at this; linarith
  · intro e; have := congrArg Prod.fst e; simp [vsub, Y0, v3] at this; linarith

end OneMillennium.Triune
