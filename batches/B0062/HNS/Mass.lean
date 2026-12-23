module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Weighted counting with almost measure-preserving partial injections

`mass μ P` is the total weight of the points satisfying `P`.  A `NearMP μ ε` is
a partial injection `φ` of a finite weighted set whose domain misses weight at
most `ε` and which changes weights by at most `ε` in total.  Two estimates:

* `NearMP.mass_le`: if `P ω → Q (φ ω)` on the domain, then
  `mass μ P ≤ mass μ Q + 2 ε`;
* `NearMP.mass_drift_le`: if a bounded quantity `G` never decreases along `φ`
  and increases by at least one on `R`, then `mass μ R ≤ (2 B + 1) ε`.
-/

@[expose] public section

namespace HNS

open Finset

variable {Ω : Type*} [Fintype Ω]

open Classical in
/-- The total weight of the points satisfying `P`. -/
noncomputable def mass (μ : Ω → ℝ) (P : Ω → Prop) : ℝ :=
  ∑ ω, if P ω then μ ω else 0

theorem mass_nonneg {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) (P : Ω → Prop) : 0 ≤ mass μ P := by
  classical
  unfold mass
  apply Finset.sum_nonneg
  intro ω _
  split_ifs
  · exact hμ ω
  · exact le_rfl

theorem mass_mono {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) {P Q : Ω → Prop}
    (h : ∀ ω, P ω → Q ω) : mass μ P ≤ mass μ Q := by
  classical
  unfold mass
  apply Finset.sum_le_sum
  intro ω _
  by_cases hP : P ω
  · rw [ite_eq_left hP, ite_eq_left (h ω hP)]
  · rw [ite_eq_right hP]
    split_ifs
    · exact hμ ω
    · exact le_rfl

theorem mass_le_add {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) {P Q R : Ω → Prop}
    (h : ∀ ω, P ω → Q ω ∨ R ω) : mass μ P ≤ mass μ Q + mass μ R := by
  classical
  unfold mass
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro ω _
  have h0 := hμ ω
  by_cases hP : P ω
  · rw [ite_eq_left hP]
    rcases h ω hP with hQ | hR
    · rw [ite_eq_left hQ]
      split_ifs <;> linarith
    · rw [ite_eq_left hR]
      split_ifs <;> linarith
  · rw [ite_eq_right hP]
    split_ifs <;> linarith

/-- Four pairwise exclusive predicates, each implying `Q`, have total mass at
most that of `Q`. -/
theorem mass_four_le {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) {P₀ P₁ P₂ P₃ Q : Ω → Prop}
    (h₀ : ∀ ω, P₀ ω → Q ω) (h₁ : ∀ ω, P₁ ω → Q ω) (h₂ : ∀ ω, P₂ ω → Q ω)
    (h₃ : ∀ ω, P₃ ω → Q ω)
    (h₀₁ : ∀ ω, P₀ ω → ¬ P₁ ω) (h₀₂ : ∀ ω, P₀ ω → ¬ P₂ ω) (h₀₃ : ∀ ω, P₀ ω → ¬ P₃ ω)
    (h₁₂ : ∀ ω, P₁ ω → ¬ P₂ ω) (h₁₃ : ∀ ω, P₁ ω → ¬ P₃ ω) (h₂₃ : ∀ ω, P₂ ω → ¬ P₃ ω) :
    mass μ P₀ + mass μ P₁ + mass μ P₂ + mass μ P₃ ≤ mass μ Q := by
  classical
  unfold mass
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro ω _
  have h0 := hμ ω
  by_cases p0 : P₀ ω
  · rw [ite_eq_left p0, ite_eq_right (h₀₁ ω p0), ite_eq_right (h₀₂ ω p0), ite_eq_right (h₀₃ ω p0), ite_eq_left (h₀ ω p0)]
    linarith
  · rw [ite_eq_right p0]
    by_cases p1 : P₁ ω
    · rw [ite_eq_left p1, ite_eq_right (h₁₂ ω p1), ite_eq_right (h₁₃ ω p1), ite_eq_left (h₁ ω p1)]
      linarith
    · rw [ite_eq_right p1]
      by_cases p2 : P₂ ω
      · rw [ite_eq_left p2, ite_eq_right (h₂₃ ω p2), ite_eq_left (h₂ ω p2)]
        linarith
      · rw [ite_eq_right p2]
        by_cases p3 : P₃ ω
        · rw [ite_eq_left p3, ite_eq_left (h₃ ω p3)]
          linarith
        · rw [ite_eq_right p3]
          split_ifs <;> linarith

/-- A partial injection that is defined off weight `ε` and changes weights by at
most `ε` in total. -/
structure NearMP (μ : Ω → ℝ) (ε : ℝ) where
  /-- the domain -/
  dom : Ω → Prop
  /-- the map -/
  φ : Ω → Ω
  inj : ∀ ω ω', dom ω → dom ω' → φ ω = φ ω' → ω = ω'
  off : mass μ (fun ω ↦ ¬ dom ω) ≤ ε
  var : mass (fun ω ↦ |μ (φ ω) - μ ω|) dom ≤ ε

namespace NearMP

variable {μ : Ω → ℝ} {ε : ℝ}

/-- Pushing a weighted sum over part of the domain forward along `φ`. -/
theorem sum_comp_le (T : NearMP μ ε) (hμ : ∀ ω, 0 ≤ μ ω) {P Q : Ω → Prop}
    (g : Ω → ℝ) (hg : ∀ ω, 0 ≤ g ω) (h : ∀ ω, T.dom ω → P ω → Q (T.φ ω)) :
    mass (fun ω ↦ μ (T.φ ω) * g (T.φ ω)) (fun ω ↦ T.dom ω ∧ P ω) ≤
      mass (fun ω ↦ μ ω * g ω) Q := by
  classical
  have e1 : mass (fun ω ↦ μ (T.φ ω) * g (T.φ ω)) (fun ω ↦ T.dom ω ∧ P ω) =
      ∑ ω ∈ univ.filter (fun ω ↦ T.dom ω ∧ P ω), μ (T.φ ω) * g (T.φ ω) := by
    unfold mass
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro ω _
    by_cases hc : T.dom ω ∧ P ω
    · rw [ite_eq_left hc, ite_eq_left hc]
    · rw [ite_eq_right hc, ite_eq_right hc]
  have e2 : mass (fun ω ↦ μ ω * g ω) Q = ∑ ω ∈ univ.filter Q, μ ω * g ω := by
    unfold mass
    rw [Finset.sum_filter]
  rw [e1, e2]
  have hinj : Set.InjOn T.φ (↑(univ.filter fun ω ↦ T.dom ω ∧ P ω) : Set Ω) := by
    intro ω hω ω' hω' heq
    have h1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hω)).2
    have h2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hω')).2
    exact T.inj ω ω' h1.1 h2.1 heq
  rw [← Finset.sum_image (f := fun ω ↦ μ ω * g ω) hinj]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro ω' hω'
    rw [Finset.mem_image] at hω'
    obtain ⟨ω, hω, rfl⟩ := hω'
    rw [Finset.mem_filter] at hω ⊢
    exact ⟨mem_univ _, h ω hω.2.1 hω.2.2⟩
  · intro ω _ _
    exact mul_nonneg (hμ ω) (hg ω)

/-- If `P ω → Q (φ ω)` on the domain, then `mass P ≤ mass Q + 2 ε`. -/
theorem mass_le (T : NearMP μ ε) (hμ : ∀ ω, 0 ≤ μ ω) {P Q : Ω → Prop}
    (h : ∀ ω, T.dom ω → P ω → Q (T.φ ω)) : mass μ P ≤ mass μ Q + 2 * ε := by
  classical
  have h1 : mass μ P ≤ mass μ (fun ω ↦ T.dom ω ∧ P ω) + mass μ (fun ω ↦ ¬ T.dom ω) := by
    apply mass_le_add hμ
    intro ω hP
    by_cases hd : T.dom ω
    · exact Or.inl ⟨hd, hP⟩
    · exact Or.inr hd
  have h2 : mass μ (fun ω ↦ T.dom ω ∧ P ω) ≤
      mass (fun ω ↦ μ (T.φ ω)) (fun ω ↦ T.dom ω ∧ P ω) +
        mass (fun ω ↦ |μ (T.φ ω) - μ ω|) T.dom := by
    unfold mass
    beta_reduce
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro ω _
    have habs := le_abs_self (μ ω - μ (T.φ ω))
    rw [abs_sub_comm] at habs
    have hnn := abs_nonneg (μ (T.φ ω) - μ ω)
    by_cases hd : T.dom ω
    · by_cases hP : P ω
      · rw [ite_eq_left ⟨hd, hP⟩, ite_eq_left ⟨hd, hP⟩, ite_eq_left hd]
        linarith
      · rw [ite_eq_right (fun hc ↦ hP hc.2), ite_eq_right (fun hc ↦ hP hc.2), ite_eq_left hd]
        linarith
    · rw [ite_eq_right (fun hc ↦ hd hc.1), ite_eq_right (fun hc ↦ hd hc.1), ite_eq_right hd]
      linarith
  have h3 := T.sum_comp_le hμ (P := P) (Q := Q) (fun _ ↦ 1) (fun _ ↦ zero_le_one) h
  simp only [mul_one] at h3
  have := T.off
  have := T.var
  linarith

/-- **Drift.**  Let `0 ≤ G ≤ B`, with `G` never decreasing along `φ` on the
domain and increasing by at least one on `R`.  Then `mass R ≤ (2 B + 1) ε`. -/
theorem mass_drift_le (T : NearMP μ ε) (hμ : ∀ ω, 0 ≤ μ ω) (G : Ω → ℝ) (B : ℝ)
    (hB : 0 ≤ B) (hG0 : ∀ ω, 0 ≤ G ω) (hGB : ∀ ω, G ω ≤ B)
    (hmono : ∀ ω, T.dom ω → G ω ≤ G (T.φ ω))
    {R : Ω → Prop} (hR : ∀ ω, T.dom ω → R ω → G ω + 1 ≤ G (T.φ ω)) :
    mass μ R ≤ (2 * B + 1) * ε := by
  classical
  have c2 := T.sum_comp_le hμ (P := fun _ ↦ True) (Q := fun _ ↦ True) G hG0
    (fun _ _ _ ↦ trivial)
  have c1 : mass (fun ω ↦ μ ω * G (T.φ ω)) T.dom ≤
      mass (fun ω ↦ μ (T.φ ω) * G (T.φ ω)) (fun ω ↦ T.dom ω ∧ True) +
        B * mass (fun ω ↦ |μ (T.φ ω) - μ ω|) T.dom := by
    unfold mass
    beta_reduce
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro ω _
    by_cases hd : T.dom ω
    · rw [ite_eq_left hd, ite_eq_left ⟨hd, trivial⟩, ite_eq_left hd]
      have habs := le_abs_self (μ ω - μ (T.φ ω))
      rw [abs_sub_comm] at habs
      have hnn := abs_nonneg (μ (T.φ ω) - μ ω)
      have hg0 := hG0 (T.φ ω)
      have hgB := hGB (T.φ ω)
      nlinarith [mul_nonneg (sub_nonneg.mpr habs) hg0, mul_nonneg hnn (sub_nonneg.mpr hgB)]
    · rw [ite_eq_right hd, ite_eq_right (fun hc ↦ hd hc.1), ite_eq_right hd]
      simp
  have c3 : mass (fun ω ↦ μ ω * G ω) (fun _ ↦ True) ≤
      mass (fun ω ↦ μ ω * G ω) T.dom + B * mass μ (fun ω ↦ ¬ T.dom ω) := by
    unfold mass
    beta_reduce
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro ω _
    rw [ite_eq_left trivial]
    by_cases hd : T.dom ω
    · rw [ite_eq_left hd, ite_eq_right (not_not.mpr hd)]
      simp
    · rw [ite_eq_right hd, ite_eq_left hd]
      nlinarith [mul_le_mul_of_nonneg_left (hGB ω) (hμ ω)]
  have c4 : mass μ (fun ω ↦ T.dom ω ∧ R ω) + mass (fun ω ↦ μ ω * G ω) T.dom ≤
      mass (fun ω ↦ μ ω * G (T.φ ω)) T.dom := by
    unfold mass
    beta_reduce
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro ω _
    have h0 := hμ ω
    by_cases hd : T.dom ω
    · rw [ite_eq_left hd, ite_eq_left hd]
      by_cases hr : R ω
      · rw [ite_eq_left ⟨hd, hr⟩]
        nlinarith [mul_le_mul_of_nonneg_left (hR ω hd hr) h0]
      · rw [ite_eq_right (fun hc ↦ hr hc.2)]
        nlinarith [mul_le_mul_of_nonneg_left (hmono ω hd) h0]
    · rw [ite_eq_right hd, ite_eq_right hd, ite_eq_right (fun hc ↦ hd hc.1)]
      simp
  have c5 : mass μ R ≤ mass μ (fun ω ↦ T.dom ω ∧ R ω) + mass μ (fun ω ↦ ¬ T.dom ω) := by
    apply mass_le_add hμ
    intro ω hr
    by_cases hd : T.dom ω
    · exact Or.inl ⟨hd, hr⟩
    · exact Or.inr hd
  have hoff := T.off
  have hvar := T.var
  have e1 : B * mass (fun ω ↦ |μ (T.φ ω) - μ ω|) T.dom ≤ B * ε :=
    mul_le_mul_of_nonneg_left hvar hB
  have e2 : B * mass μ (fun ω ↦ ¬ T.dom ω) ≤ B * ε :=
    mul_le_mul_of_nonneg_left hoff hB
  have hgoal : (2 * B + 1) * ε = 2 * (B * ε) + ε := by ring
  rw [hgoal]
  linarith

end NearMP

end HNS
