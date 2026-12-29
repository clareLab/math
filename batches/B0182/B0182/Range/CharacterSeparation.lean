module

public import B0182.Range.CompactCorrelation
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Topology.UrysohnsLemma
public import Mathlib.MeasureTheory.Measure.Haar.Basic

@[expose] public section

namespace B0182

open Finset MeasureTheory TopologicalSpace
open scoped BigOperators ComplexConjugate

theorem exists_norm_le_pow_eq_one (p : ℕ) [NeZero p] :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z : ℂ, z ^ p = 1 → ‖z - 1‖ ≤ δ → z = 1 := by
  let S := (Polynomial.nthRootsFinset p (1 : ℂ)).erase 1
  have hn : (1 : ℂ) ∈ (↑S : Set ℂ)ᶜ := notMem_erase _ _
  obtain ⟨ε, he, h⟩ := Metric.mem_nhds_iff.mp
    (S.finite_toSet.isClosed.isOpen_compl.mem_nhds hn)
  refine ⟨ε / 2, half_pos he, fun z hz hδ => ?_⟩
  by_contra hne
  have hm : z ∈ Metric.ball (1 : ℂ) ε := by
    rw [Metric.mem_ball, dist_eq_norm]
    exact hδ.trans_lt (half_lt_self he)
  exact h hm (mem_erase.mpr ⟨hne, (Polynomial.mem_nthRootsFinset (NeZero.pos p) 1).2 hz⟩)

variable {A : Type*} [AddCommGroup A]

theorem isotypicProjection_sub_vadd (H : AddSubgroup A) [Fintype H] (ψ : AddChar H ℂ)
    (g : A → ℂ) (u x : A) :
    isotypicProjection H ψ (fun y => g (u + y) - g y) x =
      isotypicProjection H ψ g (u + x) - isotypicProjection H ψ g x := by
  unfold isotypicProjection
  rw [← expect_sub_distrib]
  refine expect_congr rfl fun h _ => ?_
  change _ * (g (u + ((h : A) + x)) - _) = _ * g ((h : A) + (u + x)) - _
  rw [add_left_comm u, mul_sub]

variable [TopologicalSpace A] [CompactSpace A] [IsTopologicalAddGroup A]

theorem exists_open_isotypicProjection_eq_one {p : ℕ} [NeZero p] (hp : ∀ a : A, p • a = 0)
    {g : A → ℂ} (hg : Continuous g) {b : ℝ} (hb : 0 < b) :
    ∃ U : Set A, IsOpen U ∧ 0 ∈ U ∧ ∀ H : AddSubgroup A, ∀ [Fintype H],
      ∀ (ψ : AddChar H ℂ) (x : A), b ≤ ‖isotypicProjection H ψ g x‖ →
        ∀ u : H, (u : A) ∈ U → ψ u = 1 := by
  obtain ⟨δ, hd, he⟩ := exists_norm_le_pow_eq_one p
  obtain ⟨U, ho, hz, hU⟩ := exists_open_uniform_bound
    (f := fun v : A × A => g (v.1 + v.2) - g v.2) (by fun_prop)
    (fun x => by simp) (mul_pos hd hb)
  refine ⟨U, ho, hz, ?_⟩
  intro H _ ψ x hx u hu
  refine he _ ?_ ?_
  · rw [← AddChar.map_nsmul_eq_pow, show p • u = (0 : H) from Subtype.ext (hp u),
      AddChar.map_zero_eq_one]
  · have h := norm_isotypicProjection_le H ψ (g := fun y => g ((u : A) + y) - g y)
      (hU _ hu) x
    rw [isotypicProjection_sub_vadd, ← vadd_eq_add, isotypicProjection_vadd, ← sub_one_mul,
      norm_mul] at h
    exact le_of_mul_le_mul_right ((mul_le_mul_of_nonneg_left hx (norm_nonneg _)).trans h) hb

variable [T2Space A]

theorem exists_isotypicProjection_ne_one {a : A} (ha : a ≠ 0) :
    ∃ g : A → ℂ, Continuous g ∧ ∃ s : Finset A, ∃ b : ℝ, 0 < b ∧
      ∀ H : AddSubgroup A, ∀ [Fintype H], (↑s : Set A) ⊆ H → ∀ haH : a ∈ H,
        ∃ (ψ : AddChar H ℂ) (x : A), ψ ⟨a, haH⟩ ≠ 1 ∧ b ≤ ‖isotypicProjection H ψ g x‖ := by
  let : MeasurableSpace A := borel A
  have : BorelSpace A := ⟨rfl⟩
  let μ : Measure A := Measure.addHaarMeasure (⊤ : PositiveCompacts A)
  have : IsProbabilityMeasure μ := by
    constructor
    have := Measure.addHaarMeasure_self (K₀ := (⊤ : PositiveCompacts A))
    rwa [PositiveCompacts.coe_top] at this
  obtain ⟨f, hf, hf', -⟩ := exists_continuous_zero_one_of_isClosed isClosed_singleton
    isClosed_singleton (Set.disjoint_singleton.mpr ha)
  let g : A → ℂ := fun x => (f (a + x) : ℂ) - f x
  have hg : Continuous g := by unfold g; fun_prop
  have h0 : g 0 ≠ 0 := by
    have e : f a = 0 := hf (Set.mem_singleton _)
    have e' : f 0 = 1 := hf' (Set.mem_singleton _)
    simp [g, e, e']
  obtain ⟨M, hM⟩ := isCompact_univ.bddAbove_image hg.norm.continuousOn
  have hm : ∀ x, ‖g x‖ ≤ M := fun x => hM (Set.mem_image_of_mem _ (Set.mem_univ x))
  let e := ∫ x, ‖g x‖ ^ 2 ∂μ
  have he : 0 < e := by
    refine integral_pos_of_integrable_nonneg_ne_zero (hg.norm.pow 2)
      (integrable_of_bound (hg.measurable.norm.pow_const 2) (C := M ^ 2) ?_)
      (fun x => sq_nonneg _) (x := 0) (pow_ne_zero _ (norm_ne_zero_iff.mpr h0))
    intro x
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hm x) 2
  obtain ⟨s, d, hd, hs⟩ := exists_pos_le_expect_correlation hg he
  let b := Real.sqrt (d / e / 2)
  have hb : 0 < b := Real.sqrt_pos.2 (by positivity)
  refine ⟨g, hg, s, b, hb, ?_⟩
  intro H _ hH haH
  obtain ⟨ψ, hψ⟩ := exists_le_integral_norm_sq_isotypicProjection (μ := μ) H hg.measurable hm
  have hl : d / e ≤ ∫ x, ‖isotypicProjection H ψ g x‖ ^ 2 ∂μ := by
    rw [div_le_iff₀ he, mul_comm]
    exact (hs H hH).trans hψ
  have hx : ∃ x, b ≤ ‖isotypicProjection H ψ g x‖ := by
    by_contra! h
    have hu := integral_mono_of_nonneg (μ := μ) (ae_of_all _ fun x =>
      sq_nonneg ‖isotypicProjection H ψ g x‖) (integrable_const (b ^ 2))
      (ae_of_all _ fun x => pow_le_pow_left₀ (norm_nonneg _) (h x).le 2)
    have hsq : b ^ 2 = d / e / 2 := Real.sq_sqrt (by positivity)
    rw [integral_const, probReal_univ, one_smul, hsq] at hu
    exact (half_lt_self (div_pos hd he)).not_ge (hl.trans hu)
  obtain ⟨x, hx⟩ := hx
  refine ⟨ψ, x, fun h => ?_, hx⟩
  have ht := isotypicProjection_sub_vadd H ψ (fun y => (f y : ℂ)) a x
  have hv := isotypicProjection_vadd H ψ (fun y => (f y : ℂ)) ⟨a, haH⟩ x
  rw [h, one_mul] at hv
  change isotypicProjection H ψ (fun y => (f y : ℂ)) (a + x) = _ at hv
  rw [hv, sub_self] at ht
  change isotypicProjection H ψ g x = 0 at ht
  rw [ht, norm_zero] at hx
  exact hb.not_ge hx

end B0182
