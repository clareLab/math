module

public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

@[expose] public section

namespace B0128

variable {I E : Type*} [Fintype I] [NormedAddCommGroup E] [NormedSpace ℝ E]

def conicCombinations (A : I → E) : Set E :=
  {x | ∃ c : I → ℝ, (∀ i, 0 ≤ c i) ∧ ∑ i, c i • A i = x}

theorem exists_linearIndependent_support (A : I → E) :
    ∀ (s : Finset I) (c : I → ℝ), (∀ i, 0 ≤ c i) → (∀ i ∉ s, c i = 0) →
      ∃ t : Finset I, LinearIndependent ℝ (fun i : t => A i) ∧ ∃ c' : I → ℝ,
        (∀ i, 0 ≤ c' i) ∧ (∀ i ∉ t, c' i = 0) ∧ ∑ i, c' i • A i = ∑ i, c i • A i := by
  classical
  intro s
  induction s using Finset.strongInduction with
  | H s ih =>
  intro c hc hs
  by_cases hind : LinearIndependent ℝ (fun i : s => A i)
  · exact ⟨s, hind, c, hc, hs, rfl⟩
  obtain ⟨f, g, hfg, i₁, hi₁⟩ := Fintype.not_linearIndependent_iffₛ.1 hind
  let γ₀ : I → ℝ := fun i => if h : i ∈ s then f ⟨i, h⟩ - g ⟨i, h⟩ else 0
  have hγs : ∀ i ∉ s, γ₀ i = 0 := fun i hi => dite_eq_right hi
  have hγsum : ∑ i, γ₀ i • A i = 0 := by
    have h1 : ∑ i, γ₀ i • A i = ∑ i ∈ s, γ₀ i • A i :=
      (Finset.sum_subset (Finset.subset_univ s) fun i _ hi => by rw [hγs i hi, zero_smul]).symm
    rw [h1, ← Finset.sum_coe_sort s]
    have h2 : ∀ i : s, γ₀ i • A i = f i • A i - g i • A i := fun i => by
      simp only [γ₀, dite_eq_left i.2, Subtype.coe_eta, sub_smul]
    rw [Finset.sum_congr rfl fun i _ => h2 i, Finset.sum_sub_distrib, hfg, sub_self]
  have hγne : γ₀ i₁ ≠ 0 := by
    simp only [γ₀, dite_eq_left i₁.2, Subtype.coe_eta]
    exact sub_ne_zero.2 hi₁
  obtain ⟨γ, hγs', hγsum', i₂, hpos⟩ : ∃ γ : I → ℝ, (∀ i ∉ s, γ i = 0) ∧
      ∑ i, γ i • A i = 0 ∧ ∃ i, 0 < γ i := by
    rcases lt_or_gt_of_ne hγne with hneg | hpos
    · refine ⟨fun i => -γ₀ i, fun i hi => by simp only [hγs i hi, neg_zero], ?_, i₁,
        neg_pos.2 hneg⟩
      simp only [neg_smul, Finset.sum_neg_distrib, hγsum, neg_zero]
    · exact ⟨γ₀, hγs, hγsum, i₁, hpos⟩
  have hmemP : ∀ i, 0 < γ i → i ∈ s.filter fun i => 0 < γ i := fun i hi => by
    refine Finset.mem_filter.2 ⟨?_, hi⟩
    by_contra h
    rw [hγs' i h] at hi
    exact lt_irrefl _ hi
  obtain ⟨i₀, hi₀P, hmin⟩ := (s.filter fun i => 0 < γ i).exists_min_image
    (fun i => c i / γ i) ⟨i₂, hmemP i₂ hpos⟩
  have hi₀s : i₀ ∈ s := (Finset.mem_filter.1 hi₀P).1
  have hγ₀ : 0 < γ i₀ := (Finset.mem_filter.1 hi₀P).2
  set τ := c i₀ / γ i₀ with hτdef
  have hτ : 0 ≤ τ := div_nonneg (hc _) hγ₀.le
  let c' : I → ℝ := fun i => c i - τ * γ i
  have hc' : ∀ i, 0 ≤ c' i := by
    intro i
    by_cases hgi : 0 < γ i
    · have h := hmin i (hmemP i hgi)
      rw [le_div_iff₀ hgi] at h
      show 0 ≤ c i - τ * γ i
      linarith
    · push Not at hgi
      have := hc i
      show 0 ≤ c i - τ * γ i
      nlinarith
  have hc'0 : c' i₀ = 0 := by
    show c i₀ - c i₀ / γ i₀ * γ i₀ = 0
    rw [div_mul_cancel₀ _ hγ₀.ne', sub_self]
  have hsupp : ∀ i ∉ s.erase i₀, c' i = 0 := by
    intro i hi
    by_cases h : i = i₀
    · rw [h]
      exact hc'0
    · have hs' : i ∉ s := fun h' => hi (Finset.mem_erase.2 ⟨h, h'⟩)
      show c i - τ * γ i = 0
      rw [hs i hs', hγs' i hs', mul_zero, sub_zero]
  have hsum : ∑ i, c' i • A i = ∑ i, c i • A i := by
    simp only [c', sub_smul, Finset.sum_sub_distrib, mul_smul, ← Finset.smul_sum, hγsum',
      smul_zero, sub_zero]
  obtain ⟨t, ht, c'', h1, h2, h3⟩ := ih (s.erase i₀) (Finset.erase_ssubset hi₀s) c' hc' hsupp
  exact ⟨t, ht, c'', h1, h2, h3.trans hsum⟩

theorem isClosed_nonneg_combinations {J : Type*} [Fintype J] (B : J → E)
    (hB : LinearIndependent ℝ B) :
    IsClosed {x | ∃ c : J → ℝ, (∀ j, 0 ≤ c j) ∧ ∑ j, c j • B j = x} := by
  have hf : Topology.IsClosedEmbedding (Fintype.linearCombination ℝ B) :=
    LinearMap.isClosedEmbedding_of_injective
      (LinearMap.ker_eq_bot.2 hB.fintypeLinearCombination_injective)
  have hnonneg : IsClosed {c : J → ℝ | ∀ j, 0 ≤ c j} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun j => isClosed_le continuous_const (continuous_apply j)
  have heq : {x | ∃ c : J → ℝ, (∀ j, 0 ≤ c j) ∧ ∑ j, c j • B j = x} =
      Fintype.linearCombination ℝ B '' {c | ∀ j, 0 ≤ c j} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_image, Fintype.linearCombination_apply]
  rw [heq]
  exact hf.isClosedMap _ hnonneg

theorem isClosed_conicCombinations (A : I → E) : IsClosed (conicCombinations A) := by
  classical
  have heq : conicCombinations A = ⋃ t : {t : Finset I // LinearIndependent ℝ (fun i : t => A i)},
      {x | ∃ c : t.1 → ℝ, (∀ j, 0 ≤ c j) ∧ ∑ j, c j • A j = x} := by
    ext x
    constructor
    · rintro ⟨c, hc, rfl⟩
      obtain ⟨t, ht, c', hc', hsupp, hsum⟩ := exists_linearIndependent_support A Finset.univ c hc
        fun i hi => absurd (Finset.mem_univ i) hi
      refine Set.mem_iUnion.2 ⟨⟨t, ht⟩, fun j => c' j, fun j => hc' j, ?_⟩
      rw [← hsum, Finset.sum_coe_sort t (fun i => c' i • A i)]
      exact Finset.sum_subset (Finset.subset_univ t) fun i _ hi => by rw [hsupp i hi, zero_smul]
    · intro hx
      obtain ⟨⟨t, ht⟩, c, hc, rfl⟩ := Set.mem_iUnion.1 hx
      refine ⟨fun i => if h : i ∈ t then c ⟨i, h⟩ else 0, fun i => ?_, ?_⟩
      · beta_reduce
        by_cases h : i ∈ t
        · rw [dite_eq_left h]
          exact hc _
        · rw [dite_eq_right h]
      · rw [← Finset.sum_subset (Finset.subset_univ t) fun i _ hi => by
          beta_reduce; rw [dite_eq_right hi, zero_smul],
          ← Finset.sum_coe_sort t]
        refine Finset.sum_congr rfl fun j _ => ?_
        beta_reduce
        rw [dite_eq_left j.2]
  rw [heq]
  exact isClosed_iUnion_of_finite fun t => isClosed_nonneg_combinations _ t.2

theorem exists_dual_of_notMem_conicCombinations (A : I → E) {x : E}
    (hx : x ∉ conicCombinations A) :
    ∃ f : StrongDual ℝ E, (∀ i, 0 ≤ f (A i)) ∧ f x < 0 := by
  classical
  have hconv : Convex ℝ (conicCombinations A) := by
    rintro y ⟨c, hc, rfl⟩ z ⟨d, hd, rfl⟩ a b ha hb _
    refine ⟨fun i => a * c i + b * d i, fun i => ?_, ?_⟩
    · have h1 := hc i
      have h2 := hd i
      positivity
    · simp only [add_smul, mul_smul, Finset.sum_add_distrib, Finset.smul_sum]
  obtain ⟨f, u, hfu, hux⟩ :=
    geometric_hahn_banach_closed_point hconv (isClosed_conicCombinations A) hx
  have h0 : (0 : ℝ) < u := by
    have h := hfu 0 ⟨0, fun _ => le_rfl, by simp⟩
    rwa [map_zero] at h
  refine ⟨-f, fun i => ?_, ?_⟩
  · by_contra hneg
    push Not at hneg
    have hpos : 0 < f (A i) := by
      rw [neg_apply] at hneg
      linarith
    set t := u / f (A i) + 1 with htdef
    have ht0 : 0 ≤ t := by
      have := div_pos h0 hpos
      linarith
    have hmem : t • A i ∈ conicCombinations A := by
      refine ⟨fun j => if j = i then t else 0, fun j => ?_, ?_⟩
      · beta_reduce
        split_ifs
        · exact ht0
        · exact le_rfl
      · simp only [ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have h := hfu _ hmem
    rw [map_smul, smul_eq_mul] at h
    have h2 : t * f (A i) = u + f (A i) := by
      rw [htdef, add_mul, div_mul_cancel₀ _ hpos.ne', one_mul]
    linarith
  · rw [neg_apply]
    linarith

end B0128
