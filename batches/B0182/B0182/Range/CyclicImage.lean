module

public import B0182.Range.PrimaryReduction
public import Mathlib.RingTheory.IntegralDomain

@[expose] public section

namespace B0182

open Finset MeasureTheory MeasurableSpace

variable {Γ : Type*} [AddCommGroup Γ]

theorem exists_generator_addChar [Finite Γ] (χ : AddChar Γ ℂ) :
    ∃ t : Γ, ∀ x : Γ, ∃ n : ℕ, χ (n • t) = χ x := by
  classical
  let f := χ.toMonoidHom.toHomUnits
  have : Finite f.range := (Set.finite_range f).to_subtype
  obtain ⟨g, hg⟩ := IsCyclic.exists_monoid_generator (α := MonoidHom.range f)
  obtain ⟨t, ht⟩ := g.property
  refine ⟨t.toAdd, fun x => ?_⟩
  obtain ⟨n, hn⟩ := hg ⟨f (Multiplicative.ofAdd x), Multiplicative.ofAdd x, rfl⟩
  have he : g.val ^ n = f (Multiplicative.ofAdd x) := congrArg Subtype.val hn
  rw [← ht, ← map_pow] at he
  exact ⟨n, congrArg Units.val he⟩

def characterKernel (H : AddSubgroup Γ) (χ : AddChar H ℂ) : AddSubgroup Γ where
  carrier := {x | ∃ h : H, h.val = x ∧ χ h = 1}
  zero_mem' := ⟨0, rfl, AddChar.map_zero_eq_one χ⟩
  add_mem' := by
    rintro _ _ ⟨x, rfl, hx⟩ ⟨y, rfl, hy⟩
    exact ⟨x + y, rfl, by rw [AddChar.map_add_eq_mul, hx, hy, mul_one]⟩
  neg_mem' := by
    rintro _ ⟨x, rfl, hx⟩
    have h := χ.map_add_eq_mul (-x) x
    rw [neg_add_cancel, AddChar.map_zero_eq_one, hx, mul_one] at h
    exact ⟨-x, rfl, h.symm⟩

theorem exists_nsmul_sub_quotient {p : ℕ} (H : AddSubgroup Γ) [Finite H]
    (he : H = (nsmulAddMonoidHom (α := Γ) p).range) (χ : AddChar H ℂ) :
    ∃ t : Γ ⧸ characterKernel H χ, ∀ x, ∃ n : ℕ, p • (x - n • t) = 0 := by
  let K := characterKernel H χ
  let q := QuotientAddGroup.mk' K
  obtain ⟨v, hv⟩ := exists_generator_addChar χ
  obtain ⟨t, ht⟩ := (show v.val ∈ (nsmulAddMonoidHom (α := Γ) p).range from he ▸ v.property)
  change p • t = v.val at ht
  refine ⟨q t, fun x => ?_⟩
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk'_surjective K x
  let u : H := ⟨p • y, by rw [he]; exact ⟨y, rfl⟩⟩
  obtain ⟨n, hn⟩ := hv u
  refine ⟨n, ?_⟩
  change p • (q y - n • q t) = 0
  rw [← map_nsmul, ← map_sub, ← map_nsmul]
  apply (QuotientAddGroup.eq_zero_iff _).2
  refine ⟨u - n • v, ?_, ?_⟩
  · rw [smul_sub, smul_comm p n, ht]
    rfl
  · have hne : χ u ≠ 0 := fun h => by
      have := AddChar.norm_apply χ u
      rw [h, norm_zero] at this
      exact zero_ne_one this
    rw [AddChar.map_sub_eq_div, hn, div_self hne]

variable {X : Type*} [MeasurableSpace X] [AddAction Γ X] [MeasurableConstVAdd Γ X]

theorem generateFrom_characterKernel (H : AddSubgroup Γ) [Fintype H] (μ : Measure X) :
    ∀ A : Set X, MeasurableSet A →
      MeasurableSet[generateFrom {s | ∃ χ : AddChar H ℂ, s ∈ invariantSets
        (characterKernel H χ) μ}] A := by
  classical
  intro A hA
  let G := {s | ∃ χ : AddChar H ℂ, s ∈ invariantSets (characterKernel H χ) μ}
  let f := A.indicator (fun _ => (1 : ℂ))
  have hf : Measurable f := measurable_const.indicator hA
  have hm (χ : AddChar H ℂ) : Measurable[generateFrom G] (isotypicProjection H χ f) := by
    intro U hU
    refine measurableSet_generateFrom ⟨χ, (measurable_isotypicProjection H χ hf) hU, ?_⟩
    rintro _ ⟨γ, rfl, hγ⟩
    refine Filter.Eventually.of_forall fun x => ?_
    simp only [Set.mem_preimage, isotypicProjection_vadd, hγ, one_mul]
  have h : Measurable[generateFrom G] f := by
    have e : f = fun x => ∑ χ : AddChar H ℂ, isotypicProjection H χ f x :=
      funext fun x => (sum_isotypicProjection H f x).symm
    rw [e]
    exact Finset.measurable_sum _ fun χ _ => hm χ
  have he : A = f ⁻¹' {1} := by
    ext x
    by_cases hx : x ∈ A <;> simp [f, hx]
  rw [he]
  exact h (measurableSet_singleton 1)

end B0182
