module

public import B0187.Groups.IsometricEmbedding
public import B0187.Groups.ProjectiveDistance
public import B0187.Groups.Simplicity
public import Mathlib.Algebra.Group.Shrink
public import Mathlib.Basic.Countable.Small

@[expose] public section

namespace B0187

noncomputable section

open Statements
open B0062.Statements (EL HasPropertyT)

variable {G H k R : Type*} [Group G] [Group H] [Field k] [Ring R]

theorem isRankMetric_comap {d : H → H → ℝ} (hd : IsRankMetric k H d)
    (f : G →* H) (hf : Function.Injective f) :
    IsRankMetric k G (fun x y => d (f x) (f y)) := by
  obtain ⟨hp, ω, n, θ, hn, h1, hm, ht⟩ := hd
  refine ⟨fun g h hgh => hp _ _ (hf.ne hgh), ω, n, θ ∘ f, hn, fun i => ?_,
    fun g h => ?_, fun g h => ht (f g) (f h)⟩
  · simp [h1]
  · simpa only [Function.comp_apply, map_mul] using hm (f g) (f h)

theorem countable_projectiveElementaryGroup (hg : IsGeneratedAsRing 2 R) :
    Countable (ProjectiveElementaryGroup R) := by
  have := countable_of_isGeneratedAsRing hg
  have : Countable (Matrix (Fin 5) (Fin 5) R) :=
    inferInstanceAs (Countable (Fin 5 → Fin 5 → R))
  have : Countable (GL (Fin 5) R) := Units.val_injective.countable
  have : Countable (ElementaryGroup 5 R) := inferInstance
  exact Function.Surjective.countable (QuotientGroup.mk'_surjective _)

theorem exists_small_quotient [Infinite R] [IsSimpleGroup (ProjectiveElementaryGroup R)]
    (hg : IsGeneratedAsRing 2 R)
    (d : G → G → ℝ) (e : ProjectiveElementaryGroup R → ProjectiveElementaryGroup R → ℝ)
    (ι : G →* ProjectiveElementaryGroup R) (he : IsRankMetric k _ e) (hi : Function.Injective ι)
    (hb : ∀ g h, 8 / 25 * d g h ≤ e (ι g) (ι h) ∧ e (ι g) (ι h) ≤ 2 / 5 * d g h) :
    ∃ (S : Type) (_ : Group S) (e : S → S → ℝ) (ι : G →* S),
      Infinite S ∧ IsSimpleGroup S ∧ Group.FG S ∧ HasPropertyT S ∧
      (∃ π : EL 5 (FreeAlgebra ℤ (Fin 4)) →* S, Function.Surjective π) ∧
      (∃ π : EL 5 (FreeAlgebra ℤ (Fin 2)) →* S, Function.Surjective π) ∧
      IsRankMetric k S e ∧ Function.Injective ι ∧
      ∀ g h, 8 / 25 * d g h ≤ e (ι g) (ι h) ∧ e (ι g) (ι h) ≤ 2 / 5 * d g h := by
  let P := ProjectiveElementaryGroup R
  have : Countable P := countable_projectiveElementaryGroup hg
  have : Infinite P := infinite_projectiveElementaryGroup
  let S := Shrink.{0} P
  let f : S ≃* P := Shrink.mulEquiv
  let π := f.symm.toMonoidHom.comp (projectiveMap R)
  have hπ : Function.Surjective π := f.symm.surjective.comp (QuotientGroup.mk'_surjective _)
  obtain ⟨hfg, ht, h₄, h₂⟩ := elementaryGroup_quotient_properties hg π hπ
  refine ⟨S, inferInstance, fun x y => e (f x) (f y), f.symm.toMonoidHom.comp ι,
    Infinite.of_injective f.symm f.symm.injective, f.isSimpleGroup, hfg, ht, h₄, h₂,
    isRankMetric_comap he f.toMonoidHom f.injective, f.symm.injective.comp hi, ?_⟩
  intro g h
  simpa using hb g h

end

end B0187
