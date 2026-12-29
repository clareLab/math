module

public import B0188.ProP.LinearExtension

@[expose] public section

open B0176 B0183

noncomputable section

namespace B0188.IsQuotientContinuous

open LinearMap

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] {R : Type u} [CommRing R]

local notation "A" => completedGroupAlgebra G R

theorem id : IsQuotientContinuous (LinearMap.id : A →ₗ[R] A) :=
  fun U => ⟨U, fun _ _ e => e⟩

theorem mulLeft (x : A) : IsQuotientContinuous (LinearMap.mulLeft R x) := by
  intro U
  refine ⟨U, fun a b e => ?_⟩
  change quotientEvaluation R U (x * a) = quotientEvaluation R U (x * b)
  rw [map_mul, map_mul, e]

theorem mulRight (x : A) : IsQuotientContinuous (LinearMap.mulRight R x) := by
  intro U
  refine ⟨U, fun a b e => ?_⟩
  change quotientEvaluation R U (a * x) = quotientEvaluation R U (b * x)
  rw [map_mul, map_mul, e]

theorem comp {F H : A →ₗ[R] A} (hf : IsQuotientContinuous F) (hh : IsQuotientContinuous H) :
    IsQuotientContinuous (F.comp H) := by
  intro U
  obtain ⟨V, hv⟩ := hf U
  obtain ⟨W, hw⟩ := hh V
  exact ⟨W, fun a b e => hv (H a) (H b) (hw a b e)⟩

theorem add {F H : A →ₗ[R] A} (hf : IsQuotientContinuous F) (hh : IsQuotientContinuous H) :
    IsQuotientContinuous (F + H : A →ₗ[R] A) := by
  intro U
  obtain ⟨V, hv⟩ := hf U
  obtain ⟨W, hw⟩ := hh U
  refine ⟨V ⊓ W, fun a b e => ?_⟩
  have h1 : quotientEvaluation R U (F a) = quotientEvaluation R U (F b) :=
    hv a b (quotientEvaluation_eq_of_le inf_le_left e)
  have h2 : quotientEvaluation R U (H a) = quotientEvaluation R U (H b) :=
    hw a b (quotientEvaluation_eq_of_le inf_le_right e)
  simp only [Function.comp_apply, LinearMap.add_apply, map_add, h1, h2]

theorem sum {ι : Type*} (s : Finset ι) (D : ι → A →ₗ[R] A)
    (hd : ∀ i, IsQuotientContinuous (D i)) :
    IsQuotientContinuous (∑ i ∈ s, D i : A →ₗ[R] A) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact fun U => ⟨U, fun _ _ _ => rfl⟩
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact IsQuotientContinuous.add (hd i) ih

theorem ext {F H : A →ₗ[R] A} (hf : IsQuotientContinuous F) (hh : IsQuotientContinuous H)
    (he : ∀ g : G, F (groupElement R g) = H (groupElement R g)) : F = H := by
  apply LinearMap.ext
  intro x
  refine Subtype.ext (funext fun U => ?_)
  have e := linearMap_ext_groupElement ((quotientEvaluation R U).toLinearMap.comp F)
    ((quotientEvaluation R U).toLinearMap.comp H) (hf U) (hh U)
    (fun g => congrArg (quotientEvaluation R U) (he g))
  exact LinearMap.congr_fun e x

end B0188.IsQuotientContinuous
