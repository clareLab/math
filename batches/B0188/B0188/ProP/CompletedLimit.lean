module

public import B0188.ProP.LinearLimit
public import B0188.ProP.QuotientContinuity

@[expose] public section

open B0176 B0183

noncomputable section

namespace B0188

open Module LinearMap

universe u v w z

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {k : Type u} [Field k] {ι : Type w} (φ : Dual k (ι → k))

local notation "A" => completedGroupAlgebra G k

def completedLimit (x : ι → A) : A :=
  ⟨fun U => linearLimit φ (fun i => quotientEvaluation k U (x i)), by
    intro U V h
    change (quotientAlgebraMap k h).toLinearMap (linearLimit φ _) = linearLimit φ _
    rw [map_linearLimit]
    exact congrArg (linearLimit φ) (funext fun i => quotientEvaluation_compatible k h (x i))⟩

theorem quotientEvaluation_completedLimit (x : ι → A) (U : OpenNormalSubgroup G) :
    quotientEvaluation k U (completedLimit φ x) =
      linearLimit φ (fun i => quotientEvaluation k U (x i)) :=
  rfl

theorem map_completedLimit {Y : Type z} [AddCommGroup Y] [Module k Y] [FiniteDimensional k Y]
    (x : ι → A) (F : A →ₗ[k] Y) (hf : FactorsThroughQuotient F) :
    F (completedLimit φ x) = linearLimit φ (fun i => F (x i)) := by
  obtain ⟨U, hu⟩ := hf
  have hk : ker (quotientEvaluation k U).toLinearMap ≤ ker F := by
    intro a ha
    rw [mem_ker]
    exact (hu a 0 ((mem_ker.mp ha).trans (map_zero _).symm)).trans (map_zero _)
  obtain ⟨g, hg⟩ := exists_comp_eq_of_ker_le _ _ hk
  rw [← hg, LinearMap.comp_apply, AlgHom.toLinearMap_apply, quotientEvaluation_completedLimit,
    map_linearLimit]
  rfl

theorem IsQuotientContinuous.completedLimit_map {F : A →ₗ[k] A} (hf : IsQuotientContinuous F)
    (x : ι → A) : F (completedLimit φ x) = completedLimit φ (fun i => F (x i)) := by
  refine Subtype.ext (funext fun U => ?_)
  exact map_completedLimit φ x ((quotientEvaluation k U).toLinearMap.comp F) (hf U)

theorem completedLimit_add (x y : ι → A) :
    completedLimit φ (fun i => x i + y i) = completedLimit φ x + completedLimit φ y := by
  refine Subtype.ext (funext fun U => ?_)
  change quotientEvaluation k U (completedLimit φ _) =
    quotientEvaluation k U (completedLimit φ x + completedLimit φ y)
  rw [map_add, quotientEvaluation_completedLimit, quotientEvaluation_completedLimit,
    quotientEvaluation_completedLimit]
  apply (Module.evalEquiv k _).injective
  apply LinearMap.ext
  intro f
  simp only [evalEquiv_apply, Dual.eval_apply, map_add, dual_linearLimit, LinearMap.add_apply]
  exact map_add φ (fun i => f (quotientEvaluation k U (x i)))
    (fun i => f (quotientEvaluation k U (y i)))

theorem completedLimit_zero : completedLimit (G := G) φ (fun _ => 0) = 0 := by
  have h := completedLimit_add φ (fun _ => (0 : A)) (fun _ => 0)
  simpa using h.symm

theorem completedLimit_sum {I : Type*} (s : Finset I) (x : I → ι → A) :
    completedLimit φ (fun j => ∑ i ∈ s, x i j) = ∑ i ∈ s, completedLimit φ (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [completedLimit_zero]
  | @insert i s hi ih => simp only [Finset.sum_insert hi, completedLimit_add, ih]

theorem completedLimit_apply {a : ℕ} (x : ι → Fin a → A) (U : OpenNormalSubgroup G) :
    (fun j => quotientEvaluation k U (completedLimit φ (fun i => x i j))) =
      linearLimit φ (fun i j => quotientEvaluation k U (x i j)) :=
  funext fun j => (map_linearLimit φ (fun i r => quotientEvaluation k U (x i r))
    (LinearMap.proj j)).symm

end B0188
