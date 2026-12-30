module

public import B0194.Analysis.LocallyFiniteLocalization
public import Mathlib.Data.ZMod.Basic

@[expose] public noncomputable section

namespace B0194

universe u v w

theorem finite_subgroup_of_support {I : Type u} {A : Type v} [AddCommGroup A] [Finite A]
    (S : Finset (Multiplicative (I →₀ A))) :
    ∃ H : Subgroup (Multiplicative (I →₀ A)), (∀ g ∈ S, g ∈ H) ∧ Finite H := by
  classical
  let T := S.biUnion fun g => g.toAdd.support
  let H : Subgroup (Multiplicative (I →₀ A)) :=
    { carrier := {g | ∀ i ∉ T, g.toAdd i = 0}
      one_mem' := fun _ _ => rfl
      mul_mem' := by
        intro a b ha hb i hi
        change a.toAdd i + b.toAdd i = 0
        rw [ha i hi, hb i hi, zero_add]
      inv_mem' := by
        intro a ha i hi
        change -(a.toAdd i) = 0
        rw [ha i hi, neg_zero] }
  refine ⟨H, fun g hg i hi => ?_, ?_⟩
  · by_contra hn
    exact hi (Finset.mem_biUnion.mpr ⟨g, hg, Finsupp.mem_support_iff.mpr hn⟩)
  apply Finite.of_injective (fun a : H => fun i : T => a.val.toAdd i.val)
  intro a b h
  apply Subtype.ext
  apply Multiplicative.toAdd.injective
  apply Finsupp.ext
  intro i
  by_cases hi : i ∈ T
  · exact congrFun h ⟨i, hi⟩
  · exact (a.property i hi).trans (b.property i hi).symm

namespace GroupVonNeumannAlgebra

theorem directSumLocalization : Statements.DirectSumLocalization.{u,v,w} := by
  intro I A _ _
  let G := Multiplicative (I →₀ A)
  refine ⟨Unbounded G, inferInstance, inferInstance, groupAlgebra G, isAffiliatedRing G,
    groupAlgebra_injective, regular_range _ star_mem_groupAlgebra
      (locally_finite_inner_inverse finite_subgroup_of_support), ?_⟩
  apply (isMatrixLocalization_id_iff _).mpr
  intro n M hm
  obtain ⟨B, hb⟩ := locally_finite_inner_inverse finite_subgroup_of_support M
  rw [isUnit_iff_rank, affiliatedRank_groupAlgebra] at hm
  exact (vnRankSylvester G).isUnit_of_full_rank eq_zero_of_vnRank_eq_zero M B hb hm

theorem binaryLampLocalization :
    let G := Multiplicative (ℤ →₀ ZMod 2)
    ∃ (U : Type) (_ : Ring U) (_ : StarRing U)
      (φ : MonoidAlgebra ℂ G →+* U), IsAffiliatedRing G φ ∧ Function.Injective φ ∧
      starRegularClosure φ.range = φ.range ∧
      IsMatrixLocalization.{0,0,0,w} φ (RingHom.id _) :=
  directSumLocalization ℤ (ZMod 2)

end GroupVonNeumannAlgebra

end B0194
