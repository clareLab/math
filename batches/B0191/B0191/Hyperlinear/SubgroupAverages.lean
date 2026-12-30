module

public import B0191.Hyperlinear.FamilyApproximation
public import B0191.Hyperlinear.RelativeCommutant

@[expose] public section

namespace B0191

noncomputable section

open scoped ComplexOrder

open Filter Topology SoficGroups

namespace UnitaryModel

variable {G : Type} [Group G] (U : UnitaryModel G) {H : Subgroup G}

def HasDisplacementBound {I : Type} [Fintype I] (S : Finset H) (ε : ℝ)
    (n : ℕ) (X : I → ComplexMatrix (U.size n)) : Prop :=
  ∀ g ∈ S, familyDisplacement X (U.unitary n g) ≤ ε

theorem exists_displacement_bound (ht : B0062.Statements.HasPropertyT H) :
    ∃ (S : Finset H) (ε : ℕ → ℝ), (∀ n, 0 < ε n) ∧ Tendsto ε (hyperfilter ℕ) (𝓝 0) ∧
      ∀ (I : ℕ → Type) [∀ n, Fintype (I n)]
        (X : ∀ n, I n → ComplexMatrix (U.size n)), (∀ n, IsContractiveFamily (X n)) →
        ((∀ᶠ n in (hyperfilter ℕ : Filter ℕ), U.HasDisplacementBound S (ε n) n (X n)) →
          U.PreservesFamily H X) ∧
        (U.PreservesFamily H X → ∃ Y : ∀ n, I n → ComplexMatrix (U.size n),
          (∀ n, IsContractiveFamily (Y n)) ∧
          (∀ᶠ n in (hyperfilter ℕ : Filter ℕ), U.HasDisplacementBound S (ε n) n (Y n)) ∧
          Tendsto (fun n => ‖familyVector (X n) - familyVector (Y n)‖) (hyperfilter ℕ) (𝓝 0)) := by
  classical
  obtain ⟨Q⟩ := B0062.kazhdanPair_of_hasPropertyT ht
  let S := insert (1 : H) Q.generators
  let V := U.restrict H
  have hs : 1 ∈ S := Finset.mem_insert_self _ _
  have hq : Q.generators ⊆ S := Finset.subset_insert _ _
  obtain ⟨δ, hd, hl, hh⟩ := V.exists_family_approximation S hs Q hq
  have he := hl.div_const Q.kazhdanConstant
  rw [zero_div] at he
  refine ⟨S, fun n => δ n / Q.kazhdanConstant, fun n => div_pos (hd n) Q.positive,
    he, ?_⟩
  intro I _ X hx
  constructor
  · intro hm
    have hc : (⊤ : Subgroup H) ≤ Subgroup.closure (S : Set H) :=
      (closure_kazhdanPair Q).ge.trans (Subgroup.closure_mono hq)
    have hi : V.PreservesFamily ⊤ X := by
      refine V.preservesFamily_of_generators hx hc ?_
      intro g hg
      refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ he
      filter_upwards [hm] with n hn
      exact hn g hg
    intro g hg
    exact hi ⟨g, hg⟩ (Subgroup.mem_top _)
  · intro hi
    obtain ⟨Y, hy, hb, hv⟩ := V.exists_approximating_family hl hh hx
      (fun g _ => hi g g.property)
    refine ⟨Y, hy, ?_, hv⟩
    filter_upwards [hb] with n hn
    intro g hg
    exact (le_div_iff₀ Q.positive).mpr ((mul_comm _ _).trans_le (hn g hg))

end UnitaryModel

end

end B0191
