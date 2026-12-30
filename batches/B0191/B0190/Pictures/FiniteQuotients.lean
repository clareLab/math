module

public import B0190.Groups.SoficCombination
public import Mathlib.GroupTheory.ResiduallyFinite

@[expose] public section

namespace B0190

noncomputable section

open B0062

variable {H K : Type*} [Group H] [Group K]

theorem residuallyFinite_of_injective (f : H →* K) (hf : Function.Injective f)
    (h : Group.ResiduallyFinite K) : Group.ResiduallyFinite H := by
  rw [Group.residuallyFinite_iff_forall_finiteIndexNormalSubgroup] at h ⊢
  intro g hg
  apply hf
  rw [map_one]
  exact h _ fun U => hg (U.comap f)

theorem exists_separating_quotient (h : Group.ResiduallyFinite H) (g : H) :
    ∃ U : FiniteIndexNormalSubgroup H, QuotientGroup.mk' U.toSubgroup g = 1 ↔ g = 1 := by
  by_cases hg : g = 1
  · refine ⟨FiniteIndexNormalSubgroup.ofSubgroup ⊤, iff_of_true ?_ hg⟩
    rw [hg]
    exact map_one _
  obtain ⟨U, hU⟩ := Group.residuallyFinite_iff_exists_finiteIndexNormalSubgroup.mp h g hg
  refine ⟨U, ?_⟩
  change (g : H ⧸ U.toSubgroup) = 1 ↔ g = 1
  rw [QuotientGroup.eq_one_iff, FiniteIndexNormalSubgroup.mem_toSubgroup_iff]
  exact iff_of_false hU hg

theorem isSofic_of_residuallyFinite (h : Group.ResiduallyFinite H) :
    B0062.Statements.IsSofic H := by
  classical
  apply isSofic_of_separating
  intro F g _ hg
  obtain ⟨U, hU⟩ := exists_separating_quotient h g
  let Q := H ⧸ U.toSubgroup
  let : Fintype Q := Fintype.ofFinite _
  let f : H →* Q := QuotientGroup.mk' U.toSubgroup
  let e := Fintype.equivFin Q
  let σ : H → Equiv.Perm (Fin (Fintype.card Q)) := fun x => e.permCongr (Equiv.mulLeft (f x))
  have hm (x y : H) : σ (x * y) = σ x * σ y := by
    unfold σ
    rw [← Equiv.permCongr_mul, map_mul]
    congr 1
    exact Equiv.ext fun z => mul_assoc (f x) (f y) z
  refine ⟨1, one_pos, fun ε hε => ⟨_, σ, ⟨Fintype.card_pos, ?_, ?_⟩, ?_⟩⟩
  · exact mul_left_cancel (show σ 1 * σ 1 = σ 1 * 1 by rw [← hm, one_mul, mul_one])
  · intro x _ y _
    rw [hm, hammingDist_self, Nat.cast_zero]
    positivity
  · have hn : f g ≠ 1 := fun he => hg (hU.mp he)
    unfold σ
    rw [fixCount_permCongr, fixCount_mulLeft_eq_zero hn]
    simp

end

end B0190
