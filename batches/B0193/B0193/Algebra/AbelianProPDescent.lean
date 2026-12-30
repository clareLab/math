module

public import B0193.Algebra.AbelianProPMap
import Mathlib.GroupTheory.Abelianization.Defs

public section

namespace B0193

theorem abelian_pro_p_descent : Statements.AbelianProPDescent := by
  intro p hp G D _ _ _ _ _ _ _ S f hf sf hk
  refine le_antisymm (abelian_pro_p_map p G D S (f '' S) f hf
    (fun x hx => ⟨x, hx, rfl⟩)).1 ?_
  intro x hx
  apply Subgroup.mem_iInf.mpr
  intro i
  let V := i.val
  let : V.Normal := Subgroup.Normal.of_commutator_le G i.property.2.1
  have : IsMulCommutative (G ⧸ V) :=
    Subgroup.Normal.quotient_commutative_iff_commutator_le.mpr i.property.2.1
  let : DiscreteTopology (G ⧸ V) := QuotientGroup.discreteTopology i.property.1
  let q := QuotientGroup.mk' V
  have hle : f.ker ≤ q.ker := by
    rw [show q.ker = V from QuotientGroup.ker_mk' V]
    exact hk.trans (iInf_le _ i)
  let b := f.liftOfSurjective sf ⟨q, hle⟩
  have hbf (z : G) : b (f z) = q z :=
    f.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv sf) _ z
  have cb : Continuous b := by
    apply (hf.isClosedMap.isQuotientMap hf sf).continuous_iff.mpr
    simp only [Function.comp_def, hbf]
    exact QuotientGroup.continuous_mk
  have hs : f '' S ⊆ b.ker := by
    rintro _ ⟨z, hz, rfl⟩
    change b (f z) = 1
    rw [hbf]
    exact (QuotientGroup.eq_one_iff _).mpr (i.property.2.2.1 hz)
  obtain ⟨n, hn⟩ := i.property.2.2.2
  have he (z : D) : z ^ (p ^ n) ∈ b.ker := by
    obtain ⟨w, rfl⟩ := sf z
    rw [MonoidHom.mem_ker, ← map_pow, hbf]
    exact (QuotientGroup.eq_one_iff _).mpr (hn w)
  have ho : IsOpen (b.ker : Set D) := (isOpen_discrete {1}).preimage cb
  have hu : b (f x) = 1 := (Subgroup.mem_iInf.mp
    (show f x ∈ abelianProPKernel p (f '' S) from hx))
    ⟨b.ker, ho, Group.Abelianization.commutator_le_ker b, hs, n, he⟩
  rw [hbf] at hu
  exact (QuotientGroup.eq_one_iff _).mp hu

end B0193
