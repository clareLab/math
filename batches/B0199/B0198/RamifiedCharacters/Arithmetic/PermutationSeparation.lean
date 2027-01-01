module

public import B0198.RamifiedCharacters.Arithmetic.InvariantCharacter
public import B0198.RamifiedCharacters.Descent.SeparatingEvaluations

public section

namespace B0198.RamifiedCharacters

theorem permutation_separation : Statements.PermutationSeparation := by
  classical
  intro G _ _ _ _ T hf
  let H : AddSubgroup (G → Binary) :=
    { carrier := {z | Continuous z ∧ (∀ g h, z (g * h) = z g + z h) ∧ ∀ g ∈ T, z g = 0}
      zero_mem' := ⟨continuous_const, by simp, by simp⟩
      add_mem' := by
        rintro a b ⟨ca, ha, ta⟩ ⟨cb, hb, tb⟩
        refine ⟨ca.add cb, ?_, ?_⟩
        · intro g h
          simp only [Pi.add_apply, ha, hb]
          exact add_add_add_comm _ _ _ _
        · intro g hg
          simp [ta g hg, tb g hg]
      neg_mem' := by
        rintro a ⟨ca, ha, ta⟩
        exact ⟨ca.neg, by simp [ha, add_comm], by simp_all⟩ }
  obtain ⟨D, hd, sep⟩ := separating_evaluations H hf
  refine ⟨D, hd, ?_⟩
  intro Q _ _ π hp sur c con cross ht he
  by_contra ne
  obtain ⟨l, ⟨g, ng⟩, add⟩ := invariant_character π hp sur c cross ne
  have hc : Continuous l := continuous_of_discreteTopology
  have mem : (fun x => l (c x)) ∈ H :=
    ⟨hc.comp con, add, fun x hx => by simp only [ht x hx, map_zero]⟩
  exact ng (congrFun (sep _ mem (fun x hx => by simp only [he x hx, map_zero])) g)

end B0198.RamifiedCharacters
