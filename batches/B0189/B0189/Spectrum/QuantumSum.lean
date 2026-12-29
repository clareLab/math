module

public import B0189.Spectrum.Operations

@[expose] public section

noncomputable section

namespace B0189

open Statements Matrix
open scoped ComplexOrder Kronecker

variable {G H : Graph}

theorem quantum_sum (K : Graph) (h : QuantumCohomomorphism G H) :
    QuantumCohomomorphism (disjointUnion G K) (disjointUnion H K) := by
  obtain ⟨d, hd, P, ⟨hs, hp, ho⟩, hP⟩ := h
  let Q : Fin G.n ⊕ Fin K.n → Fin H.n ⊕ Fin K.n → Matrix (Fin d) (Fin d) ℂ
    | .inl i, .inl y => P i y
    | .inr i, .inr y => if i = y then 1 else 0
    | _, _ => 0
  refine quantum_of_relations (sumEquiv G K) (sumEquiv H K)
    (sumRel G K) (sumRel H K) (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl) hd Q ?_ ?_ ?_ ?_
  · intro i
    cases i <;> simp [Fintype.sum_sum_type, Q, hs]
  · intro i y z
    cases i <;> cases y <;> cases z <;> simp [Q, hp]
    split_ifs <;> simp_all
  · intro i j y z hij hyz
    cases i <;> cases j <;> cases y <;> cases z <;> simp [Q, sumRel] at hij hyz ⊢
    · exact ho _ _ _ _ hij hyz
    · intro h₁ h₂
      subst_vars
      contradiction
  · intro i y
    cases i <;> cases y <;> simp only [Q]
    · exact hP _ _
    · exact IsSelfAdjoint.zero _
    · exact IsSelfAdjoint.zero _
    · split
      · exact IsSelfAdjoint.one _
      · exact IsSelfAdjoint.zero _

end B0189

end
