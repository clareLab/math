module

public import B0184.Cost.Support
public import B0184.Region.Fiber

@[expose] public section

noncomputable section

namespace B0184

open Finset Real Classical

namespace Perturbation

open Alphabet

variable {A B : Type} [Fintype A] [Fintype B] {P : Table A B}

theorem strict_conditional (hP : IsLaw P) :
    (M P < hX P → E P < hX P - M P) ∧ (M P < hY P → E P < hY P - M P) := by
  have hm : M P = hX P + hY P - entropy P id := rfl
  constructor
  · intro hx
    let r := Extension.ofRecords P P hP Prod.fst Prod.snd Prod.fst (fun _ => ()) (law_pair_self P)
    have he : r.costE = hX P - M P := by
      unfold r
      rw [Extension.ofRecords_costE, costEOf,
        condMutualInfo_eq_zero_of_left hP.1 Prod.fst Prod.snd Prod.fst (fun _ _ h => h),
        condMutualInfo]
      rw [entropy_congr hP.1 (f := fun z => (z.1, z.1, z.2)) (g := id)
        (fun z w _ _ => by simp [Prod.ext_iff])]
      change 0 + (entropy P id + entropy P id - hY P - entropy P id) + 0 = _
      linarith
    by_contra! h
    have hr := le_antisymm (he.trans_le h) (E_le r)
    have hy : hY P = entropy P id := by
      apply entropy_congr hP.1
      intro i j hi hj
      change i.2 = j.2 ↔ i = j
      refine ⟨fun e => ?_, fun e => congrArg Prod.snd e⟩
      obtain ⟨k, _, hc, hz⟩ := adjacent_support hP r hr i j hi hj (Or.inr e)
      change code k.1 = code j.1 at hc
      change k = i at hz
      exact Prod.ext (hz ▸ code_injective hc) e
    linarith
  · intro hy
    let r := Extension.ofRecords P P hP Prod.fst Prod.snd Prod.snd (fun _ => ()) (law_pair_self P)
    have he : r.costE = hY P - M P := by
      unfold r
      rw [Extension.ofRecords_costE, costEOf,
        condMutualInfo_eq_zero_of_right hP.1 Prod.fst Prod.snd Prod.snd (fun _ _ h => h),
        condMutualInfo_eq_zero_of_left hP.1 Prod.snd Prod.fst Prod.snd (fun _ _ h => h),
        condMutualInfo]
      rw [entropy_congr hP.1 (f := fun z => (z.2, z.2, z.1)) (g := id)
          (fun z w _ _ => by simp [Prod.ext_iff, and_comm]),
        entropy_congr hP.1 (f := fun z => (z.2, z.1)) (g := id)
          (fun z w _ _ => by simp [Prod.ext_iff, and_comm])]
      change 0 + 0 + (entropy P id + entropy P id - hX P - entropy P id) = _
      linarith
    by_contra! h
    have hr := le_antisymm (he.trans_le h) (E_le r)
    have hx : hX P = entropy P id := by
      apply entropy_congr hP.1
      intro i j hi hj
      change i.1 = j.1 ↔ i = j
      refine ⟨fun e => ?_, fun e => congrArg Prod.fst e⟩
      obtain ⟨k, _, hc, hz⟩ := adjacent_support hP r hr i j hi hj (Or.inl e)
      change code k.2 = code j.2 at hc
      change k = i at hz
      exact Prod.ext e (hz ▸ code_injective hc)
    linarith

end Perturbation

end B0184
