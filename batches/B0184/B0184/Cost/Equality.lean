module

public import B0184.Cost.Optimal
public import B0184.Cost.Stabilization

@[expose] public section

noncomputable section

namespace B0184

open Finset Real Classical

variable {A B : Type} [Fintype A] [Fintype B] {P : Table A B}

theorem E_le_M (hP : IsLaw P) : E P ≤ M P := by
  refine (E_le (Extension.base P hP)).trans ?_
  rw [Extension.base, Extension.ofRecords_costE, costEOf,
    condMutualInfo_eq_zero_of_left hP.1 (fun _ => ()) Prod.fst Prod.snd (fun _ _ _ => rfl),
    condMutualInfo_eq_zero_of_left hP.1 (fun _ => ()) Prod.snd Prod.fst (fun _ _ _ => rfl),
    add_zero, add_zero, condMutualInfo, entropy_const hP]
  rw [entropy_congr hP.1 (f := fun z => (z.1, ())) (g := Prod.fst)
      (fun _ _ _ _ => by simp),
    entropy_congr hP.1 (f := fun z => (z.2, ())) (g := Prod.snd)
      (fun _ _ _ _ => by simp),
    entropy_congr hP.1 (f := fun z => (z.1, z.2, ())) (g := id)
      (fun _ _ _ _ => by simp [Prod.ext_iff]), sub_zero]
  exact le_rfl

theorem E_eq_M_of_T_zero (hP : IsLaw P) (h : T P = 0) : E P = M P :=
  le_antisymm (E_le_M hP) (by linarith [M_le_E_add_T hP])

theorem equality_stabilizes (hP : IsLaw P) (h : E P + T P = M P) :
    E P + Tinf P = M P ∧ Tinf P = T P := by
  have := M_le_E_add_Tinf hP
  constructor <;> linarith [Tinf_le_T P]

theorem T_eq_componentEntropy_iff (hP : IsLaw P) :
    T P = componentEntropy P ↔ EachComponent P (fun Q => T Q = 0) := by
  rw [T_components hP, add_eq_left]
  constructor
  · intro hs j hj
    have hh := single_le_sum (f := fun i => componentWeight P i * T (componentLaw P i))
      (fun i hi => mul_nonneg (component_pos hP hi).le (T_nonneg _)) hj
    have he := component_pos hP hj
    exact le_antisymm (le_of_mul_le_mul_left (by rw [mul_zero]; exact hh.trans_eq hs) he)
      (T_nonneg _)
  · intro h
    exact sum_eq_zero fun j hj => by rw [show T (componentLaw P j) = 0 from h j hj, mul_zero]

theorem equality_of_zero_components (hP : IsLaw P)
    (h : EachComponent P (fun Q => T Q = 0)) :
    E P + T P = M P ∧ E P + Tinf P = M P ∧
    T P = componentEntropy P ∧ Tinf P = componentEntropy P ∧ E P = M P - componentEntropy P := by
  have ht := (T_eq_componentEntropy_iff hP).mpr h
  have he : E P + T P = M P := by
    rw [E_components hP, ht, M_components hP, add_comm]
    exact congrArg (fun x => componentEntropy P + x) (sum_congr rfl fun j hj => by
      rw [E_eq_M_of_T_zero (component_isLaw hP hj) (h j hj)])
  obtain ⟨hl, heq⟩ := equality_stabilizes hP he
  exact ⟨he, hl, ht, heq.trans ht, by linarith⟩

theorem uniform_gap_iff (hP : IsLaw P) :
    UniformUncertaintyGap P ↔ M P < E P + Tinf P := by
  constructor
  · rintro ⟨δ, hd, h⟩
    have hu : M P - E P + δ ≤ Tinf P := by
      apply le_Tinf
      intro n hn
      have := nonempty_extension (isLaw_power hP n)
      rw [rate, le_div_iff₀' (Nat.cast_pos.mpr hn)]
      exact le_T (h n hn)
    linarith
  · intro h
    refine ⟨E P + Tinf P - M P, by linarith, fun n hn r => ?_⟩
    have hh := Tinf_le_rate P hn
    rw [rate, le_div_iff₀' (Nat.cast_pos.mpr hn)] at hh
    linarith only [hh, T_le r]

end B0184
