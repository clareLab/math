module

public import B0064.Statements.Main
public import B0064.Binary.Gadget
public import B0040.Basic.LinSys
public import B0040.CubeSystem.Solutions

@[expose] public section

namespace B0064

open B0040

open scoped commutatorElement

variable {P : FinPres} {w : Word P.n}

theorem gadgetLetters_ne_gadget (g : BinaryGadget P w) (i : Fin 3) (g' : BinaryGadget P w)
    (k : Fin 8) : gadgetLetters g i ≠ BinaryVar.gadget g' k := by
  cases g with
  | chain ι => cases ι <;> fin_cases i <;> simp [gadgetLetters, CInst.side]
  | endpt β k' => fin_cases k' <;> fin_cases i <;> simp [gadgetLetters]

theorem BinaryRow.normal (ρ : BinaryRow P w) :
    (ρ.row.map Prod.fst).Nodup ∧ ∀ x ∈ ρ.row, x.2 ≠ 0 := by
  have h1 : (1 : ZMod 2) ≠ 0 := by decide
  cases ρ with
  | lc xx => exact ⟨by simp [BinaryRow.row, xx.2], by simp [BinaryRow.row, h1]⟩
  | rel r =>
    refine ⟨?_, by simp [BinaryRow.row, h1]⟩
    have hr : r.1 ≠ P.nilPref w := fun e => r.2.2 (congrArg Subtype.val e)
    simp [BinaryRow.row, hr]
  | fx ι => exact ⟨by simp [BinaryRow.row], by simp [BinaryRow.row, h1]⟩
  | lr c c' => exact ⟨by simp [BinaryRow.row], by simp [BinaryRow.row, h1]⟩
  | gadget g t =>
    refine ⟨?_, by simp [BinaryRow.row, h1]⟩
    rw [BinaryRow.row, List.map_map]
    fin_cases t <;>
      simp [gadgetRow, gadgetLetters_ne_gadget, (gadgetLetters_ne_gadget _ _ _ _).symm]
  | final => exact ⟨by simp [BinaryRow.row], by simp [BinaryRow.row, h1]⟩

theorem binarySystem_row (ρ : BinaryRow P w) : (binarySystem P w).row ρ = ρ.row :=
  ofRaw_row (BinaryRow.normal ρ).1 (BinaryRow.normal ρ).2

section Sol

variable {H : Type*} [Group H] {X : BinaryVar P w → H} {j : H}

theorem binary_comm (h : (binarySystem P w).IsSol X j) (ρ : BinaryRow P w) :
    ∀ x ∈ ρ.row, ∀ y ∈ ρ.row, Commute (X x.1) (X y.1) := by
  intro x hx y hy
  rw [← binarySystem_row ρ] at hx hy
  exact h.comm_row ρ x hx y hy

theorem binary_prod (h : (binarySystem P w).IsSol X j) (ρ : BinaryRow P w) :
    (ρ.row.map fun x => X x.1 ^ x.2.val).prod = j ^ ρ.rhs.val := by
  have e : (((binarySystem P w).row ρ).map fun x => X x.1 ^ x.2.val).prod =
      j ^ ((binarySystem P w).rhs ρ).val := h.prod_row ρ
  rwa [binarySystem_row ρ] at e

theorem binary_pair_comm (h : (binarySystem P w).IsSol X j) {ρ : BinaryRow P w}
    {x y z : BinaryVar P w} (hr : ρ.row = [(x, 1), (y, 1), (z, 1)]) :
    Commute (X x) (X y) := by
  have hc := binary_comm h ρ
  rw [hr] at hc
  exact hc (x, 1) (by simp) (y, 1) (by simp)

theorem gadget_values (h : (binarySystem P w).IsSol X j) (g : BinaryGadget P w) (t : Fin 7) :
    (∀ x ∈ gadgetValues (X (gadgetLetters g 0)) (X (gadgetLetters g 1)) (X (gadgetLetters g 2))
        (fun i => X (.gadget g i)) t,
      ∀ y ∈ gadgetValues (X (gadgetLetters g 0)) (X (gadgetLetters g 1))
        (X (gadgetLetters g 2)) (fun i => X (.gadget g i)) t, Commute x y) ∧
    (gadgetValues (X (gadgetLetters g 0)) (X (gadgetLetters g 1)) (X (gadgetLetters g 2))
        (fun i => X (.gadget g i)) t).prod = 1 := by
  have key : (gadgetRow g t).map X = gadgetValues (X (gadgetLetters g 0))
      (X (gadgetLetters g 1)) (X (gadgetLetters g 2)) (fun i => X (.gadget g i)) t := by
    fin_cases t <;> rfl
  rw [← key]
  have hc := binary_comm h (.gadget g t)
  have hp := binary_prod h (.gadget g t)
  simp only [BinaryRow.row, BinaryRow.rhs, List.map_map, ZMod.val_zero, pow_zero] at hc hp
  refine ⟨fun a ha b hb => ?_, ?_⟩
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ha
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hb
    exact hc (u, 1) (List.mem_map.mpr ⟨u, hu, rfl⟩) (v, 1) (List.mem_map.mpr ⟨v, hv, rfl⟩)
  · rw [← hp]
    congr 1
    refine List.map_congr_left fun v _ => ?_
    simp [val_one_of le_rfl]

theorem gadget_commutator (h : (binarySystem P w).IsSol X j) (g : BinaryGadget P w) :
    X (gadgetLetters g 2) = ⁅X (gadgetLetters g 0), X (gadgetLetters g 1)⁆ :=
  commutator_of_gadget _ (h.pow_X _) (h.pow_X _) (fun _ => h.pow_X _) (gadget_values h g)

end Sol

end B0064
