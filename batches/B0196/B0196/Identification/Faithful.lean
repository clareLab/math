module

public import B0196.Identification.Tables

@[expose] public section

namespace B0196

open B0190.Statements B0190.Statements.Diagram Statements

noncomputable section

namespace Identification

variable {α V : Type*} {G : α → Type*} [∀ s, Group (G s)] {Q : Presentation α} {v : List α}
  (x z : α) (e : V ≃ (ℕ → (Fin v.length → V))) (M : Diagram.Interpretation Q G V)

def extension : Diagram.Interpretation (wreathPresentation Q x z v) G V where
  table r := match r with
    | .inner r => M.table r
    | .left => leftTable e
    | .right => rightTable e z v rfl
  action := M.action

def sequencePair : (Fin [x, z].length → V) ≃ (Multiplicative ℤ → (Fin v.length → V)) where
  toFun w k := match Multiplicative.toAdd k with
    | Int.ofNat n => e (w ⟨0, by simp⟩) n
    | Int.negSucc n => e (w ⟨1, by simp⟩) n
  invFun y i := if i.val = 0 then e.symm (fun n => y (Multiplicative.ofAdd (Int.ofNat n)))
    else e.symm (fun n => y (Multiplicative.ofAdd (Int.negSucc n)))
  left_inv w := by
    funext i
    rcases i with ⟨_ | _ | k, hk⟩
    · exact e.symm_apply_apply _
    · exact e.symm_apply_apply _
    · exact absurd hk (by simp)
  right_inv y := by
    funext k
    obtain ⟨t, rfl⟩ : ∃ t, Multiplicative.ofAdd t = k := ⟨Multiplicative.toAdd k, rfl⟩
    cases t with
    | ofNat n => exact congrFun (e.apply_symm_apply _) n
    | negSucc n => exact congrFun (e.apply_symm_apply _) n

theorem sequencePair_ofNat (w : Fin [x, z].length → V) (n : ℕ) :
    sequencePair x z e w (Multiplicative.ofAdd (Int.ofNat n)) = e (w ⟨0, by simp⟩) n := rfl

theorem sequencePair_negSucc (w : Fin [x, z].length → V) (n : ℕ) :
    sequencePair x z e w (Multiplicative.ofAdd (Int.negSucc n)) = e (w ⟨1, by simp⟩) n := rfl

variable [Inhabited V]

theorem evaluate_inclusion {a b : List α} (Δ : Diagram Q G a b) :
    (extension x z e M).evaluate (inclusion Δ) = M.evaluate Δ :=
  Equiv.ext fun w => (extension x z e M).evaluate_eq (M.evaluates Δ w)


omit [Inhabited V] in
theorem leftTable_symm_apply (g : Fin (v.length + 1) → V) :
    (leftTable e).symm g ⟨0, Nat.one_pos⟩ = e.symm (cons (Fin.tail g) (e (g 0))) := rfl

omit [Inhabited V] in
theorem rightTable_apply_lt (b : Fin [z].length → V) {i : ℕ} (hi : i < v.length)
    (hi' : i < (v ++ [z]).length) :
    rightTable e z v rfl b ⟨i, hi'⟩ = e (b ⟨0, by simp⟩) 0 ⟨i, hi⟩ := by
  simp [rightTable, rightTableAux, Fin.snoc, hi]

omit [Inhabited V] in
theorem rightTable_apply_last (b : Fin [z].length → V) (hi' : v.length < (v ++ [z]).length) :
    rightTable e z v rfl b ⟨v.length, hi'⟩ = e.symm fun k => e (b ⟨0, by simp⟩) (k + 1) := by
  simp [rightTable, rightTableAux, Fin.snoc]

omit [∀ s, Group (G s)] in
theorem shiftFirst_source :
    [x] ++ (wreathPresentation Q x z v).input (WreathName.right, true) ++ [] = [x, z] := by
  simp [Presentation.input, wreathPresentation]

omit [∀ s, Group (G s)] in
theorem shiftFirst_target :
    [x] ++ (wreathPresentation Q x z v).output (WreathName.right, true) ++ [] =
      x :: (v ++ [z]) := by
  simp [Presentation.output, wreathPresentation]

omit [∀ s, Group (G s)] in
theorem shiftSecond_source :
    [] ++ (wreathPresentation Q x z v).input (WreathName.left, false) ++ [z] = x :: (v ++ [z]) := by
  simp [Presentation.input, wreathPresentation]

omit [∀ s, Group (G s)] in
theorem shiftSecond_target :
    [] ++ (wreathPresentation Q x z v).output (WreathName.left, false) ++ [z] = [x, z] := by
  simp [Presentation.output, wreathPresentation]

def shiftFirst : Diagram (wreathPresentation Q x z v) G [x, z] (x :: (v ++ [z])) :=
  recast (elementary [x] [] _ G (WreathName.right, true)) (shiftFirst_source x z)
    (shiftFirst_target x z)

def shiftSecond : Diagram (wreathPresentation Q x z v) G (x :: (v ++ [z])) [x, z] :=
  recast (elementary [] [z] _ G (WreathName.left, false)) (shiftSecond_source x z)
    (shiftSecond_target x z)

theorem shiftFirst_comp_second :
    ((shiftFirst x z (Q := Q) (v := v) (G := G)).comp (shiftSecond x z)).Equivalent
      (shiftDiagram Q x z v) := by
  have h₁ : HEquivalent (shiftFirst x z (Q := Q) (v := v) (G := G)) (rightStep Q x z v) :=
    (hEquivalent_recast _ _ _).trans ((elementary_hEquivalent _ _ _).trans
      ((HEquivalent.refl _).tensor ((tensor_nil_right _).trans (hEquivalent_recast _ _ _).symm)))
  have h₂ : HEquivalent (shiftSecond x z (Q := Q) (v := v) (G := G)) (leftStepInv Q x z v) :=
    (hEquivalent_recast _ _ _).trans ((elementary_hEquivalent _ _ _).trans
      ((tensor_nil_left _).trans ((hEquivalent_recast _ _ _).symm.tensor (HEquivalent.refl _))))
  exact (h₁.comp h₂).equivalent

theorem evaluate_shiftFirst_zero (w : Fin [x, z].length → V) :
    (extension x z e M).evaluate (shiftFirst x z) w ⟨0, by simp⟩ = w ⟨0, by simp⟩ :=
  (Interpretation.evaluate_recast_elementary_apply (extension x z e M) [x] []
    (WreathName.right, true) (shiftFirst_source x z) (shiftFirst_target x z) w).1 0 (by simp)

theorem evaluate_shiftFirst_succ (w : Fin [x, z].length → V) {i : ℕ} (hi : i < v.length) :
    (extension x z e M).evaluate (shiftFirst x z) w ⟨i + 1, by simp; omega⟩ =
      e (w ⟨1, by simp⟩) 0 ⟨i, hi⟩ := by
  have h := (Interpretation.evaluate_recast_elementary_apply (extension x z e M) [x] []
    (WreathName.right, true) (shiftFirst_source x z) (shiftFirst_target x z) w).2.1 i
      (by simp [Presentation.output, wreathPresentation]; omega)
  have hk : (⟨i + 1, by simp; omega⟩ : Fin (x :: (v ++ [z])).length) =
      ⟨[x].length + i, by simp; omega⟩ := Fin.ext (by simp [Nat.add_comm])
  rw [hk]
  refine h.trans ?_
  exact rightTable_apply_lt z e _ hi _

theorem evaluate_shiftFirst_last (w : Fin [x, z].length → V) :
    (extension x z e M).evaluate (shiftFirst x z) w ⟨v.length + 1, by simp⟩ =
      e.symm fun k => e (w ⟨1, by simp⟩) (k + 1) := by
  have h := (Interpretation.evaluate_recast_elementary_apply (extension x z e M) [x] []
    (WreathName.right, true) (shiftFirst_source x z) (shiftFirst_target x z) w).2.1 v.length
      (by simp [Presentation.output, wreathPresentation])
  have hk : (⟨v.length + 1, by simp⟩ : Fin (x :: (v ++ [z])).length) =
      ⟨[x].length + v.length, by simp; omega⟩ := Fin.ext (by simp [Nat.add_comm])
  rw [hk]
  refine h.trans ?_
  exact rightTable_apply_last z e _ _

theorem evaluate_shiftSecond_zero (u : Fin (x :: (v ++ [z])).length → V) :
    (extension x z e M).evaluate (shiftSecond x z) u ⟨0, by simp⟩ =
      e.symm (cons (fun i => u ⟨i + 1, by simp⟩) (e (u ⟨0, by simp⟩))) := by
  have h := (Interpretation.evaluate_recast_elementary_apply (extension x z e M) [] [z]
    (WreathName.left, false) (shiftSecond_source x z) (shiftSecond_target x z) u).2.1 0
      (by simp [Presentation.output, wreathPresentation])
  refine h.trans ?_
  refine (leftTable_symm_apply e _).trans ?_
  congr 2
  · funext i
    exact congrArg u (Fin.ext (by simp))

theorem evaluate_shiftSecond_one (u : Fin (x :: (v ++ [z])).length → V) :
    (extension x z e M).evaluate (shiftSecond x z) u ⟨1, by simp⟩ =
      u ⟨v.length + 1, by simp⟩ := by
  have h := (Interpretation.evaluate_recast_elementary_apply (extension x z e M) [] [z]
    (WreathName.left, false) (shiftSecond_source x z) (shiftSecond_target x z) u).2.2 0
      (by simp)
  refine h.trans (congrArg u (Fin.ext ?_))
  simp [Presentation.input, wreathPresentation]


theorem sequencePair_evaluate_shift {K : Type*} [Group K]
    (ρ : K →* Equiv.Perm (Fin v.length → V)) (w : Fin [x, z].length → V) :
    sequencePair x z e ((extension x z e M).evaluate (shiftDiagram Q x z v) w) =
      restrictedWreath.productPerm ρ restrictedWreath.shift (sequencePair x z e w) := by
  rw [← (extension x z e M).evaluate_isomorphic (shiftFirst_comp_second x z).isomorphic,
    Interpretation.evaluate_comp, Equiv.trans_apply]
  funext k
  obtain ⟨t, rfl⟩ : ∃ t, Multiplicative.ofAdd t = k := ⟨Multiplicative.toAdd k, rfl⟩
  rw [restrictedWreath.productPerm_apply, restrictedWreath.shift, restrictedWreath.shiftHom_left,
    restrictedWreath.shiftHom_right, Pi.one_apply, map_one, Equiv.Perm.coe_one, id_eq,
    ← ofAdd_neg, ← ofAdd_add]
  cases t with
  | ofNat n =>
    rw [sequencePair_ofNat, evaluate_shiftSecond_zero, Equiv.apply_symm_apply]
    cases n with
    | zero =>
      rw [cons_zero, show -1 + Int.ofNat 0 = Int.negSucc 0 from rfl, sequencePair_negSucc]
      funext i
      exact evaluate_shiftFirst_succ x z e M w i.isLt
    | succ n =>
      rw [cons_succ, show -1 + Int.ofNat (n + 1) = Int.ofNat n by
        rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast]; push_cast; ring, sequencePair_ofNat]
      exact congrArg (fun t => e t n) (evaluate_shiftFirst_zero x z e M w)
  | negSucc n =>
    rw [sequencePair_negSucc, evaluate_shiftSecond_one, evaluate_shiftFirst_last,
      Equiv.apply_symm_apply, show -1 + Int.negSucc n = Int.negSucc (n + 1) by
        rw [Int.negSucc_eq, Int.negSucc_eq]; push_cast; ring, sequencePair_negSucc]


omit [∀ s, Group (G s)] in
theorem coordFirst_source :
    [] ++ (wreathPresentation Q x z v).input (WreathName.left, true) ++ [z] = [x, z] := by
  simp [Presentation.input, wreathPresentation]

omit [∀ s, Group (G s)] in
theorem coordFirst_target :
    [] ++ (wreathPresentation Q x z v).output (WreathName.left, true) ++ [z] =
      x :: (v ++ [z]) := by
  simp [Presentation.output, wreathPresentation]

def coordFirst : Diagram (wreathPresentation Q x z v) G [x, z] (x :: (v ++ [z])) :=
  recast (elementary [] [z] _ G (WreathName.left, true)) (coordFirst_source x z)
    (coordFirst_target x z)

theorem evaluate_coordFirst_lt (w : Fin [x, z].length → V) {i : ℕ} (hi : i < v.length + 1) :
    (extension x z e M).evaluate (coordFirst x z) w ⟨i, by simp; omega⟩ =
      leftTable e (fun _ => w ⟨0, by simp⟩) ⟨i, hi⟩ := by
  have h := (Interpretation.evaluate_recast_elementary_apply (extension x z e M) [] [z]
    (WreathName.left, true) (coordFirst_source x z) (coordFirst_target x z) w).2.1 i hi
  have hk : (⟨i, by simp; omega⟩ : Fin (x :: (v ++ [z])).length) =
      ⟨([] : List α).length + i, by simp; omega⟩ := Fin.ext (by simp)
  rw [hk]
  refine h.trans ?_
  change leftTable e _ ⟨i, hi⟩ = _
  congr 2

theorem evaluate_coordFirst_last (w : Fin [x, z].length → V) :
    (extension x z e M).evaluate (coordFirst x z) w ⟨v.length + 1, by simp⟩ =
      w ⟨1, by simp⟩ := by
  have h := (Interpretation.evaluate_recast_elementary_apply (extension x z e M) [] [z]
    (WreathName.left, true) (coordFirst_source x z) (coordFirst_target x z) w).2.2 0 (by simp)
  have hk : (⟨v.length + 1, by simp⟩ : Fin (x :: (v ++ [z])).length) =
      ⟨([] : List α).length +
        ((wreathPresentation Q x z v).output (WreathName.left, true)).length + 0,
        by simp [Presentation.output, wreathPresentation]⟩ :=
    Fin.ext (by simp [Presentation.output, wreathPresentation])
  rw [hk]
  exact h

theorem coordFirst_comp (ε : Diagram Q G v v) :
    ((coordFirst x z (G := G)).comp ((whisker [x] [z]
      (inclusion (x := x) (z := z) (v := v) ε) :).comp (shiftSecond x z))).Equivalent
      (tensor (((leftCell Q x z v (G := G)).comp (tensor (identity _ G [x])
        (inclusion (x := x) (z := z) (v := v) ε) :)).comp (leftCellInv Q x z v))
        (identity _ G [z])) := by
  have h₁ : HEquivalent (coordFirst x z (Q := Q) (v := v) (G := G))
      (tensor (leftCell Q x z v (G := G)) (identity _ G [z])) :=
    (hEquivalent_recast _ _ _).trans ((elementary_hEquivalent _ _ _).trans
      ((tensor_nil_left _).trans ((hEquivalent_recast _ _ _).symm.tensor (HEquivalent.refl _))))
  have h₂ : HEquivalent (shiftSecond x z (Q := Q) (v := v) (G := G))
      (tensor (leftCellInv Q x z v (G := G)) (identity _ G [z])) :=
    (hEquivalent_recast _ _ _).trans ((elementary_hEquivalent _ _ _).trans
      ((tensor_nil_left _).trans ((hEquivalent_recast _ _ _).symm.tensor (HEquivalent.refl _))))
  have hm : HEquivalent (whisker [x] [z] (inclusion (x := x) (z := z) (v := v) ε) :)
      (tensor (tensor (identity _ G [x]) (inclusion (x := x) (z := z) (v := v) ε))
        (identity _ G [z])) := (tensor_assoc _ _ _).symm
  refine ((h₁.comp (hm.comp h₂)).trans ?_).equivalent
  refine ((HEquivalent.refl _).comp (tensor_comp_left _ _ _)).trans ?_
  exact (tensor_comp_left _ _ _).trans
    ((Equivalent.hEquivalent (comp_assoc _ _ _).symm).tensor (HEquivalent.refl _))

omit [Inhabited V] in
theorem leftTable_apply_zero (a : Fin 1 → V) :
    leftTable e a ⟨0, by omega⟩ = e.symm fun k => e (a 0) (k + 1) := rfl

omit [Inhabited V] in
theorem leftTable_apply_succ (a : Fin 1 → V) {j : ℕ} (hj : j < v.length) :
    leftTable e a ⟨1 + j, by omega⟩ = e (a 0) 0 ⟨j, hj⟩ := by
  have h : (⟨1 + j, by omega⟩ : Fin (v.length + 1)) = Fin.succ ⟨j, hj⟩ :=
    Fin.ext (by simp [Nat.add_comm])
  rw [h]
  rfl


omit [∀ s, Group (G s)] in
theorem evaluate_whisker_zero {P : Presentation α} [∀ s, Group (G s)]
    (N : Diagram.Interpretation P G V) (Δ : Diagram P G v v)
    (u : Fin ([x] ++ (v ++ [z])).length → V) :
    N.evaluate (whisker [x] [z] Δ) u ⟨0, by simp⟩ = u ⟨0, by simp⟩ := by
  rw [Interpretation.evaluate_tensor]
  simp [Interpretation.joinedValues, Interpretation.leftValues, Interpretation.evaluate_identity]

omit [∀ s, Group (G s)] in
theorem evaluate_whisker_mid {P : Presentation α} [∀ s, Group (G s)]
    (N : Diagram.Interpretation P G V) (Δ : Diagram P G v v)
    (u : Fin ([x] ++ (v ++ [z])).length → V) {i : ℕ} (hi : i < v.length) :
    N.evaluate (whisker [x] [z] Δ) u ⟨i + 1, by simp; omega⟩ =
      N.evaluate Δ (fun j => u ⟨1 + j, by simp; omega⟩) ⟨i, hi⟩ := by
  rw [Interpretation.evaluate_tensor]
  simp only [Interpretation.joinedValues, List.length_singleton]
  rw [dite_eq_right (by omega), Interpretation.evaluate_tensor]
  simp only [Interpretation.joinedValues, Nat.add_sub_cancel, hi, dite_true]
  rfl

omit [∀ s, Group (G s)] in
theorem evaluate_whisker_last {P : Presentation α} [∀ s, Group (G s)]
    (N : Diagram.Interpretation P G V) (Δ : Diagram P G v v)
    (u : Fin ([x] ++ (v ++ [z])).length → V) :
    N.evaluate (whisker [x] [z] Δ) u ⟨v.length + 1, by simp⟩ = u ⟨v.length + 1, by simp⟩ := by
  rw [Interpretation.evaluate_tensor]
  simp only [Interpretation.joinedValues, List.length_singleton]
  rw [dite_eq_right (by omega), Interpretation.evaluate_tensor]
  simp only [Interpretation.joinedValues, Nat.add_sub_cancel, lt_irrefl, dite_false,
    Interpretation.evaluate_identity, Equiv.refl_apply, Interpretation.rightValues]
  exact congrArg u (Fin.ext (by simp; omega))


theorem ofAdd_ofNat_succ_ne_one (n : ℕ) : Multiplicative.ofAdd (Int.ofNat (n + 1)) ≠ 1 := by
  intro h
  have := congrArg Multiplicative.toAdd h
  simp at this
  omega

theorem ofAdd_negSucc_ne_one (n : ℕ) : Multiplicative.ofAdd (Int.negSucc n) ≠ 1 := by
  intro h
  have := congrArg Multiplicative.toAdd h
  simp at this

theorem sequencePair_evaluate_coordinate (ε : Diagram Q G v v) (w : Fin [x, z].length → V) :
    sequencePair x z e ((extension x z e M).evaluate (tensor (((leftCell Q x z v (G := G)).comp
      (tensor (identity _ G [x]) (inclusion (x := x) (z := z) (v := v) ε) :)).comp
        (leftCellInv Q x z v)) (identity _ G [z])) w) =
      coordinatePerm (M.evaluate ε) (sequencePair x z e w) := by
  rw [← (extension x z e M).evaluate_isomorphic (coordFirst_comp x z ε).isomorphic,
    Interpretation.evaluate_comp, Interpretation.evaluate_comp, Equiv.trans_apply,
    Equiv.trans_apply]
  funext k
  obtain ⟨t, rfl⟩ : ∃ t, Multiplicative.ofAdd t = k := ⟨Multiplicative.toAdd k, rfl⟩
  rw [coordinatePerm_apply]
  cases t with
  | ofNat n =>
    rw [sequencePair_ofNat, evaluate_shiftSecond_zero, Equiv.apply_symm_apply]
    cases n with
    | zero =>
      rw [cons_zero, show Multiplicative.ofAdd (Int.ofNat 0) = (1 : Multiplicative ℤ) from rfl,
        Function.update_self, show sequencePair x z e w 1 = e (w ⟨0, by simp⟩) 0 from rfl]
      funext i
      refine (evaluate_whisker_mid x z (extension x z e M) _ _ i.isLt).trans ?_
      rw [evaluate_inclusion]
      exact congrArg (fun f => M.evaluate ε f i) (funext fun j =>
        (evaluate_coordFirst_lt x z e M w (by have := j.isLt; omega)).trans
          (leftTable_apply_succ e _ j.isLt))
    | succ n =>
      rw [cons_succ, Function.update_of_ne (ofAdd_ofNat_succ_ne_one n), sequencePair_ofNat]
      refine congrArg (fun t => e t n) ((evaluate_whisker_zero x z (extension x z e M) _ _).trans
        ((evaluate_coordFirst_lt x z e M w (by omega)).trans (leftTable_apply_zero e _))) |>.trans
          ?_
      simp only [Equiv.apply_symm_apply]
  | negSucc n =>
    rw [sequencePair_negSucc, evaluate_shiftSecond_one, Function.update_of_ne
      (ofAdd_negSucc_ne_one n), sequencePair_negSucc]
    exact congrArg (fun t => e t n) ((evaluate_whisker_last x z (extension x z e M) _ _).trans
      (evaluate_coordFirst_last x z e M w))

def sequenceConj : Equiv.Perm (Multiplicative ℤ → (Fin v.length → V)) →*
    Equiv.Perm (Fin [x, z].length → V) where
  toFun f := (sequencePair x z e).trans (f.trans (sequencePair x z e).symm)
  map_one' := Equiv.ext fun w => by simp
  map_mul' f g := Equiv.ext fun w => by simp [Equiv.Perm.mul_apply]

omit [Inhabited V] in
theorem sequenceConj_injective : Function.Injective (sequenceConj x z e (V := V) (v := v)) := by
  intro f g h
  refine Equiv.ext fun y => ?_
  have := congrArg (fun p : Equiv.Perm (Fin [x, z].length → V) =>
    sequencePair x z e (p ((sequencePair x z e).symm y))) h
  simpa [sequenceConj] using this

theorem diagramAction_shiftLoop_inv {K : Type*} [Group K]
    (ρ : K →* Equiv.Perm (Fin v.length → V)) :
    (extension x z e M).diagramAction [x, z] (shiftLoop Q x z v)⁻¹ =
      sequenceConj x z e (restrictedWreath.productPerm ρ restrictedWreath.shift) := by
  rw [map_inv, shiftLoop, Diagram.Interpretation.diagramAction_of]
  refine Equiv.ext fun w => (sequencePair x z e).injective ?_
  change sequencePair x z e ((extension x z e M).evaluate (shiftDiagram Q x z v) w) = _
  rw [sequencePair_evaluate_shift x z e M ρ w]
  simp [sequenceConj]

theorem diagramAction_coordinate (hQ : ∀ r, Q.lhs r ≠ [] ∧ Q.rhs r ≠ [])
    (a : DiagramGroup Q G v) :
    (extension x z e M).diagramAction [x, z] (coordinate (x := x) (z := z) hQ 0 a) =
      sequenceConj x z e (coordinatePerm (M.diagramAction v a)) := by
  have h : ((extension x z e M).diagramAction [x, z]).comp (coordinate (x := x) (z := z) hQ 0) =
      (sequenceConj x z e).comp (coordinatePerm.comp (M.diagramAction v)) := by
    refine diagramGroup_hom_ext fun ε => ?_
    change (extension x z e M).diagramAction [x, z]
      (zHom hQ (reductionHom hQ (PresentedGroup.of ε))) = _
    rw [reductionHom_of, zHom_of, Diagram.Interpretation.diagramAction_of]
    simp only [MonoidHom.comp_apply, Diagram.Interpretation.diagramAction_of]
    refine Equiv.ext fun w => ?_
    rw [Equiv.symm_apply_eq]
    refine (sequencePair x z e).injective ?_
    rw [sequencePair_evaluate_coordinate]
    simp only [sequenceConj, MonoidHom.coe_mk, OneHom.coe_mk, Equiv.trans_apply,
      Equiv.apply_symm_apply]
    rw [← Equiv.Perm.mul_apply, ← map_mul, ← Equiv.Perm.inv_def, mul_inv_cancel, map_one,
      Equiv.Perm.one_apply]
  exact DFunLike.congr_fun h a


def conjugatedAction {K : Type*} [Group K] (ρ : K →* Equiv.Perm (Fin v.length → V)) :
    restrictedWreath K →* Equiv.Perm (Fin [x, z].length → V) :=
  (sequenceConj x z e).comp (restrictedWreath.productPerm ρ)

theorem diagramAction_comp_wreathHom (hQ : ∀ r, Q.lhs r ≠ [] ∧ Q.rhs r ≠ []) :
    ((extension x z e M).diagramAction [x, z]).comp (wreathHom (x := x) (z := z) hQ) =
      conjugatedAction x z e ((M.diagramAction v).comp (pictureProduct Q G .planar v).subtype) := by
  refine restrictedWreath.hom_ext (fun a => ?_) ?_
  · rw [MonoidHom.comp_apply, wreathHom_single_one, diagramAction_coordinate, conjugatedAction,
      MonoidHom.comp_apply, productPerm_single_one]
    rfl
  · rw [MonoidHom.comp_apply, wreathHom_shift, diagramAction_shiftLoop_inv x z e M
      ((M.diagramAction v).comp (pictureProduct Q G .planar v).subtype)]
    rfl

include e in
theorem wreathHom_injective (hQ : ∀ r, Q.lhs r ≠ [] ∧ Q.rhs r ≠ [])
    (hM : Function.Injective ((M.diagramAction v).comp (pictureProduct Q G .planar v).subtype))
    {x₀ x₁ : Fin v.length → V} (hx : x₀ ≠ x₁) :
    Function.Injective (wreathHom (x := x) (z := z) (v := v) hQ (G := G)) := by
  intro g h hgh
  apply restrictedWreath.productPerm_injective _ hM hx
  apply sequenceConj_injective x z e
  change conjugatedAction x z e _ g = conjugatedAction x z e _ h
  rw [← diagramAction_comp_wreathHom x z e M hQ, MonoidHom.comp_apply, MonoidHom.comp_apply, hgh]

theorem extension_injective (hR : Rigid Q x z v) [∀ s, Subsingleton (G s)]
    (hM : Function.Injective ((M.diagramAction v).comp (pictureProduct Q G .planar v).subtype))
    {x₀ x₁ : Fin v.length → V} (hx : x₀ ≠ x₁) :
    Function.Injective (((extension x z e M).diagramAction [x, z]).comp
      (pictureProduct (wreathPresentation Q x z v) G .planar [x, z]).subtype) := by
  rintro ⟨p, hp⟩ ⟨q, hq⟩ hpq
  rw [← range_wreathHom hR] at hp hq
  obtain ⟨g, rfl⟩ := hp
  obtain ⟨h, rfl⟩ := hq
  have hgh : g = h := by
    apply restrictedWreath.productPerm_injective _ hM hx
    apply sequenceConj_injective x z e
    change conjugatedAction x z e _ g = conjugatedAction x z e _ h
    rw [← diagramAction_comp_wreathHom x z e M hR.nonempty_sides, MonoidHom.comp_apply,
      MonoidHom.comp_apply]
    exact hpq
  subst hgh
  rfl

end Identification

end

end B0196
