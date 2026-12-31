module

public import B0196.Planar.Surjective
public import B0196.Pictures.Values
public import B0196.Wreath.ProductAction
public import Mathlib.Algebra.Group.Action.Option
public import Mathlib.Algebra.Group.Action.Pi
public import Mathlib.Algebra.Group.End
public import Mathlib.Data.Nat.Pairing

@[expose] public section

namespace B0196

open B0190.Statements B0190.Statements.Diagram Statements

namespace Planar

noncomputable section

variable {G : Letter → Type*} [∀ s, Group (G s)]

variable (G) in
abbrev Sequences : Type _ := ℕ → Option (G .y)

variable (G) in
def sequenceEquiv : Sequences G ≃ (ℕ → Sequences G) :=
  (Equiv.arrowCongr Nat.pairEquiv.symm (Equiv.refl _)).trans (Equiv.curry ℕ ℕ (Option (G .y)))

variable (G) in
def splitEquiv : Sequences G ≃ Sequences G × Sequences G where
  toFun v := (sequenceEquiv G v 0, (sequenceEquiv G).symm (fun k => sequenceEquiv G v (k + 1)))
  invFun q := (sequenceEquiv G).symm (fun k => if k = 0 then q.1 else sequenceEquiv G q.2 (k - 1))
  left_inv v := by
    have h : (fun k => if k = 0 then sequenceEquiv G v 0 else
        sequenceEquiv G ((sequenceEquiv G).symm (fun k => sequenceEquiv G v (k + 1))) (k - 1)) =
        sequenceEquiv G v := by
      funext k
      cases k with
      | zero => simp
      | succ k => simp
    simp only [h, Equiv.symm_apply_apply]
  right_inv q := by
    obtain ⟨q₁, q₂⟩ := q
    simp only [Equiv.apply_symm_apply, ite_true, Prod.mk.injEq, true_and]
    simp

variable (G) in
def leftTable : (Fin 1 → Sequences G) ≃ (Fin 2 → Sequences G) where
  toFun f i := if i.val = 0 then (splitEquiv G (f 0)).2 else (splitEquiv G (f 0)).1
  invFun g _ := (splitEquiv G).symm (g 1, g 0)
  left_inv f := by
    funext j
    obtain rfl := Fin.fin_one_eq_zero j
    simp
  right_inv g := by
    funext i
    fin_cases i <;> simp

variable (G) in
def rightTable : (Fin 1 → Sequences G) ≃ (Fin 2 → Sequences G) where
  toFun f i := if i.val = 0 then (splitEquiv G (f 0)).1 else (splitEquiv G (f 0)).2
  invFun g _ := (splitEquiv G).symm (g 0, g 1)
  left_inv f := by
    funext j
    obtain rfl := Fin.fin_one_eq_zero j
    simp
  right_inv g := by
    funext i
    fin_cases i <;> simp

variable (G) in
def valueAction : G .y →* Equiv.Perm (Sequences G) := MulAction.toPermHom (G .y) (Sequences G)

theorem valueAction_injective : Function.Injective (valueAction G) := by
  intro a b h
  have := congrArg (fun p : Equiv.Perm (Sequences G) => p (fun _ => some 1) 0) h
  simpa [valueAction] using this

variable (G) in
def interpretation : Interpretation wreathLetterPresentation G (Sequences G) where
  table r := match r with
    | .inner e => e.elim
    | .left => leftTable G
    | .right => rightTable G
  action s := match s with
    | .x => 1
    | .y => valueAction G
    | .z => 1

variable (G) in
def sequencePair : (Fin (word 0).length → Sequences G) ≃ (Multiplicative ℤ → Sequences G) where
  toFun w k := match Multiplicative.toAdd k with
    | Int.ofNat n => sequenceEquiv G (w ⟨0, by decide⟩) n
    | Int.negSucc n => sequenceEquiv G (w ⟨1, by decide⟩) n
  invFun y i := if i.val = 0 then
      (sequenceEquiv G).symm (fun n => y (Multiplicative.ofAdd (Int.ofNat n)))
    else (sequenceEquiv G).symm (fun n => y (Multiplicative.ofAdd (Int.negSucc n)))
  left_inv w := by
    funext i
    rcases i with ⟨_ | _ | k, hk⟩
    · exact (sequenceEquiv G).symm_apply_apply _
    · exact (sequenceEquiv G).symm_apply_apply _
    · exact absurd hk (by change ¬ k + 2 < 2; omega)
  right_inv y := by
    funext k
    obtain ⟨z, rfl⟩ : ∃ z, Multiplicative.ofAdd z = k := ⟨Multiplicative.toAdd k, rfl⟩
    cases z with
    | ofNat n => exact congrFun ((sequenceEquiv G).apply_symm_apply _) n
    | negSucc n => exact congrFun ((sequenceEquiv G).apply_symm_apply _) n

omit [∀ s, Group (G s)] in
theorem sequencePair_ofNat (w : Fin (word 0).length → Sequences G) (n : ℕ) :
    sequencePair G w (Multiplicative.ofAdd (Int.ofNat n)) =
      sequenceEquiv G (w ⟨0, by decide⟩) n := rfl

omit [∀ s, Group (G s)] in
theorem sequencePair_negSucc (w : Fin (word 0).length → Sequences G) (n : ℕ) :
    sequencePair G w (Multiplicative.ofAdd (Int.negSucc n)) =
      sequenceEquiv G (w ⟨1, by decide⟩) n := rfl

section Evaluations

variable (w : Fin (word 0).length → Sequences G)

theorem evaluate_leftStep_zero :
    (interpretation G).evaluate (leftStep G 0) w ⟨0, by decide⟩ =
      (sequenceEquiv G).symm (fun k => sequenceEquiv G (w ⟨0, by decide⟩) (k + 1)) := by
  have h := (Interpretation.evaluate_recast_elementary_apply (interpretation G) []
    (List.replicate 0 .y ++ [.z]) (.left, true) (leftStep_source 0) (leftStep_target 0) w).2.1 0
    (by decide)
  refine Eq.trans ?_ (h.trans ?_)
  · rfl
  · rfl

theorem evaluate_leftStep_one :
    (interpretation G).evaluate (leftStep G 0) w ⟨1, by decide⟩ =
      sequenceEquiv G (w ⟨0, by decide⟩) 0 := by
  have h := (Interpretation.evaluate_recast_elementary_apply (interpretation G) []
    (List.replicate 0 .y ++ [.z]) (.left, true) (leftStep_source 0) (leftStep_target 0) w).2.1 1
    (by decide)
  refine Eq.trans ?_ (h.trans ?_)
  · rfl
  · rfl

theorem evaluate_leftStep_two :
    (interpretation G).evaluate (leftStep G 0) w ⟨2, by decide⟩ = w ⟨1, by decide⟩ := by
  have h := (Interpretation.evaluate_recast_elementary_apply (interpretation G) []
    (List.replicate 0 .y ++ [.z]) (.left, true) (leftStep_source 0) (leftStep_target 0) w).2.2 0
    (by decide)
  refine Eq.trans ?_ (h.trans ?_)
  · rfl
  · rfl

theorem evaluate_rightStep_zero :
    (interpretation G).evaluate (rightStep G 0) w ⟨0, by decide⟩ = w ⟨0, by decide⟩ := by
  have h := (Interpretation.evaluate_recast_elementary_apply (interpretation G)
    (.x :: List.replicate 0 .y) [] (.right, true) (rightStep_source 0) (rightStep_target 0) w).1 0
    (by decide)
  refine Eq.trans ?_ (h.trans ?_)
  · rfl
  · rfl

theorem evaluate_rightStep_one :
    (interpretation G).evaluate (rightStep G 0) w ⟨1, by decide⟩ =
      sequenceEquiv G (w ⟨1, by decide⟩) 0 := by
  have h := (Interpretation.evaluate_recast_elementary_apply (interpretation G)
    (.x :: List.replicate 0 .y) [] (.right, true) (rightStep_source 0) (rightStep_target 0)
    w).2.1 0 (by decide)
  refine Eq.trans ?_ (h.trans ?_)
  · rfl
  · rfl

theorem evaluate_rightStep_two :
    (interpretation G).evaluate (rightStep G 0) w ⟨2, by decide⟩ =
      (sequenceEquiv G).symm (fun k => sequenceEquiv G (w ⟨1, by decide⟩) (k + 1)) := by
  have h := (Interpretation.evaluate_recast_elementary_apply (interpretation G)
    (.x :: List.replicate 0 .y) [] (.right, true) (rightStep_source 0) (rightStep_target 0)
    w).2.1 1 (by decide)
  refine Eq.trans ?_ (h.trans ?_)
  · rfl
  · rfl

end Evaluations

theorem evaluate_path_one :
    (interpretation G).evaluate (path G 1) = (interpretation G).evaluate (leftStep G 0) := by
  change (interpretation G).evaluate ((identity _ G (word 0)).comp (leftStep G 0)) = _
  rw [Interpretation.evaluate_comp, Interpretation.evaluate_identity, Equiv.refl_trans]

theorem evaluate_pathInv_one :
    (interpretation G).evaluate (pathInv G 1) =
      ((interpretation G).evaluate (leftStep G 0)).symm := by
  change (interpretation G).evaluate ((leftStepInv G 0).comp (identity _ G (word 0))) = _
  rw [Interpretation.evaluate_comp, Interpretation.evaluate_identity, Equiv.trans_refl]
  exact Interpretation.evaluate_eq_symm _ nonempty_sides (leftStep_comp_inv 0)

theorem evaluate_rightStepInv_zero :
    (interpretation G).evaluate (rightStepInv G 0) =
      ((interpretation G).evaluate (rightStep G 0)).symm :=
  Interpretation.evaluate_eq_symm _ nonempty_sides (rightStep_comp_inv 0)

omit [∀ s, Group (G s)] in
theorem tail_eq_of_symm_eq {u v : Sequences G}
    (h : (sequenceEquiv G).symm (fun k => sequenceEquiv G u (k + 1)) =
      (sequenceEquiv G).symm (fun k => sequenceEquiv G v (k + 1))) (k : ℕ) :
    sequenceEquiv G u (k + 1) = sequenceEquiv G v (k + 1) :=
  congrFun ((sequenceEquiv G).symm.injective h) k

theorem ofAdd_ofNat_succ_ne_one (n : ℕ) : Multiplicative.ofAdd (Int.ofNat (n + 1)) ≠ 1 := by
  intro h
  have := congrArg Multiplicative.toAdd h
  simp at this
  omega

theorem ofAdd_negSucc_ne_one (n : ℕ) : Multiplicative.ofAdd (Int.negSucc n) ≠ 1 := by
  intro h
  have := congrArg Multiplicative.toAdd h
  simp at this

theorem action_coordinateHom (a : G .y) (w : Fin (word 0).length → Sequences G) :
    sequencePair G ((interpretation G).diagramAction (word 0) (coordinateHom G 0 a) w) =
      restrictedWreath.productPerm (valueAction G) (restrictedWreath.single 1 a)
        (sequencePair G w) := by
  have hw : (interpretation G).diagramAction (word 0) (coordinateHom G 0 a) w =
      ((interpretation G).evaluate (leftStep G 0)).symm
        (((interpretation G).evaluate
          (straight G wreathLetterPresentation (word 1) (labelling 1 (Pi.mulSingle 1 a)))).symm
          ((interpretation G).evaluate (leftStep G 0) w)) := by
    rw [show coordinateHom G 0 a = labelLoop G 1 (Pi.mulSingle 1 a) from rfl, labelLoop_apply,
      loop, Diagram.Interpretation.diagramAction_of,
      Interpretation.evaluate_comp, Interpretation.evaluate_comp, evaluate_path_one,
      evaluate_pathInv_one]
    simp
  set w' := (interpretation G).diagramAction (word 0) (coordinateHom G 0 a) w
  have hE : (interpretation G).evaluate (leftStep G 0) w' =
      ((interpretation G).evaluate
        (straight G wreathLetterPresentation (word 1) (labelling 1 (Pi.mulSingle 1 a)))).symm
        ((interpretation G).evaluate (leftStep G 0) w) := by
    rw [hw, Equiv.apply_symm_apply]
  have c0 := congrFun hE ⟨0, by decide⟩
  have c1 := congrFun hE ⟨1, by decide⟩
  have c2 := congrFun hE ⟨2, by decide⟩
  rw [Interpretation.evaluate_straight_symm] at c0 c1 c2
  rw [evaluate_leftStep_zero, evaluate_leftStep_zero] at c0
  rw [evaluate_leftStep_one, evaluate_leftStep_one] at c1
  rw [evaluate_leftStep_two, evaluate_leftStep_two] at c2
  have c0' := tail_eq_of_symm_eq c0
  have c1' : sequenceEquiv G (w' ⟨0, by decide⟩) 0 =
      a • sequenceEquiv G (w ⟨0, by decide⟩) 0 := by
    rw [c1]
    show valueAction G ((Pi.mulSingle (1 : ℕ) a : ℕ → G .y) 1)
      (sequenceEquiv G (w ⟨0, by decide⟩) 0) = _
    rw [Pi.mulSingle_eq_same]
    rfl
  funext k
  obtain ⟨z, rfl⟩ : ∃ z, Multiplicative.ofAdd z = k := ⟨Multiplicative.toAdd k, rfl⟩
  rw [restrictedWreath.productPerm_apply, restrictedWreath.single_left,
    restrictedWreath.single_right, inv_one, one_mul]
  cases z with
  | ofNat n =>
    rw [sequencePair_ofNat, sequencePair_ofNat]
    cases n with
    | zero =>
      rw [c1']
      show _ = valueAction G ((Pi.mulSingle (1 : Multiplicative ℤ) a : Multiplicative ℤ → G .y) 1) _
      rw [Pi.mulSingle_eq_same]
      rfl
    | succ n =>
      rw [Pi.mulSingle_eq_of_ne (ofAdd_ofNat_succ_ne_one n), map_one]
      exact c0' n
  | negSucc n =>
    rw [sequencePair_negSucc, sequencePair_negSucc,
      Pi.mulSingle_eq_of_ne (ofAdd_negSucc_ne_one n), map_one]
    exact congrArg (fun t => sequenceEquiv G t n) c2

theorem action_shiftLoop (w : Fin (word 0).length → Sequences G) :
    sequencePair G ((interpretation G).diagramAction (word 0) (shiftLoop G) w) =
      restrictedWreath.productPerm (valueAction G) restrictedWreath.shift
        (sequencePair G w) := by
  have hw : (interpretation G).diagramAction (word 0) (shiftLoop G) w =
      ((interpretation G).evaluate (leftStep G 0)).symm
        ((interpretation G).evaluate (rightStep G 0) w) := by
    rw [shiftLoop, loop, show pathInv G 0 = identity _ G (word 0) from rfl,
      Diagram.Interpretation.diagramAction_of,
      Interpretation.evaluate_comp, Interpretation.evaluate_comp, evaluate_path_one,
      evaluate_rightStepInv_zero, Interpretation.evaluate_identity]
    simp
  set w' := (interpretation G).diagramAction (word 0) (shiftLoop G) w
  have hE : (interpretation G).evaluate (leftStep G 0) w' =
      (interpretation G).evaluate (rightStep G 0) w := by
    rw [hw, Equiv.apply_symm_apply]
  have c0 := congrFun hE ⟨0, by decide⟩
  have c1 := congrFun hE ⟨1, by decide⟩
  have c2 := congrFun hE ⟨2, by decide⟩
  rw [evaluate_leftStep_zero, evaluate_rightStep_zero] at c0
  rw [evaluate_leftStep_one, evaluate_rightStep_one] at c1
  rw [evaluate_leftStep_two, evaluate_rightStep_two] at c2
  have c0' (k : ℕ) : sequenceEquiv G (w' ⟨0, by decide⟩) (k + 1) =
      sequenceEquiv G (w ⟨0, by decide⟩) k := by
    have h := congrArg (sequenceEquiv G) c0
    rw [Equiv.apply_symm_apply] at h
    exact congrFun h k
  have c2' (k : ℕ) : sequenceEquiv G (w' ⟨1, by decide⟩) k =
      sequenceEquiv G (w ⟨1, by decide⟩) (k + 1) := by
    rw [c2, Equiv.apply_symm_apply]
  funext k
  obtain ⟨z, rfl⟩ : ∃ z, Multiplicative.ofAdd z = k := ⟨Multiplicative.toAdd k, rfl⟩
  rw [restrictedWreath.productPerm_apply, restrictedWreath.shift, restrictedWreath.shiftHom_left,
    restrictedWreath.shiftHom_right, Pi.one_apply, map_one, Equiv.Perm.coe_one, id_eq,
    ← ofAdd_neg, ← ofAdd_add]
  cases z with
  | ofNat n =>
    rw [sequencePair_ofNat]
    cases n with
    | zero =>
      rw [show -1 + Int.ofNat 0 = Int.negSucc 0 from rfl, sequencePair_negSucc]
      exact c1
    | succ n =>
      rw [show -1 + Int.ofNat (n + 1) = Int.ofNat n by
        rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast]; push_cast; ring, sequencePair_ofNat]
      exact c0' n
  | negSucc n =>
    rw [sequencePair_negSucc, show -1 + Int.negSucc n = Int.negSucc (n + 1) by
      rw [Int.negSucc_eq, Int.negSucc_eq]; push_cast; ring, sequencePair_negSucc]
    exact c2' n

variable (G) in
def conjugatedAction :
    restrictedWreath (G .y) →* Equiv.Perm (Fin (word 0).length → Sequences G) where
  toFun g := (sequencePair G).trans
    ((restrictedWreath.productPerm (valueAction G) g).trans (sequencePair G).symm)
  map_one' := Equiv.ext fun w => by simp
  map_mul' g h := Equiv.ext fun w => by simp [Equiv.Perm.mul_apply]

theorem conjugatedAction_injective : Function.Injective (conjugatedAction G) := by
  intro g h hgh
  apply restrictedWreath.productPerm_injective (valueAction G) valueAction_injective
    (x₀ := fun _ => none) (x₁ := fun _ => some 1) (fun e => by simpa using congrFun e 0)
  refine Equiv.ext fun y => ?_
  obtain ⟨w, rfl⟩ := (sequencePair G).surjective y
  have := congrArg (fun p : Equiv.Perm _ => sequencePair G (p w)) hgh
  simpa [conjugatedAction] using this

theorem diagramAction_comp_wreathHom :
    ((interpretation G).diagramAction (word 0)).comp (wreathHom G) = conjugatedAction G := by
  refine restrictedWreath.hom_ext (fun a => ?_) ?_
  · refine Equiv.ext fun w => (sequencePair G).injective ?_
    rw [MonoidHom.comp_apply, wreathHom_single_one, action_coordinateHom]
    exact (Equiv.apply_symm_apply _ _).symm
  · refine Equiv.ext fun w => (sequencePair G).injective ?_
    rw [MonoidHom.comp_apply, wreathHom_shift, action_shiftLoop]
    exact (Equiv.apply_symm_apply _ _).symm

theorem wreathHom_injective : Function.Injective (wreathHom G) := by
  intro g h hgh
  apply conjugatedAction_injective (G := G)
  rw [← diagramAction_comp_wreathHom, MonoidHom.comp_apply, MonoidHom.comp_apply, hgh]

end

end Planar

end B0196
