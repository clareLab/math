module

public import B0196.Identification.Words
public import B0196.Wreath.Lift
public import B0190.Pictures.Relations

@[expose] public section

namespace B0196

open B0190.Statements B0190.Statements.Diagram Statements

noncomputable section

namespace Identification

variable {α : Type*} {G : α → Type*} [∀ s, Group (G s)]

section Generic

variable {P P' : Presentation α} {a b : List α}

theorem commute_of_generators {K : Type*} [Group K] (f : DiagramGroup P G a →* K) (y : K)
    (h : ∀ Δ, Commute (f (PresentedGroup.of Δ)) y) (g : DiagramGroup P G a) :
    Commute (f g) y := by
  have e : (MulAut.conj y).toMonoidHom.comp f = f := diagramGroup_hom_ext fun Δ => by
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    rw [← (h Δ).eq, mul_inv_cancel_right]
  have k := DFunLike.congr_fun e g
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at k
  exact (mul_inv_eq_iff_eq_mul.mp k).symm

theorem commute_of_generators₂ {K : Type*} [Group K] (f : DiagramGroup P G a →* K)
    (f' : DiagramGroup P' G b →* K)
    (h : ∀ Δ Γ, Commute (f (PresentedGroup.of Δ)) (f' (PresentedGroup.of Γ)))
    (g : DiagramGroup P G a) (g' : DiagramGroup P' G b) : Commute (f g) (f' g') :=
  (commute_of_generators f' (f g) (fun Γ =>
    (commute_of_generators f (f' (PresentedGroup.of Γ)) (fun Δ => h Δ Γ) g).symm) g').symm

variable (hn : ∀ r, P.lhs r ≠ [] ∧ P.rhs r ≠ [])

def rightTensorHom (a c : List α) : DiagramGroup P G a →* DiagramGroup P G (a ++ c) :=
  functorHom hn (fun S => tensor S (identity P G c)) (fun _ _ h => Reduces.tensor_left h _)
    (fun Δ Γ _ h => (Reduces.iso (tensor_comp_left Δ Γ c).equivalent).trans
      (.iso (B0196.Equivalent.tensor (IsComposite.equivalent h)
        (.refl _))))

theorem rightTensorHom_of (a c : List α) (S : Diagram P G a a) :
    rightTensorHom hn a c (PresentedGroup.of S) = PresentedGroup.of (tensor S (identity P G c)) :=
  functorHom_of _ _ _ _ _

end Generic

section Wreath

variable {Q : Presentation α} {x z : α} {v : List α}
variable (hQ : ∀ r, Q.lhs r ≠ [] ∧ Q.rhs r ≠ [])

def leftInclusionHom :
    DiagramGroup Q G v →* DiagramGroup (wreathPresentation Q x z v) G ([x] ++ v) :=
  functorHom (nonempty_sides Q x z v hQ)
    (fun ε => tensor (identity _ G [x]) (inclusion ε))
    (fun _ _ h => Reduces.tensor_right _ (Reduces.inclusion h))
    (fun Δ Γ _ h => (Reduces.iso (tensor_comp_right [x] _ _).equivalent).trans
      (.iso (B0196.Equivalent.tensor (.refl _)
        ((inclusion_comp Δ Γ).symm.trans (Equivalent.inclusion (IsComposite.equivalent h))))))

theorem leftInclusionHom_of (ε : Diagram Q G v v) :
    leftInclusionHom (x := x) (z := z) hQ (PresentedGroup.of ε) =
      PresentedGroup.of (tensor (identity _ G [x]) (inclusion ε)) :=
  functorHom_of _ _ _ _ _

def cellChange : DiagramGroup (wreathPresentation Q x z v) G (x :: v) →*
    DiagramGroup (wreathPresentation Q x z v) G [x] :=
  changeBaseHom (leftCell Q x z v) (leftCellInv Q x z v) (nonempty_sides Q x z v hQ)
    (leftCellInv_comp Q x z v)

theorem cellChange_of (S : Diagram (wreathPresentation Q x z v) G (x :: v) (x :: v)) :
    cellChange hQ (PresentedGroup.of S) =
      PresentedGroup.of (((leftCell Q x z v).comp S).comp (leftCellInv Q x z v)) :=
  changeBaseHom_of _ _ _ _ _

def liftHom : DiagramGroup (wreathPresentation Q x z v) G [x] →*
    DiagramGroup (wreathPresentation Q x z v) G [x] :=
  (cellChange hQ).comp (rightTensorHom (nonempty_sides Q x z v hQ) [x] v)

def reductionHom : DiagramGroup Q G v →* DiagramGroup (wreathPresentation Q x z v) G [x] :=
  (cellChange hQ).comp (leftInclusionHom hQ)

def zHom : DiagramGroup (wreathPresentation Q x z v) G [x] →*
    DiagramGroup (wreathPresentation Q x z v) G [x, z] :=
  rightTensorHom (nonempty_sides Q x z v hQ) [x] [z]

def liftIter : ℕ → (DiagramGroup (wreathPresentation Q x z v) G [x] →*
    DiagramGroup (wreathPresentation Q x z v) G [x])
  | 0 => MonoidHom.id _
  | k + 1 => (liftHom hQ).comp (liftIter k)

def coordinate (k : ℕ) : DiagramGroup Q G v →* DiagramGroup (wreathPresentation Q x z v) G [x, z] :=
  (zHom hQ).comp ((liftIter hQ k).comp (reductionHom hQ))

theorem zHom_of (T : Diagram (wreathPresentation Q x z v) G [x] [x]) :
    zHom hQ (PresentedGroup.of T) = PresentedGroup.of (tensor T (identity _ G [z])) :=
  rightTensorHom_of _ [x] [z] T

theorem liftHom_of (T : Diagram (wreathPresentation Q x z v) G [x] [x]) :
    liftHom hQ (PresentedGroup.of T) = PresentedGroup.of (((leftCell Q x z v (G := G)).comp
      (tensor T (identity _ G v))).comp (leftCellInv Q x z v)) :=
  (congrArg (cellChange hQ) (rightTensorHom_of (nonempty_sides Q x z v hQ) [x] v T)).trans
    (cellChange_of hQ _)

theorem reductionHom_of (ε : Diagram Q G v v) :
    reductionHom (x := x) (z := z) hQ (PresentedGroup.of ε) =
      PresentedGroup.of (((leftCell Q x z v (G := G)).comp
        (tensor (identity _ G [x]) (inclusion ε))).comp (leftCellInv Q x z v)) :=
  (congrArg (cellChange hQ) (leftInclusionHom_of hQ ε)).trans (cellChange_of hQ _)

theorem commute_reductionHom_liftHom (a : DiagramGroup Q G v)
    (S : DiagramGroup (wreathPresentation Q x z v) G [x]) :
    Commute (reductionHom hQ a) (liftHom hQ S) := by
  refine commute_of_generators₂ (reductionHom hQ) (liftHom hQ) (fun ε T => ?_) a S
  have hc : Commute (leftInclusionHom (x := x) (z := z) hQ (PresentedGroup.of ε))
      (rightTensorHom (nonempty_sides Q x z v hQ) [x] v (PresentedGroup.of T)) := by
    rw [leftInclusionHom_of, rightTensorHom_of]
    change _ * _ = _ * _
    rw [(isComposite_comp _ _).of_mul, (isComposite_comp _ _).of_mul]
    refine ((Reduces.iso ((interchange_right T (inclusion ε)).trans
      (interchange_left T (inclusion ε)).symm).equivalent).of_eq
        (nonempty_sides Q x z v hQ))
  exact hc.map (cellChange hQ)

variable (Q x z v) in
def rightStep : Diagram (wreathPresentation Q x z v) G [x, z] (x :: (v ++ [z])) :=
  (tensor (identity _ G [x]) (rightCell Q x z v) :)

variable (Q x z v) in
def leftStepInv : Diagram (wreathPresentation Q x z v) G (x :: (v ++ [z])) [x, z] :=
  (tensor (leftCellInv Q x z v) (identity _ G [z]) :)

variable (Q x z v) in
def shiftDiagram : Diagram (wreathPresentation Q x z v) G [x, z] [x, z] :=
  (rightStep Q x z v).comp (leftStepInv Q x z v)

variable (Q x z v) in
def shiftLoop : DiagramGroup (wreathPresentation Q x z v) G [x, z] :=
  PresentedGroup.of (shiftDiagram Q x z v)

include hQ in
theorem shift_relation (T : Diagram (wreathPresentation Q x z v) G [x] [x]) :
    (PresentedGroup.of ((tensor T (identity _ G [z])).comp (shiftDiagram Q x z v)) :
      DiagramGroup (wreathPresentation Q x z v) G [x, z]) =
    PresentedGroup.of ((shiftDiagram Q x z v).comp
      (tensor (((leftCell Q x z v (G := G)).comp (tensor T (identity _ G v))).comp
        (leftCellInv Q x z v (G := G))) (identity _ G [z]) :)) := by
  set rc := rightCell Q x z v (G := G)
  set lc := leftCell Q x z v (G := G)
  set lci := leftCellInv Q x z v (G := G)
  set R := (tensor (identity _ G [x]) rc :)
  set A := (tensor (tensor T (identity _ G v)) (identity _ G [z]) :)
  set A' := (tensor T (identity _ G (v ++ [z])) :)
  set B := (tensor lci (identity _ G [z]) :)
  set E := (tensor lc (identity _ G [z]) :)
  set L := (tensor ((lc.comp (tensor T (identity _ G v))).comp lci) (identity _ G [z]) :)
  have hS : shiftDiagram Q x z v (G := G) = R.comp B := rfl
  rw [hS]
  have hAA : HEquivalent A A' :=
    (tensor_assoc _ _ _).trans ((HEquivalent.refl _).tensor (hEquivalent_tensor_identity v [z]))
  have hL : HEquivalent ((tensor T (identity _ G [z])).comp (R.comp B)) ((R.comp A').comp B) :=
    (hEquivalent_comp_assoc _ R B).symm.trans ((interchange T rc).comp (HEquivalent.refl B))
  have h1 : HEquivalent L ((E.comp A).comp B) :=
    (tensor_comp_left _ _ _).symm.trans ((tensor_comp_left _ _ _).symm.comp (HEquivalent.refl B))
  have h2 : HEquivalent (R.comp (A.comp B)) ((R.comp A').comp B) :=
    (hEquivalent_comp_assoc R A B).symm.trans (((HEquivalent.refl R).comp hAA).comp
      (HEquivalent.refl B))
  have h3 : HEquivalent ((R.comp B).comp L) ((R.comp B).comp (E.comp (A.comp B))) :=
    (HEquivalent.refl _).comp (h1.trans (hEquivalent_comp_assoc E A B))
  have hR : ((R.comp B).comp L).Reduces ((R.comp A').comp B) :=
    (Reduces.iso h3.equivalent).trans
      ((reduces_four (tensor_right_cancel (leftCellInv_comp Q x z v) [z])).trans
        (.iso h2.equivalent))
  exact ((Reduces.iso hL.equivalent).of_eq (nonempty_sides Q x z v hQ)).trans
    (hR.of_eq (nonempty_sides Q x z v hQ)).symm

theorem zHom_mul_shiftLoop (S : DiagramGroup (wreathPresentation Q x z v) G [x]) :
    zHom hQ S * shiftLoop Q x z v (G := G) =
      shiftLoop Q x z v (G := G) * zHom hQ (liftHom hQ S) := by
  have e : ((zHom hQ).comp (MonoidHom.id _) : DiagramGroup (wreathPresentation Q x z v) G [x] →*
      DiagramGroup (wreathPresentation Q x z v) G [x, z]) =
      (MulAut.conj (shiftLoop Q x z v (G := G))).toMonoidHom.comp
        ((zHom hQ).comp (liftHom hQ)) := by
    refine diagramGroup_hom_ext fun T => ?_
    simp only [MonoidHom.comp_apply, MonoidHom.id_apply, MulEquiv.coe_toMonoidHom,
      MulAut.conj_apply]
    rw [eq_mul_inv_iff_mul_eq]
    rw [liftHom_of, zHom_of, zHom_of, shiftLoop]
    rw [(isComposite_comp _ _).of_mul, (isComposite_comp _ _).of_mul]
    exact shift_relation hQ T
  have k := DFunLike.congr_fun e S
  simp only [MonoidHom.comp_apply, MonoidHom.id_apply, MulEquiv.coe_toMonoidHom,
    MulAut.conj_apply] at k
  rw [k]
  group

theorem conj_coordinate (k : ℕ) (a : DiagramGroup Q G v) :
    (shiftLoop Q x z v (G := G))⁻¹ * coordinate hQ k a * ((shiftLoop Q x z v (G := G))⁻¹)⁻¹ =
      coordinate hQ (k + 1) a := by
  have h := zHom_mul_shiftLoop (x := x) (z := z) hQ (liftIter hQ k (reductionHom hQ a))
  change _ * zHom hQ (liftIter hQ k (reductionHom hQ a)) * _ =
    zHom hQ (liftHom hQ (liftIter hQ k (reductionHom hQ a)))
  rw [inv_inv, mul_assoc, h, inv_mul_cancel_left]

theorem pow_conj_coordinate (m : ℕ) (a : DiagramGroup Q G v) :
    (shiftLoop Q x z v (G := G))⁻¹ ^ m * coordinate hQ 0 a *
      ((shiftLoop Q x z v (G := G))⁻¹ ^ m)⁻¹ = coordinate hQ m a := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', ← conj_coordinate, ← ih]
    group

theorem commute_coordinate {k : ℕ} (hk : 1 ≤ k) (a b : DiagramGroup Q G v) :
    Commute (coordinate (x := x) (z := z) hQ 0 a) (coordinate hQ k b) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  exact (commute_reductionHom_liftHom hQ a (liftIter hQ j (reductionHom hQ b))).map (zHom hQ)

theorem commute_conj_coordinate (a b : DiagramGroup Q G v) (m : ℤ) (hm : m ≠ 0) :
    Commute (coordinate (x := x) (z := z) hQ 0 a)
      ((shiftLoop Q x z v (G := G))⁻¹ ^ m * coordinate hQ 0 b *
        ((shiftLoop Q x z v (G := G))⁻¹ ^ m)⁻¹) := by
  obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg m
  · rw [zpow_natCast, pow_conj_coordinate]
    exact commute_coordinate hQ (by omega) a b
  · rw [← Commute.conj_iff ((shiftLoop Q x z v (G := G))⁻¹ ^ k)]
    have e : (shiftLoop Q x z v (G := G))⁻¹ ^ k * ((shiftLoop Q x z v (G := G))⁻¹ ^ (-(k : ℤ)) *
        coordinate hQ 0 b * ((shiftLoop Q x z v (G := G))⁻¹ ^ (-(k : ℤ)))⁻¹) *
          ((shiftLoop Q x z v (G := G))⁻¹ ^ k)⁻¹ = coordinate hQ 0 b := by
      rw [zpow_neg, zpow_natCast]
      group
    rw [e, pow_conj_coordinate]
    exact (commute_coordinate hQ (by omega) b a).symm

def wreathHom : restrictedWreath (pictureProduct Q G .planar v) →*
    DiagramGroup (wreathPresentation Q x z v) G [x, z] :=
  restrictedWreath.lift (φ := (coordinate hQ 0).comp (pictureProduct Q G .planar v).subtype)
    (τ := (shiftLoop Q x z v (G := G))⁻¹) (fun a b m hm =>
      commute_conj_coordinate hQ (a : DiagramGroup Q G v) (b : DiagramGroup Q G v) m hm)

theorem wreathHom_single_one (a : pictureProduct Q G .planar v) :
    wreathHom (x := x) (z := z) hQ (restrictedWreath.single 1 a) =
      coordinate hQ 0 (a : DiagramGroup Q G v) :=
  restrictedWreath.lift_single_one _ a

theorem wreathHom_shift :
    wreathHom (x := x) (z := z) hQ restrictedWreath.shift = (shiftLoop Q x z v (G := G))⁻¹ :=
  restrictedWreath.lift_shift _

theorem wreathHom_single (k : ℕ) (a : pictureProduct Q G .planar v) :
    wreathHom (x := x) (z := z) hQ (restrictedWreath.single (Multiplicative.ofAdd (k : ℤ)) a) =
      coordinate hQ k (a : DiagramGroup Q G v) := by
  refine (restrictedWreath.lift_single _ _ _).trans ?_
  rw [restrictedWreath.conjugates_apply, toAdd_ofAdd, zpow_natCast]
  exact pow_conj_coordinate hQ k (a : DiagramGroup Q G v)

end Wreath

end Identification

end

end B0196
