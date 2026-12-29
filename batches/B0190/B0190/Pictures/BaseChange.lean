module

public import B0190.Pictures.Relations

@[expose] public section

namespace B0190.Statements

noncomputable section

namespace Diagram

variable {α : Type*} {P : Presentation α} {G : α → Type*} [∀ x, Group (G x)]
  {a b c d : List α}

variable (Δ : Diagram P G a b) (Γ : Diagram P G b a)

def changeBase (L : Diagram P G b b) : Diagram P G a a :=
  (Δ.comp L).comp Γ

theorem changeBase_reduces {L L' : Diagram P G b b} (h : L.Reduces L') :
    (changeBase Δ Γ L).Reduces (changeBase Δ Γ L') :=
  (h.comp_left Δ).comp_right Γ

theorem changeBase_comp {L K T : Diagram P G b b} (ht : L.IsComposite K T)
    (h : (Γ.comp Δ).Reduces (identity P G b)) :
    ((changeBase Δ Γ L).comp (changeBase Δ Γ K)).Reduces (changeBase Δ Γ T) := by
  unfold changeBase
  refine Reduces.trans (.iso ((Equivalent.refl _).comp (comp_assoc _ _ _))) ?_
  refine Reduces.trans (reduces_four h) ?_
  refine Reduces.trans (.iso (comp_assoc _ _ _).symm) ?_
  exact .iso (((comp_assoc Δ L K).trans ((Equivalent.refl Δ).comp ht.equivalent)).comp
    (.refl Γ))

def loopGenerator (L : Diagram P G b b) : DiagramGroup P G a :=
  PresentedGroup.of (changeBase Δ Γ L)

variable (hn : ∀ r, P.lhs r ≠ [] ∧ P.rhs r ≠ [])
  (h : (Γ.comp Δ).Reduces (identity P G b))

include hn h in
theorem lift_loopGenerator (w : FreeGroup (Diagram P G b b)) (hw : w ∈ diagramRelations P G b) :
    FreeGroup.lift (loopGenerator Δ Γ) w = 1 := by
  rcases hw with ⟨L, K, hLK, rfl⟩ | ⟨L, K, T, ht, rfl⟩
  · have hh : L.Reduces K :=
      hLK.elim (fun h => .iso h.equivalent) (fun h => .delete h.contracts)
    simp only [map_mul, map_inv, FreeGroup.lift_apply_of, loopGenerator,
      (changeBase_reduces Δ Γ hh).of_eq hn, mul_inv_cancel]
  · simp only [map_mul, map_inv, FreeGroup.lift_apply_of, loopGenerator,
      (isComposite_comp _ _).of_mul, (changeBase_comp Δ Γ ht h).of_eq hn, mul_inv_cancel]

def changeBaseHom (hn : ∀ r, P.lhs r ≠ [] ∧ P.rhs r ≠ [])
    (h : (Γ.comp Δ).Reduces (identity P G b)) : DiagramGroup P G b →* DiagramGroup P G a :=
  PresentedGroup.toGroup (f := loopGenerator Δ Γ) (lift_loopGenerator Δ Γ hn h)

theorem changeBaseHom_of (L : Diagram P G b b) :
    changeBaseHom Δ Γ hn h (PresentedGroup.of L) = PresentedGroup.of (changeBase Δ Γ L) :=
  PresentedGroup.toGroup.of _

theorem of_identity : (PresentedGroup.of (identity P G a) : DiagramGroup P G a) = 1 :=
  congrArg Subtype.val (map_one (straightHom P G a .braided))

theorem changeBaseHom_comp (k : (Δ.comp Γ).Reduces (identity P G a)) :
    (changeBaseHom Δ Γ hn h).comp (changeBaseHom Γ Δ hn k) = MonoidHom.id _ := by
  apply PresentedGroup.ext
  intro L
  change changeBaseHom Δ Γ hn h (changeBaseHom Γ Δ hn k (PresentedGroup.of L)) =
    PresentedGroup.of L
  rw [changeBaseHom_of, changeBaseHom_of]
  have hr : (changeBase Δ Γ (changeBase Γ Δ L)).Reduces (L.comp (identity P G a)) := by
    unfold changeBase
    refine Reduces.trans (.iso ((comp_assoc _ _ _).symm.comp (.refl _))) ?_
    have ht : (Δ.comp (Γ.comp L)).Reduces L :=
      .trans (.iso (comp_assoc _ _ _).symm) ((k.comp_right L).trans (.iso (identity_comp L)))
    refine Reduces.trans ((ht.comp_right Δ).comp_right Γ) ?_
    exact .trans (.iso (comp_assoc _ _ _)) (k.comp_left L)
  rw [hr.of_eq hn, ← (isComposite_comp L _).of_mul, of_identity, mul_one]

theorem changeBaseHom_mapsTo {g : Geometry} (hΔ : Δ.Readable g) (hΓ : Γ.Readable g) :
    pictureProduct P G g b ≤ (pictureProduct P G g a).comap (changeBaseHom Δ Γ hn h) := by
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨L, hL, rfl⟩
  change changeBaseHom Δ Γ hn h (PresentedGroup.of L) ∈ pictureProduct P G g a
  rw [changeBaseHom_of]
  exact Subgroup.subset_closure ⟨_, (hΔ.comp hL).comp hΓ, rfl⟩

def pictureEquiv (hn : ∀ r, P.lhs r ≠ [] ∧ P.rhs r ≠ [])
    (h : (Γ.comp Δ).Reduces (identity P G b)) (k : (Δ.comp Γ).Reduces (identity P G a))
    {g : Geometry} (hΔ : Δ.Readable g) (hΓ : Γ.Readable g) :
    pictureProduct P G g b ≃* pictureProduct P G g a where
  toFun x := ⟨changeBaseHom Δ Γ hn h x, changeBaseHom_mapsTo Δ Γ hn h hΔ hΓ x.property⟩
  invFun y := ⟨changeBaseHom Γ Δ hn k y, changeBaseHom_mapsTo Γ Δ hn k hΓ hΔ y.property⟩
  left_inv x := Subtype.ext (DFunLike.congr_fun (changeBaseHom_comp Γ Δ hn k h) x.val)
  right_inv y := Subtype.ext (DFunLike.congr_fun (changeBaseHom_comp Δ Γ hn h k) y.val)
  map_mul' x y := Subtype.ext (map_mul (changeBaseHom Δ Γ hn h) x.val y.val)

end Diagram

end

end B0190.Statements
