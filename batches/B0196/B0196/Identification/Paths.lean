module

public import B0196.Pictures.Inclusion
public import B0196.Pictures.Whisker
public import B0196.Pictures.Functor
public import B0190.Pictures.Inverse

@[expose] public section

namespace B0196

open B0190.Statements B0190.Statements.Diagram Statements

noncomputable section

namespace Identification

variable {α : Type*} {G : α → Type*} [∀ s, Group (G s)]

section Cancellation

variable {P : Presentation α} {a a' : List α}

theorem incidence_elementary_cell (p s : List α) (q : P.Name × Bool)
    (u w : Fin (elementary p s P G q).cells → Colours G) (X Y : Colours G)
    (h : (elementary p s P G q).Incidence u w X Y) (j : Fin (elementary p s P G q).cells) :
    (∀ i < p.length, X i = Y i) ∧ (∀ i < (P.input q).length, X (p.length + i) = w j i) ∧
      (∀ i < (P.output q).length, u j i = Y (p.length + i)) ∧
      (∀ i < s.length, X (p.length + (P.input q).length + i) =
        Y (p.length + (P.output q).length + i)) := by
  have he : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  subst j
  exact incidence_elementary P G p s q h

theorem elementary_comp_reverse (p s : List α) (r : P.Name) :
    ((elementary p s P G (r, true)).comp (elementary p s P G (r, false))).Reduces
      (identity P G (p ++ P.input (r, true) ++ s)) :=
  .delete (elementary_cancellation P G p s (r, true) (r, false) rfl rfl rfl
    (elementary p s P G (r, false)) rfl (fun _ => rfl) (incidence_elementary_cell p s _))

theorem elementary_reverse_comp (p s : List α) (r : P.Name) :
    ((elementary p s P G (r, false)).comp (elementary p s P G (r, true))).Reduces
      (identity P G (p ++ P.output (r, true) ++ s)) :=
  .delete (elementary_cancellation P G p s (r, false) (r, true) rfl rfl rfl
    (elementary p s P G (r, true)) rfl (fun _ => rfl) (incidence_elementary_cell p s _))

theorem recast_identity (h : a = a') : recast (identity P G a) h h = identity P G a' := by
  subst h
  rfl

theorem recast_cancel {b b' : List α} {Δ : Diagram P G a b} {Γ : Diagram P G b a}
    (h : (Δ.comp Γ).Reduces (identity P G a)) (ha : a = a') (hb : b = b') :
    ((recast Δ ha hb).comp (recast Γ hb ha)).Reduces (identity P G a') := by
  subst ha hb
  exact h

theorem tensor_right_cancel {b : List α} {Δ : Diagram P G a b} {Γ : Diagram P G b a}
    (h : (Δ.comp Γ).Reduces (identity P G a)) (c : List α) :
    ((tensor Δ (identity P G c)).comp (tensor Γ (identity P G c))).Reduces
      (identity P G (a ++ c)) :=
  (Reduces.iso (tensor_comp_left Δ Γ c).equivalent).trans
    ((Reduces.tensor_left h _).trans (.iso (tensor_identity a c)))

theorem tensor_left_cancel {b : List α} {Δ : Diagram P G a b} {Γ : Diagram P G b a}
    (h : (Δ.comp Γ).Reduces (identity P G a)) (c : List α) :
    ((tensor (identity P G c) Δ).comp (tensor (identity P G c) Γ)).Reduces
      (identity P G (c ++ a)) :=
  (Reduces.iso (tensor_comp_right c Δ Γ).equivalent).trans
    ((Reduces.tensor_right _ h).trans (.iso (tensor_identity c a)))

end Cancellation

section Cells

variable (Q : Presentation α) (x z : α) (v : List α)

theorem nonempty_sides (hQ : ∀ r, Q.lhs r ≠ [] ∧ Q.rhs r ≠ []) :
    ∀ r, (wreathPresentation Q x z v).lhs r ≠ [] ∧ (wreathPresentation Q x z v).rhs r ≠ []
  | .inner r => hQ r
  | .left => ⟨List.cons_ne_nil _ _, List.cons_ne_nil _ _⟩
  | .right => ⟨List.cons_ne_nil _ _, by simp [wreathPresentation]⟩

def leftCell : Diagram (wreathPresentation Q x z v) G [x] (x :: v) :=
  recast (elementary [] [] (wreathPresentation Q x z v) G (WreathName.left, true)) rfl
    (by simp [Presentation.output, wreathPresentation])

def leftCellInv : Diagram (wreathPresentation Q x z v) G (x :: v) [x] :=
  recast (elementary [] [] (wreathPresentation Q x z v) G (WreathName.left, false))
    (by simp [Presentation.input, wreathPresentation]) rfl

def rightCell : Diagram (wreathPresentation Q x z v) G [z] (v ++ [z]) :=
  recast (elementary [] [] (wreathPresentation Q x z v) G (WreathName.right, true)) rfl
    (by simp [Presentation.output, wreathPresentation])

def rightCellInv : Diagram (wreathPresentation Q x z v) G (v ++ [z]) [z] :=
  recast (elementary [] [] (wreathPresentation Q x z v) G (WreathName.right, false))
    (by simp [Presentation.input, wreathPresentation]) rfl

theorem leftCell_comp_inv :
    ((leftCell Q x z v).comp (leftCellInv Q x z v)).Reduces
      (identity (wreathPresentation Q x z v) G [x]) :=
  recast_cancel (elementary_comp_reverse (P := wreathPresentation Q x z v) (G := G)
    [] [] WreathName.left) rfl (by simp [Presentation.output, wreathPresentation])

theorem leftCellInv_comp :
    ((leftCellInv Q x z v).comp (leftCell Q x z v)).Reduces
      (identity (wreathPresentation Q x z v) G (x :: v)) :=
  recast_cancel (elementary_reverse_comp (P := wreathPresentation Q x z v) (G := G)
    [] [] WreathName.left) (by simp [Presentation.input, wreathPresentation]) rfl

theorem rightCell_comp_inv :
    ((rightCell Q x z v).comp (rightCellInv Q x z v)).Reduces
      (identity (wreathPresentation Q x z v) G [z]) :=
  recast_cancel (elementary_comp_reverse (P := wreathPresentation Q x z v) (G := G)
    [] [] WreathName.right) rfl (by simp [Presentation.output, wreathPresentation])

theorem rightCellInv_comp :
    ((rightCellInv Q x z v).comp (rightCell Q x z v)).Reduces
      (identity (wreathPresentation Q x z v) G (v ++ [z])) :=
  recast_cancel (elementary_reverse_comp (P := wreathPresentation Q x z v) (G := G)
    [] [] WreathName.right) (by simp [Presentation.input, wreathPresentation]) rfl

theorem readable_leftCell : (leftCell Q x z v (G := G)).Readable .planar :=
  Readable.recast (.elementary _ (isElementary_elementary _ _ _ G _)) _ _

theorem readable_leftCellInv : (leftCellInv Q x z v (G := G)).Readable .planar :=
  Readable.recast (.elementary _ (isElementary_elementary _ _ _ G _)) _ _

theorem readable_rightCell : (rightCell Q x z v (G := G)).Readable .planar :=
  Readable.recast (.elementary _ (isElementary_elementary _ _ _ G _)) _ _

theorem readable_rightCellInv : (rightCellInv Q x z v (G := G)).Readable .planar :=
  Readable.recast (.elementary _ (isElementary_elementary _ _ _ G _)) _ _

abbrev Block : Type _ := {C : List α // ReachableWord Q .planar v C}

def blockWord (B : List (Block Q v)) : List α := (B.map Subtype.val).flatten

theorem blockWord_append (L N : List (Block Q v)) :
    blockWord Q v (L ++ N) = blockWord Q v L ++ blockWord Q v N := by
  simp [blockWord]

def baseBlock : Block Q v := ⟨v, .refl v⟩

def word (B : List (Block Q v)) : List α := x :: (blockWord Q v B ++ [z])

open Classical in
def blockPath (C : Block Q v) : Diagram Q G v C.1 :=
  if h : v = C.1 then recast (identity Q G v) rfl h
  else Classical.choose (hasInverse_of_reachable G C.2)

open Classical in
def blockPathInv (C : Block Q v) : Diagram Q G C.1 v :=
  if h : v = C.1 then recast (identity Q G v) h rfl
  else Classical.choose (Classical.choose_spec (hasInverse_of_reachable G C.2))

theorem blockPath_spec (C : Block Q v) :
    (blockPath Q v C (G := G)).Readable .planar ∧
      (blockPathInv Q v C (G := G)).Readable .planar ∧
      ((blockPath Q v C).comp (blockPathInv Q v C)).Reduces (identity Q G v) ∧
      ((blockPathInv Q v C).comp (blockPath Q v C)).Reduces (identity Q G C.1) := by
  obtain ⟨c, hc⟩ := C
  unfold blockPath blockPathInv
  split_ifs with h
  · exact ⟨Readable.recast (readable_straight G v 1) _ _,
      Readable.recast (readable_straight G v 1) _ _, recast_cancel (.iso (identity_comp _)) rfl _,
      recast_cancel (.iso (identity_comp _)) _ rfl⟩
  · exact Classical.choose_spec (Classical.choose_spec (hasInverse_of_reachable G hc))

theorem blockPath_base : blockPath Q v (baseBlock Q v) = identity Q G v := by
  unfold blockPath
  split
  · rfl
  · exact absurd rfl ‹_›

theorem blockPathInv_base : blockPathInv Q v (baseBlock Q v) = identity Q G v := by
  unfold blockPathInv
  split
  · rfl
  · exact absurd rfl ‹_›

def blockCell (C : Block Q v) : Diagram (wreathPresentation Q x z v) G [x] (x :: C.1) :=
  (leftCell Q x z v).comp (tensor (identity _ G [x]) (inclusion (blockPath Q v C)))

def blockCellInv (C : Block Q v) : Diagram (wreathPresentation Q x z v) G (x :: C.1) [x] :=
  (tensor (identity _ G [x]) (inclusion (blockPathInv Q v C))).comp (leftCellInv Q x z v)

theorem inclusion_blockPath_cancel (C : Block Q v) :
    ((inclusion (x := x) (z := z) (v := v) (blockPath Q v C (G := G))).comp
      (inclusion (blockPathInv Q v C))).Reduces (identity (wreathPresentation Q x z v) G v) :=
  (Reduces.iso (inclusion_comp _ _).symm).trans
    ((Reduces.inclusion (blockPath_spec Q v C).2.2.1).trans (.iso (inclusion_identity v)))

theorem inclusion_blockPathInv_cancel (C : Block Q v) :
    ((inclusion (x := x) (z := z) (v := v) (blockPathInv Q v C (G := G))).comp
      (inclusion (blockPath Q v C))).Reduces (identity (wreathPresentation Q x z v) G C.1) :=
  (Reduces.iso (inclusion_comp _ _).symm).trans
    ((Reduces.inclusion (blockPath_spec Q v C).2.2.2).trans (.iso (inclusion_identity C.1)))

theorem blockCell_comp_inv (C : Block Q v) :
    ((blockCell Q x z v C).comp (blockCellInv Q x z v C)).Reduces
      (identity (wreathPresentation Q x z v) G [x]) :=
  (reduces_four (tensor_left_cancel (inclusion_blockPath_cancel Q x z v C) [x])).trans
    (leftCell_comp_inv Q x z v)

theorem blockCellInv_comp (C : Block Q v) :
    ((blockCellInv Q x z v C).comp (blockCell Q x z v C)).Reduces
      (identity (wreathPresentation Q x z v) G (x :: C.1)) :=
  (reduces_four (leftCellInv_comp Q x z v)).trans
    (tensor_left_cancel (inclusion_blockPathInv_cancel Q x z v C) [x])

def prefixPath : (B : List (Block Q v)) →
    Diagram (wreathPresentation Q x z v) G [x] (x :: blockWord Q v B)
  | [] => identity _ G [x]
  | C :: B => (prefixPath B).comp (tensor (blockCell Q x z v C) (identity _ G (blockWord Q v B)))

def prefixPathInv : (B : List (Block Q v)) →
    Diagram (wreathPresentation Q x z v) G (x :: blockWord Q v B) [x]
  | [] => identity _ G [x]
  | C :: B => (tensor (blockCellInv Q x z v C) (identity _ G (blockWord Q v B))).comp
      (prefixPathInv B)

theorem prefixPath_comp_inv (B : List (Block Q v)) :
    ((prefixPath Q x z v B).comp (prefixPathInv Q x z v B)).Reduces
      (identity (wreathPresentation Q x z v) G [x]) := by
  induction B with
  | nil => exact .iso (identity_comp _)
  | cons C B ih =>
    exact (reduces_four (tensor_right_cancel (blockCell_comp_inv Q x z v C) _)).trans ih

theorem prefixPathInv_comp (B : List (Block Q v)) :
    ((prefixPathInv Q x z v B).comp (prefixPath Q x z v B)).Reduces
      (identity (wreathPresentation Q x z v) G (x :: blockWord Q v B)) := by
  induction B with
  | nil => exact .iso (identity_comp _)
  | cons C B ih =>
    exact (reduces_four ih).trans (tensor_right_cancel (blockCellInv_comp Q x z v C) _)

def basePath (B : List (Block Q v)) :
    Diagram (wreathPresentation Q x z v) G [x, z] (word Q x z v B) :=
  tensor (prefixPath Q x z v B) (identity _ G [z])

def basePathInv (B : List (Block Q v)) :
    Diagram (wreathPresentation Q x z v) G (word Q x z v B) [x, z] :=
  tensor (prefixPathInv Q x z v B) (identity _ G [z])

theorem basePath_comp_inv (B : List (Block Q v)) :
    ((basePath Q x z v B).comp (basePathInv Q x z v B)).Reduces
      (identity (wreathPresentation Q x z v) G [x, z]) :=
  tensor_right_cancel (prefixPath_comp_inv Q x z v B) [z]

theorem basePathInv_comp (B : List (Block Q v)) :
    ((basePathInv Q x z v B).comp (basePath Q x z v B)).Reduces
      (identity (wreathPresentation Q x z v) G (word Q x z v B)) :=
  tensor_right_cancel (prefixPathInv_comp Q x z v B) [z]

def loop {B B' : List (Block Q v)}
    (Δ : Diagram (wreathPresentation Q x z v) G (word Q x z v B) (word Q x z v B')) :
    DiagramGroup (wreathPresentation Q x z v) G [x, z] :=
  PresentedGroup.of (((basePath Q x z v B).comp Δ).comp (basePathInv Q x z v B'))

variable {Q x z v}
variable (hQ : ∀ r, Q.lhs r ≠ [] ∧ Q.rhs r ≠ [])
include hQ

theorem loop_reduces {B B' : List (Block Q v)}
    {Δ Δ' : Diagram (wreathPresentation Q x z v) G (word Q x z v B) (word Q x z v B')}
    (h : Δ.Reduces Δ') : loop Q x z v Δ = loop Q x z v Δ' :=
  ((h.comp_left _).comp_right _).of_eq (nonempty_sides Q x z v hQ)

theorem loop_equivalent {B B' : List (Block Q v)}
    {Δ Δ' : Diagram (wreathPresentation Q x z v) G (word Q x z v B) (word Q x z v B')}
    (h : Δ.Equivalent Δ') : loop Q x z v Δ = loop Q x z v Δ' :=
  loop_reduces hQ (.iso h)

theorem loop_comp {B B' B'' : List (Block Q v)}
    (Δ : Diagram (wreathPresentation Q x z v) G (word Q x z v B) (word Q x z v B'))
    (Δ' : Diagram (wreathPresentation Q x z v) G (word Q x z v B') (word Q x z v B'')) :
    loop Q x z v (Δ.comp Δ') = loop Q x z v Δ * loop Q x z v Δ' := by
  unfold loop
  rw [(isComposite_comp _ _).of_mul]
  symm
  apply Reduces.of_eq _ (nonempty_sides Q x z v hQ)
  refine Reduces.trans (.iso ((Equivalent.refl _).comp (comp_assoc _ _ _))) ?_
  refine (reduces_four (basePathInv_comp Q x z v B')).trans ?_
  exact .iso ((comp_assoc _ _ _).symm.trans ((comp_assoc _ _ _).comp (.refl _)))

theorem loop_identity (B : List (Block Q v)) :
    loop Q x z v (identity (wreathPresentation Q x z v) G (word Q x z v B)) = 1 := by
  unfold loop
  rw [← of_identity]
  exact Reduces.of_eq (.trans (.iso ((comp_identity _).comp (.refl _)))
    (basePath_comp_inv Q x z v B)) (nonempty_sides Q x z v hQ)

theorem loop_nil (Λ : Diagram (wreathPresentation Q x z v) G [x, z] [x, z]) :
    loop Q x z v (B := []) (B' := []) Λ = PresentedGroup.of Λ := by
  have h1 : (basePath Q x z v (G := G) []).Equivalent (identity _ G [x, z]) :=
    tensor_identity [x] [z]
  have h2 : (basePathInv Q x z v (G := G) []).Equivalent (identity _ G [x, z]) :=
    tensor_identity [x] [z]
  exact Reduces.of_eq (.iso (((h1.comp (.refl Λ)).comp h2).trans
    (((identity_comp Λ).comp (.refl _)).trans (comp_identity Λ))))
    (nonempty_sides Q x z v hQ)

theorem loop_inv {B B' : List (Block Q v)}
    {Δ : Diagram (wreathPresentation Q x z v) G (word Q x z v B) (word Q x z v B')}
    {Δ' : Diagram (wreathPresentation Q x z v) G (word Q x z v B') (word Q x z v B)}
    (h : (Δ.comp Δ').Reduces (identity _ G (word Q x z v B))) :
    loop Q x z v Δ' = (loop Q x z v Δ)⁻¹ := by
  have k := loop_comp hQ Δ Δ'
  rw [loop_reduces hQ h, loop_identity hQ] at k
  exact eq_inv_of_mul_eq_one_right k.symm

end Cells

end Identification

end

end B0196
