module

public import B0196.Squier.Coordinates

@[expose] public section

namespace B0196

open B0190.Statements B0190.Statements.Diagram Statements CategoryTheory
open Identification (Block blockWord word baseBlock blockWord_append)

noncomputable section

namespace Squier

section Generic

variable {α : Type*} {P : Presentation α} {G : α → Type*} [∀ s, Group (G s)]

theorem rmap_congr {s s' : List α} (h : s = s') {u w : List α}
    (f : squierObject P G u ⟶ squierObject P G w) : HEq (rmap s f) (rmap s' f) := by
  subst h
  rfl

theorem rmap_heq (s : List α) {u w u' w' : List α} (hu : u = u') (hw : w = w')
    {f : squierObject P G u ⟶ squierObject P G w}
    {f' : squierObject P G u' ⟶ squierObject P G w'} (h : HEq f f') :
    HEq (rmap s f) (rmap s f') := by
  subst hu hw
  rw [eq_of_heq h]

theorem lmap_heq (p : List α) {u w u' w' : List α} (hu : u = u') (hw : w = w')
    {f : squierObject P G u ⟶ squierObject P G w}
    {f' : squierObject P G u' ⟶ squierObject P G w'} (h : HEq f f') :
    HEq (lmap p f) (lmap p f') := by
  subst hu hw
  rw [eq_of_heq h]

theorem hcomp {a b c a' b' c' : List α} {f : squierObject P G a ⟶ squierObject P G b}
    {g : squierObject P G b ⟶ squierObject P G c}
    {f' : squierObject P G a' ⟶ squierObject P G b'}
    {g' : squierObject P G b' ⟶ squierObject P G c'} (ha : a = a') (hb : b = b') (hc : c = c')
    (hf : HEq f f') (hg : HEq g g') : HEq (f ≫ g) (f' ≫ g') :=
  heq_comp (congrArg _ ha) (congrArg _ hb) (congrArg _ hc) hf hg

theorem colourOf_eq_one {w : List α} (g : ∀ i : Fin w.length, G (w.get i)) {i : ℕ}
    (hi : w.length ≤ i) : colourOf g i = 1 := by
  unfold colourOf
  rw [dite_eq_right (by omega)]

theorem rmap_nil {u w : List α} (f : squierObject P G u ⟶ squierObject P G w) :
    HEq (rmap [] f) f := by
  refine functor_heq (rightContext []) (𝟭 _)
    (fun u => congrArg (squierObject P G) (List.append_nil u))
    (fun e => ?_) f
  change HEq (rmap [] (arrowHom e)) (arrowHom e)
  rw [rmap_arrowHom]
  cases e with
  | edge a b r hu hw => exact edgeHom_heq r _ _ _ _ rfl (List.append_nil b)
  | loop g =>
    refine loopHom_heq (List.append_nil _) _ _ (fun i => ?_)
    rw [colourOf_rightLabel]
    split_ifs with h
    · rfl
    · exact (colourOf_eq_one g (by omega)).symm

theorem rmap_eqToHom (s : List α) {u w : List α} (h : u = w) :
    HEq (rmap s (eqToHom (congrArg (squierObject P G) h))) (𝟙 (squierObject P G (u ++ s))) := by
  subst h
  rw [eqToHom_refl, rmap_id]

end Generic

variable {α : Type*} {G : α → Type*} [∀ s, Group (G s)] {Q : Presentation α} {x z : α}
  {v : List α}

omit [∀ s, Group (G s)] in
@[simp]
theorem blockWord_cons (C : Block Q v) (B : List (Block Q v)) :
    blockWord Q v (C :: B) = C.1 ++ blockWord Q v B :=
  rfl

omit [∀ s, Group (G s)] in
@[simp]
theorem blockWord_nil : blockWord Q v ([] : List (Block Q v)) = [] :=
  rfl

def blockPathInv (C : Block Q v) : squierObject Q G C.1 ⟶ squierObject Q G v :=
  inv (blockPath C)

@[reassoc]
theorem blockPathInv_comp (C : Block Q v) : blockPathInv (G := G) C ≫ blockPath C = 𝟙 _ :=
  IsIso.inv_hom_id _

theorem basePath_cons (C : Block Q v) (B : List (Block Q v)) :
    basePath x z (G := G) (C :: B) =
      basePath x z B ≫ rmap [z] (rmap (blockWord Q v B) (blockCell x z C)) :=
  rmap_comp _ _ _

theorem blockCell_base :
    HEq (blockCell x z (G := G) (baseBlock Q v)) (leftEdge Q x z v (G := G)) := by
  unfold blockCell
  refine heq_of_eq ((congrArg (fun t => leftEdge Q x z v ≫ lmap [x] (imap t))
    blockPath_base).trans ?_)
  exact (congrArg (leftEdge Q x z v ≫ ·) ((congrArg (lmap [x]) (imap_id v)).trans
    (lmap_id [x] v))).trans (Category.comp_id _)

theorem squierLoop_eq {u w : List α} {B B' : List (Block Q v)}
    (hu : u = ([x] ++ blockWord Q v B) ++ [z]) (hw : w = ([x] ++ blockWord Q v B') ++ [z])
    (f : squierObject (wreathPresentation Q x z v) G u ⟶
      squierObject (wreathPresentation Q x z v) G w)
    (g : squierObject (wreathPresentation Q x z v) G ([x] ++ [z]) ⟶
      squierObject (wreathPresentation Q x z v) G ([x] ++ [z]))
    (h : HEq (basePath x z B ≫ eqToHom (congrArg _ hu.symm) ≫ f) (g ≫ basePath x z B')) :
    squierLoop x z B B' hu hw f = g := by
  subst hu hw
  unfold squierLoop
  have k : basePath x z B ≫ eqToHom (congrArg _ rfl) ≫ f = g ≫ basePath x z B' := eq_of_heq h
  rw [reassoc_of% k]
  simp only [eqToHom_refl, Category.id_comp, basePath_comp_inv, Category.comp_id]

theorem squierLoop_left (B : List (Block Q v)) {u w : List α}
    (hu : u = ([x] ++ blockWord Q v B) ++ [z])
    (hw : w = ([x] ++ blockWord Q v (baseBlock Q v :: B)) ++ [z])
    (hu' : u = [] ++ (wreathPresentation Q x z v).lhs WreathName.left ++ (blockWord Q v B ++ [z]))
    (hw' : w = [] ++ (wreathPresentation Q x z v).rhs WreathName.left ++ (blockWord Q v B ++ [z])) :
    squierLoop x z B (baseBlock Q v :: B) hu hw
      (edgeHom (G := G) [] (blockWord Q v B ++ [z]) WreathName.left hu' hw') = 1 := by
  refine squierLoop_eq hu hw _ 1 ?_
  have he : HEq (edgeHom (P := wreathPresentation Q x z v) (G := G) [] (blockWord Q v B ++ [z])
      WreathName.left hu' hw')
      (rmap [z] (rmap (blockWord Q v B) (blockCell x z (G := G) (baseBlock Q v)))) := by
    refine HEq.symm ((rmap_heq [z] rfl (by simp [Identification.baseBlock])
      (rmap_heq _ rfl (by simp [Identification.baseBlock]) blockCell_base)).trans
        ((rmap_rmap [z] (blockWord Q v B) (leftEdge Q x z v)).trans ?_))
    unfold leftEdge edgeHom
    rw [rmap_arrowHom]
    exact edgeHom_heq _ _ _ _ _ rfl (List.nil_append _)
  refine (hcomp rfl rfl (hw.trans (by simp [Identification.baseBlock])) HEq.rfl
    ((heq_eqToHom_comp _ _).trans he)).trans ?_
  exact heq_of_eq ((basePath_cons (baseBlock Q v) B).symm.trans (Category.id_comp _).symm)


theorem liftIter_succ' (k : ℕ) (S : squierVertexGroup (wreathPresentation Q x z v) G [x]) :
    liftIter Q x z v (k + 1) S = liftIter Q x z v k (liftHom Q x z v S) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change liftHom Q x z v (liftIter Q x z v (k + 1) S) =
      liftHom Q x z v (liftIter Q x z v k (liftHom Q x z v S))
    rw [ih]

theorem prefixPath_append (L N : List (Block Q v)) :
    HEq (prefixPath x z (G := G) (L ++ N))
      (prefixPath x z (G := G) N ≫ rmap (blockWord Q v N) (prefixPath x z (G := G) L)) := by
  induction L with
  | nil =>
    exact heq_of_eq ((Category.comp_id (prefixPath x z (G := G) N)).symm.trans
      (congrArg (prefixPath x z N ≫ ·) (rmap_id (blockWord Q v N) [x]).symm))
  | cons C L ih =>
    have e₂ : prefixPath x z (G := G) N ≫ rmap (blockWord Q v N) (prefixPath x z (C :: L)) =
        (prefixPath x z N ≫ rmap (blockWord Q v N) (prefixPath x z L)) ≫
          rmap (blockWord Q v N) (rmap (blockWord Q v L) (blockCell x z C)) := by
      rw [Category.assoc, ← rmap_comp]
      rfl
    rw [e₂]
    exact hcomp rfl (by simp [blockWord_append]) (by simp [blockWord_append]) ih
      ((rmap_congr (blockWord_append Q v L N) _).trans (rmap_rmap _ _ _).symm)

theorem blockCell_rmap (D : Block Q v) (S : squierVertexGroup (wreathPresentation Q x z v) G [x]) :
    blockCell x z D ≫ rmap D.1 S = liftHom Q x z v S ≫ blockCell x z D := by
  change (leftEdge Q x z v ≫ lmap [x] (imap (blockPath D))) ≫ rmap D.1 S =
    (leftEdge Q x z v ≫ rmap v S ≫ leftEdgeInv Q x z v) ≫
      (leftEdge Q x z v ≫ lmap [x] (imap (blockPath D)))
  simp only [Category.assoc, leftEdgeInv_comp_assoc]
  rw [interchange S (imap (blockPath D))]

theorem prefixPath_conj (M : List (Block Q v))
    (S : squierVertexGroup (wreathPresentation Q x z v) G [x]) :
    prefixPath x z M ≫ rmap (blockWord Q v M) S =
      liftIter Q x z v M.length S ≫ prefixPath x z M := by
  induction M generalizing S with
  | nil =>
    exact eq_of_heq ((heq_of_eq (Category.id_comp _)).trans
      ((rmap_nil S).trans (heq_of_eq (Category.comp_id S).symm)))
  | cons D M ih =>
    have k₁ : HEq (prefixPath x z (D :: M) ≫ rmap (blockWord Q v (D :: M)) S)
        (prefixPath x z M ≫ rmap (blockWord Q v M) (blockCell x z D ≫ rmap D.1 S)) := by
      refine (heq_of_eq (Category.assoc _ _ _)).trans ?_
      refine hcomp rfl rfl (by simp) HEq.rfl ?_
      refine (hcomp rfl rfl (by simp) HEq.rfl ((rmap_congr (blockWord_cons D M) S).trans
        (rmap_rmap _ _ S).symm)).trans ?_
      exact heq_of_eq (rmap_comp _ _ _).symm
    refine eq_of_heq (k₁.trans (heq_of_eq ?_))
    rw [blockCell_rmap, rmap_comp, ← Category.assoc, ih, Category.assoc]
    show _ = liftIter Q x z v (M.length + 1) S ≫ _
    rw [liftIter_succ']
    rfl

theorem reduction_blockCell (C C' : Block Q v) (δ : squierObject Q G C.1 ⟶ squierObject Q G C'.1) :
    blockCell x z C ≫ lmap [x] (imap δ) =
      reductionHom x z (blockPath C ≫ δ ≫ blockPathInv C') ≫ blockCell x z C' := by
  change (leftEdge Q x z v ≫ lmap [x] (imap (blockPath C))) ≫ lmap [x] (imap δ) =
    (leftEdge Q x z v ≫ lmap [x] (imap (blockPath C ≫ δ ≫ blockPathInv C')) ≫
      leftEdgeInv Q x z v) ≫ (leftEdge Q x z v ≫ lmap [x] (imap (blockPath C')))
  simp only [Category.assoc, leftEdgeInv_comp_assoc, ← lmap_comp, ← imap_comp, blockPathInv_comp,
    Category.comp_id]

theorem squierLoop_right (B : List (Block Q v)) {u w : List α}
    (hu : u = ([x] ++ blockWord Q v B) ++ [z])
    (hw : w = ([x] ++ blockWord Q v (B ++ [baseBlock Q v])) ++ [z])
    (hu' : u = x :: blockWord Q v B ++ (wreathPresentation Q x z v).lhs WreathName.right ++ [])
    (hw' : w = x :: blockWord Q v B ++ (wreathPresentation Q x z v).rhs WreathName.right ++ []) :
    squierLoop x z B (B ++ [baseBlock Q v]) hu hw
      (edgeHom (P := wreathPresentation Q x z v) (G := G) (x :: blockWord Q v B) []
        WreathName.right hu' hw') = shiftLoop Q x z v (G := G) := by
  refine squierLoop_eq hu hw _ _ ?_
  have hedge : HEq (edgeHom (P := wreathPresentation Q x z v) (G := G) (x :: blockWord Q v B) []
      WreathName.right hu' hw') (lmap ([x] ++ blockWord Q v B) (rightEdge Q x z v (G := G))) := by
    unfold rightEdge edgeHom
    rw [lmap_arrowHom]
    exact edgeHom_heq _ _ _ _ _ (by simp) rfl
  have k₁ : HEq (basePath x z B ≫ eqToHom (congrArg _ hu.symm) ≫
      edgeHom (P := wreathPresentation Q x z v) (G := G) (x :: blockWord Q v B) []
        WreathName.right hu' hw')
      (basePath x z B ≫ lmap ([x] ++ blockWord Q v B) (rightEdge Q x z v)) :=
    hcomp rfl rfl (hw.trans (by simp [blockWord_append, Identification.baseBlock])) HEq.rfl
      ((heq_eqToHom_comp _ _).trans hedge)
  have k₂ : basePath x z (G := G) B ≫ lmap ([x] ++ blockWord Q v B) (rightEdge Q x z v) =
      lmap [x] (rightEdge Q x z v) ≫ rmap (v ++ [z]) (prefixPath x z B) :=
    interchange (prefixPath x z B) (rightEdge Q x z v)
  have k₃ : HEq (lmap [x] (rightEdge Q x z v (G := G)) ≫ rmap (v ++ [z]) (prefixPath x z B))
      (lmap [x] (rightEdge Q x z v) ≫ rmap [z] (rmap v (prefixPath x z B))) :=
    hcomp rfl rfl (by simp) HEq.rfl (rmap_rmap [z] v (prefixPath x z B)).symm
  have k₄ : shiftLoop Q x z v ≫ rmap [z] (leftEdge Q x z v) ≫
      rmap [z] (rmap v (prefixPath x z (G := G) B)) =
      lmap [x] (rightEdge Q x z v) ≫ eqToHom (congrArg _ (List.append_assoc [x] v [z]).symm) ≫
        rmap [z] (rmap v (prefixPath x z B)) := by
    unfold shiftLoop
    simp only [Category.assoc, rmap_leftEdgeInv_comp_assoc]
  have k₅ : HEq (lmap [x] (rightEdge Q x z v (G := G)) ≫
      eqToHom (congrArg (squierObject (wreathPresentation Q x z v) G)
        (List.append_assoc [x] v [z]).symm) ≫ rmap [z] (rmap v (prefixPath x z B)))
      (lmap [x] (rightEdge Q x z v) ≫ rmap [z] (rmap v (prefixPath x z B))) :=
    hcomp rfl rfl rfl HEq.rfl (heq_eqToHom_comp _ _)
  have k₆ : HEq (prefixPath x z (G := G) (B ++ [baseBlock Q v]))
      (leftEdge Q x z v (G := G) ≫ rmap v (prefixPath x z (G := G) B)) := by
    refine (prefixPath_append B [baseBlock Q v]).trans (hcomp rfl
      (by simp [Identification.baseBlock]) (by simp [Identification.baseBlock]) ?_
      (rmap_congr (by simp [Identification.baseBlock]) _))
    exact (heq_of_eq (Category.id_comp _)).trans ((rmap_nil _).trans blockCell_base)
  refine k₁.trans ((heq_of_eq k₂).trans (k₃.trans ?_))
  refine k₅.symm.trans ((heq_of_eq k₄).symm.trans ?_)
  refine hcomp rfl rfl (by simp [blockWord_append, Identification.baseBlock]) HEq.rfl ?_
  exact (heq_of_eq (rmap_comp _ _ _).symm).trans (rmap_heq [z] rfl
    (by simp [blockWord_append, Identification.baseBlock]) k₆.symm)

theorem block_step (L M : List (Block Q v)) (C C' : Block Q v)
    (δ : squierObject Q G C.1 ⟶ squierObject Q G C'.1)
    (h : ([x] ++ blockWord Q v (L ++ C :: M)) ++ [z] =
      ([x] ++ blockWord Q v L) ++ (C.1 ++ (blockWord Q v M ++ [z]))) :
    HEq (basePath x z (L ++ C :: M) ≫
      eqToHom (congrArg (squierObject (wreathPresentation Q x z v) G) h) ≫
        lmap ([x] ++ blockWord Q v L) (rmap (blockWord Q v M ++ [z]) (imap δ)))
      (coordinate x z M.length (blockPath C ≫ δ ≫ blockPathInv C') ≫
        basePath x z (L ++ C' :: M)) := by
  have pre₁ : prefixPath x z (C :: M) ≫ rmap (blockWord Q v (C :: M)) (prefixPath x z L) ≫
      lmap ([x] ++ blockWord Q v L) (rmap (blockWord Q v M) (imap (x := x) (z := z) δ)) =
      prefixPath x z (C :: M) ≫ lmap [x] (rmap (blockWord Q v M) (imap δ)) ≫
        rmap (C'.1 ++ blockWord Q v M) (prefixPath x z L) :=
    congrArg (prefixPath x z (C :: M) ≫ ·)
      (interchange (prefixPath x z L) (rmap (blockWord Q v M) (imap δ)))
  have pre₂ : HEq (prefixPath x z (C :: M) ≫
      lmap [x] (rmap (blockWord Q v M) (imap (x := x) (z := z) δ)))
      (prefixPath x z M ≫ rmap (blockWord Q v M)
        (reductionHom x z (blockPath C ≫ δ ≫ blockPathInv C') ≫ blockCell x z C')) := by
    refine (heq_of_eq (Category.assoc _ _ _)).trans ?_
    refine hcomp rfl rfl (by simp) HEq.rfl ?_
    refine (hcomp rfl rfl (by simp) HEq.rfl (lmap_rmap [x] (blockWord Q v M) (imap δ))).trans ?_
    exact heq_of_eq ((rmap_comp _ _ _).symm.trans
      (congrArg (rmap (blockWord Q v M)) (reduction_blockCell C C' δ)))
  have pre₃ : prefixPath x z (G := G) M ≫ rmap (blockWord Q v M)
      (reductionHom x z (blockPath C ≫ δ ≫ blockPathInv C') ≫ blockCell x z C') =
      liftIter Q x z v M.length (reductionHom x z (blockPath C ≫ δ ≫ blockPathInv C')) ≫
        prefixPath x z (C' :: M) := by
    rw [rmap_comp, ← Category.assoc, prefixPath_conj, Category.assoc]
    rfl
  have pre : HEq (prefixPath x z (C :: M) ≫ rmap (blockWord Q v (C :: M)) (prefixPath x z L) ≫
      lmap ([x] ++ blockWord Q v L) (rmap (blockWord Q v M) (imap (x := x) (z := z) δ)))
      (liftIter Q x z v M.length (reductionHom x z (blockPath C ≫ δ ≫ blockPathInv C')) ≫
        prefixPath x z (L ++ C' :: M)) := by
    rw [pre₁, ← Category.assoc]
    refine (hcomp rfl (by simp) (by simp) (pre₂.trans (heq_of_eq pre₃)) HEq.rfl).trans ?_
    refine (heq_of_eq (Category.assoc _ _ _)).trans
      (hcomp rfl rfl (by simp [blockWord_append]) HEq.rfl ?_)
    exact (prefixPath_append L (C' :: M)).symm
  refine (hcomp rfl (by simp [blockWord_append]) (by simp)
    (rmap_heq [z] rfl (by simp [blockWord_append]) (prefixPath_append L (C :: M)))
    ((heq_eqToHom_comp _ _).trans ((lmap_heq _ (by simp) (by simp)
      (rmap_rmap [z] (blockWord Q v M) (imap δ)).symm).trans
        (lmap_rmap _ [z] _)))).trans ?_
  refine (heq_of_eq (rmap_comp _ _ _).symm).trans ?_
  refine (rmap_heq [z] rfl (by simp [blockWord_append])
    ((heq_of_eq (Category.assoc _ _ _)).trans pre)).trans ?_
  exact heq_of_eq (rmap_comp _ _ _)

end Squier

end

end B0196
