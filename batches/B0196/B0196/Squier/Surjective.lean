module

public import B0196.Squier.Steps

@[expose] public section

namespace B0196

open B0190.Statements B0190.Statements.Diagram Statements CategoryTheory
open Identification (Block blockWord word baseBlock blockWord_append Rigid)

noncomputable section

namespace Squier

section Labels

variable {α : Type*} {P : Presentation α} {G : α → Type*} [∀ s, Group (G s)]

def castLabel {w w' : List α} (h : w = w') (g : ∀ i : Fin w.length, G (w.get i)) :
    ∀ i : Fin w'.length, G (w'.get i) :=
  cast (congrArg (fun w : List α => ∀ i : Fin w.length, G (w.get i)) h) g

theorem colourOf_castLabel {w w' : List α} (h : w = w') (g : ∀ i : Fin w.length, G (w.get i))
    (i : ℕ) : colourOf (castLabel h g) i = colourOf g i := by
  subst h
  rfl

theorem loopHom_castLabel {w w' : List α} (h : w = w') (g : ∀ i : Fin w.length, G (w.get i)) :
    HEq (loopHom (P := P) w g) (loopHom (P := P) w' (castLabel h g)) := by
  subst h
  rfl

theorem get_restrict (p : List α) {u s : List α} (j : Fin u.length) :
    (p ++ (u ++ s)).get ⟨p.length + j, by simp; omega⟩ = u.get j := by
  simp only [List.get_eq_getElem]
  rw [List.getElem_append_right (by omega), List.getElem_append_left (by simp)]
  simp

def restrictLabel (p : List α) {u s : List α}
    (g : ∀ i : Fin (p ++ (u ++ s)).length, G ((p ++ (u ++ s)).get i)) :
    ∀ j : Fin u.length, G (u.get j) := fun j =>
  cast (congrArg G (get_restrict p j)) (g ⟨p.length + j, by simp; omega⟩)

theorem colourOf_restrictLabel (p : List α) {u s : List α}
    (g : ∀ i : Fin (p ++ (u ++ s)).length, G ((p ++ (u ++ s)).get i)) (j : ℕ) :
    colourOf (restrictLabel p g) j = if j < u.length then colourOf g (p.length + j) else 1 := by
  by_cases hj : j < u.length
  · rw [ite_eq_left hj]
    unfold colourOf
    rw [dite_eq_left hj, dite_eq_left (by simp; omega)]
    exact coordinate_cast (get_restrict p ⟨j, hj⟩) _
  · rw [ite_eq_right hj]
    unfold colourOf
    rw [dite_eq_right hj]

theorem coordinate_inv (y : α) (a : G y) :
    Diagram.coordinate (G := G) ⟨y, a⁻¹⟩ = (Diagram.coordinate ⟨y, a⟩)⁻¹ := by
  funext t
  by_cases hy : y = t
  · subst hy
    simp [Diagram.coordinate]
  · simp [Diagram.coordinate, hy]

theorem colourOf_inv {w : List α} (g : ∀ i : Fin w.length, G (w.get i)) (i : ℕ) :
    colourOf g⁻¹ i = (colourOf g i)⁻¹ := by
  unfold colourOf
  split_ifs
  · exact coordinate_inv _ _
  · exact inv_one.symm

theorem colourOf_eq_one_of_get {w : List α} (g : ∀ i : Fin w.length, G (w.get i)) {i : ℕ}
    (hi : i < w.length) {y : α} (hy : w.get ⟨i, hi⟩ = y) [Subsingleton (G y)] :
    colourOf g i = 1 := by
  have hs : Subsingleton (G (w.get ⟨i, hi⟩)) := by
    rw [hy]
    infer_instance
  unfold colourOf
  rw [dite_eq_left hi, Subsingleton.elim (g ⟨i, hi⟩) 1]
  exact coordinate_one _

theorem inv_loopHom (w : List α) (g : ∀ i : Fin w.length, G (w.get i)) :
    inv (loopHom (P := P) w g) = loopHom w g⁻¹ := by
  refine IsIso.inv_eq_of_hom_inv_id ?_
  rw [loopHom_mul, mul_inv_cancel, loopHom_one]

end Labels

variable {α : Type*} {G : α → Type*} [∀ s, Group (G s)] {Q : Presentation α} {x z : α}
  {v : List α}

theorem coordinate_mem_range (k : ℕ) (a : squierVertexGroup Q G v) :
    coordinate x z k a ∈ (wreathHom x z (G := G) (Q := Q) (v := v)).range :=
  ⟨_, wreathHom_single k a⟩

theorem mem_range_of_inv_mem {H K : Type*} [Group H] [Group K] (f : H →* K) {k : K}
    (h : k⁻¹ ∈ f.range) : k ∈ f.range := by
  simpa using inv_mem h

theorem shiftLoop_mem_range :
    shiftLoop Q x z v (G := G) ∈ (wreathHom x z (G := G) (Q := Q) (v := v)).range :=
  mem_range_of_inv_mem _ ⟨restrictedWreath.shift, wreathHom_shift⟩

theorem inv_mem_range {f : squierVertexGroup (wreathPresentation Q x z v) G ([x] ++ [z])}
    (hf : f ∈ (wreathHom x z (G := G) (Q := Q) (v := v)).range) :
    inv f ∈ (wreathHom x z (G := G) (Q := Q) (v := v)).range := by
  rw [← Groupoid.inv_eq_inv]
  exact inv_mem hf


omit [∀ s, Group (G s)] in
theorem get_last_eq {p : List α} {y : α} (i : ℕ) (hi : i = p.length)
    (h : i < (p ++ [y]).length) : (p ++ [y]).get ⟨i, h⟩ = y := by
  subst hi
  simp

theorem loop_mem_range [Subsingleton (G z)] (M : List (Block Q v)) :
    ∀ (L B : List (Block Q v)), B = L ++ M → ∀ {u : List α}
      (hu : u = ([x] ++ blockWord Q v B) ++ [z]) (g : ∀ i : Fin u.length, G (u.get i)),
      (∀ i ≤ (blockWord Q v L).length, colourOf g i = 1) →
      squierLoop x z B B hu hu (loopHom (P := wreathPresentation Q x z v) u g) ∈
        (wreathHom x z (G := G) (Q := Q) (v := v)).range := by
  induction M with
  | nil =>
    intro L B hB u hu g hg
    subst hB
    have hg1 : g = 1 := by
      refine label_ext fun i => ?_
      rw [colourOf_one]
      by_cases h₁ : i ≤ (blockWord Q v L).length
      · exact hg i h₁
      · by_cases h₂ : i < u.length
        · have hlen : u.length = (blockWord Q v L).length + 2 := by
            rw [hu]
            simp
          refine colourOf_eq_one_of_get g h₂ (y := z) ?_
          subst hu
          exact get_last_eq i (by simp; omega) h₂
        · exact colourOf_eq_one g (by omega)
    rw [hg1, loopHom_one, squierLoop_id]
    exact (wreathHom x z (G := G) (Q := Q) (v := v)).range.one_mem
  | cons C M ih =>
    intro L B hB u hu g hg
    subst hB
    have hW : u = ([x] ++ blockWord Q v L) ++ (C.1 ++ (blockWord Q v M ++ [z])) :=
      hu.trans (by simp [blockWord_append])
    have hW' : ([x] ++ blockWord Q v L) ++ (C.1 ++ (blockWord Q v M ++ [z])) =
        ([x] ++ blockWord Q v (L ++ C :: M)) ++ [z] := hW.symm.trans hu
    obtain ⟨g', hg'⟩ : ∃ g', g' = castLabel hW g := ⟨_, rfl⟩
    obtain ⟨gC, hgC⟩ : ∃ gC : ∀ j : Fin C.1.length, G (C.1.get j),
        gC = restrictLabel ([x] ++ blockWord Q v L) g' := ⟨_, rfl⟩
    obtain ⟨e, he⟩ : ∃ e, e = leftLabel ([x] ++ blockWord Q v L)
        (rightLabel (blockWord Q v M ++ [z]) gC) := ⟨_, rfl⟩
    have hloop : loopHom (P := wreathPresentation Q x z v)
        (([x] ++ blockWord Q v L) ++ (C.1 ++ (blockWord Q v M ++ [z]))) g' =
        loopHom _ e ≫ loopHom _ (e⁻¹ * g') := by
      rw [loopHom_mul, mul_inv_cancel_left]
    have hle : loopHom (P := wreathPresentation Q x z v)
        (([x] ++ blockWord Q v L) ++ (C.1 ++ (blockWord Q v M ++ [z]))) e =
        lmap ([x] ++ blockWord Q v L) (rmap (blockWord Q v M ++ [z])
          (imap (x := x) (z := z) (v := v) (loopHom (P := Q) C.1 gC))) := by
      rw [he]
      unfold loopHom
      rw [imap_arrowHom]
      change _ = lmap _ (rmap _ (arrowHom (SquierArrow.loop C.1 gC)))
      rw [rmap_arrowHom]
      change _ = lmap _ (arrowHom (SquierArrow.loop _ (rightLabel _ gC)))
      rw [lmap_arrowHom]
      rfl
    have part₁ : squierLoop x z (L ++ C :: M) (L ++ C :: M) hW' hW'
        (loopHom (P := wreathPresentation Q x z v) _ e) =
        coordinate x z M.length (blockPath C ≫ loopHom C.1 gC ≫ blockPathInv C) := by
      refine squierLoop_eq hW' hW' _ _ ?_
      rw [hle]
      exact block_step L M C C (loopHom C.1 gC) hW'.symm
    have part₂ := ih (L ++ [C]) (L ++ C :: M) (by simp) hW' (e⁻¹ * g') (fun i hi => by
      simp only [blockWord_append, blockWord_cons, blockWord_nil, List.length_append,
        List.append_nil] at hi
      rw [colourOf_mul, colourOf_inv, he, colourOf_leftLabel]
      split_ifs with h₁
      · rw [inv_one, one_mul, hg', colourOf_castLabel]
        exact hg i (by simp at h₁; omega)
      · rw [colourOf_rightLabel, ite_eq_left (by simp at h₁ ⊢; omega), hgC,
          colourOf_restrictLabel, ite_eq_left (by simp at h₁ ⊢; omega),
          show ([x] ++ blockWord Q v L).length + (i - ([x] ++ blockWord Q v L).length) = i by
            simp at h₁ ⊢; omega, inv_mul_cancel])
    have key : squierLoop x z (L ++ C :: M) (L ++ C :: M) hu hu (loopHom u g) =
        squierLoop x z (L ++ C :: M) (L ++ C :: M) hW' hW' (loopHom _ g') :=
      squierLoop_heq hu hu hW' hW' (hg' ▸ loopHom_castLabel hW g)
    rw [key, hloop, squierLoop_comp hW' hW' hW', part₁]
    exact mul_mem (coordinate_mem_range _ _) part₂

theorem edge_heq_context (L M : List (Block Q v)) (s₀ s₀' : List α) (q : Q.Name)
    {c c' u w : List α} (hc : c = s₀ ++ Q.lhs q ++ s₀') (hc' : c' = s₀ ++ Q.rhs q ++ s₀')
    (hu₀ : u = x :: (blockWord Q v L ++ s₀) ++ (wreathPresentation Q x z v).lhs (.inner q) ++
      (s₀' ++ (blockWord Q v M ++ [z])))
    (hw₀ : w = x :: (blockWord Q v L ++ s₀) ++ (wreathPresentation Q x z v).rhs (.inner q) ++
      (s₀' ++ (blockWord Q v M ++ [z]))) :
    HEq (lmap ([x] ++ blockWord Q v L) (rmap (blockWord Q v M ++ [z])
      (imap (x := x) (z := z) (v := v) (edgeHom (P := Q) (G := G) s₀ s₀' q hc hc'))))
      (edgeHom (P := wreathPresentation Q x z v) (G := G) (x :: (blockWord Q v L ++ s₀))
        (s₀' ++ (blockWord Q v M ++ [z])) (.inner q) hu₀ hw₀) := by
  unfold edgeHom
  rw [imap_arrowHom]
  change HEq (lmap _ (rmap _ (arrowHom (SquierArrow.edge (P := wreathPresentation Q x z v)
    s₀ s₀' (WreathName.inner q) hc hc')))) _
  rw [rmap_arrowHom]
  change HEq (lmap _ (arrowHom (SquierArrow.edge (P := wreathPresentation Q x z v) s₀
    (s₀' ++ (blockWord Q v M ++ [z])) (WreathName.inner q) _ _))) _
  rw [lmap_arrowHom]
  exact edgeHom_heq _ _ _ _ _ (by simp) rfl

theorem inner_mem (L M : List (Block Q v)) (C C' : Block Q v) {u w : List α}
    (f : squierObject (wreathPresentation Q x z v) G u ⟶
      squierObject (wreathPresentation Q x z v) G w)
    (δ : squierObject Q G C.1 ⟶ squierObject Q G C'.1)
    (hu : u = ([x] ++ blockWord Q v (L ++ C :: M)) ++ [z])
    (hw : w = ([x] ++ blockWord Q v (L ++ C' :: M)) ++ [z])
    (hf : HEq f (lmap ([x] ++ blockWord Q v L) (rmap (blockWord Q v M ++ [z])
      (imap (x := x) (z := z) (v := v) δ)))) :
    squierLoop x z (L ++ C :: M) (L ++ C' :: M) hu hw f ∈
      (wreathHom x z (G := G) (Q := Q) (v := v)).range := by
  have h₀ : ([x] ++ blockWord Q v (L ++ C :: M)) ++ [z] =
      ([x] ++ blockWord Q v L) ++ (C.1 ++ (blockWord Q v M ++ [z])) := by
    simp [blockWord_append]
  rw [squierLoop_eq hu hw f (coordinate x z M.length (blockPath C ≫ δ ≫ blockPathInv C'))
    ((hcomp rfl rfl (hw.trans (by simp [blockWord_append])) HEq.rfl
      ((heq_eqToHom_comp _ _).trans (hf.trans (heq_eqToHom_comp
        (congrArg (squierObject (wreathPresentation Q x z v) G) h₀) _).symm))).trans
      (block_step L M C C' δ h₀))]
  exact coordinate_mem_range _ _

theorem colourOf_zero_eq_one [Subsingleton (G x)] {B : List (Block Q v)} {u : List α}
    (hu : u = ([x] ++ blockWord Q v B) ++ [z]) (g : ∀ i : Fin u.length, G (u.get i)) (i : ℕ)
    (hi : i ≤ (blockWord Q v ([] : List (Block Q v))).length) : colourOf g i = 1 := by
  have hi0 : i = 0 := by simpa using hi
  subst hi0
  refine colourOf_eq_one_of_get g (by rw [hu]; simp) (y := x) ?_
  subst hu
  simp

theorem arrow_mem (hR : Rigid Q x z v) [Subsingleton (G x)] [Subsingleton (G z)] {u w : List α}
    (e : SquierArrow (wreathPresentation Q x z v) G u w) (B : List (Block Q v))
    (hu : u = ([x] ++ blockWord Q v B) ++ [z]) :
    ∃ (B' : List (Block Q v)) (hw : w = ([x] ++ blockWord Q v B') ++ [z]),
      squierLoop x z B B' hu hw (arrowHom e) ∈
        (wreathHom x z (G := G) (Q := Q) (v := v)).range := by
  cases e with
  | loop g => exact ⟨B, hu, loop_mem_range B [] B (by simp) hu g (colourOf_zero_eq_one hu g)⟩
  | edge a b r hu₀ hw₀ =>
    have h : a ++ (wreathPresentation Q x z v).input (r, true) ++ b = word Q x z v B :=
      hu₀.symm.trans hu
    rcases Identification.step_cases hR h with ⟨q, L, C, M, s₀, s₀', hq, rfl, hC, rfl, rfl⟩ |
      ⟨hr, rfl, rfl⟩ | ⟨M, hr, -, -, -⟩ | ⟨hr, rfl, rfl⟩ | ⟨L, hr, -, -, -⟩
    · obtain ⟨q₁, d⟩ := q
      simp only [innerRule] at hq
      cases hq
      obtain ⟨C', hC'⟩ : ∃ C' : Block Q v, C'.1 = s₀ ++ Q.rhs q₁ ++ s₀' :=
        ⟨⟨_, .step s₀ s₀' (q₁, true) (hC ▸ C.2)⟩, rfl⟩
      exact ⟨L ++ C' :: M, hw₀.trans (by simp [blockWord_append, hC', wreathPresentation]),
        inner_mem (G := G) L M C C' _ (edgeHom (P := Q) (G := G) s₀ s₀' q₁ hC hC') hu _
          (edge_heq_context (G := G) L M s₀ s₀' q₁ hC hC' hu₀ hw₀).symm⟩
    · cases hr
      have hw : w = ([x] ++ blockWord Q v (baseBlock Q v :: B)) ++ [z] :=
        hw₀.trans (by simp [wreathPresentation, Identification.baseBlock])
      exact ⟨baseBlock Q v :: B, hw,
        (congrArg (· ∈ _) (squierLoop_left (G := G) B hu hw hu₀ hw₀)).mpr (one_mem _)⟩
    · cases hr
    · cases hr
      have hw : w = ([x] ++ blockWord Q v (B ++ [baseBlock Q v])) ++ [z] :=
        hw₀.trans (by simp [wreathPresentation, blockWord_append, Identification.baseBlock])
      exact ⟨B ++ [baseBlock Q v], hw,
        (congrArg (· ∈ _) (squierLoop_right (G := G) B hu hw hu₀ hw₀)).mpr shiftLoop_mem_range⟩
    · cases hr

theorem inv_arrow_mem (hR : Rigid Q x z v) [Subsingleton (G x)] [Subsingleton (G z)]
    {u w : List α} (e : SquierArrow (wreathPresentation Q x z v) G u w) (B : List (Block Q v))
    (hw : w = ([x] ++ blockWord Q v B) ++ [z]) :
    ∃ (B' : List (Block Q v)) (hu : u = ([x] ++ blockWord Q v B') ++ [z]),
      squierLoop x z B B' hw hu (inv (arrowHom e)) ∈
        (wreathHom x z (G := G) (Q := Q) (v := v)).range := by
  cases e with
  | loop g =>
    refine ⟨B, hw, ?_⟩
    rw [show inv (arrowHom (SquierArrow.loop (P := wreathPresentation Q x z v) _ g)) =
      loopHom _ g⁻¹ from inv_loopHom _ g]
    exact loop_mem_range B [] B (by simp) hw g⁻¹ (colourOf_zero_eq_one hw g⁻¹)
  | edge a b r hu₀ hw₀ =>
    have h : a ++ (wreathPresentation Q x z v).input (r, false) ++ b = word Q x z v B :=
      hw₀.symm.trans hw
    rcases Identification.step_cases hR h with ⟨q, L, C, M, s₀, s₀', hq, rfl, hC, rfl, rfl⟩ |
      ⟨hr, -, -⟩ | ⟨M, hr, rfl, rfl, rfl⟩ | ⟨hr, -, -⟩ | ⟨L, hr, rfl, rfl, rfl⟩
    · obtain ⟨q₁, d⟩ := q
      simp only [innerRule] at hq
      cases hq
      obtain ⟨C', hC'⟩ : ∃ C' : Block Q v, C'.1 = s₀ ++ Q.lhs q₁ ++ s₀' :=
        ⟨⟨_, .step s₀ s₀' (q₁, false) (hC ▸ C.2)⟩, rfl⟩
      obtain ⟨δ, hδ⟩ : ∃ δ : squierObject Q G C.1 ⟶ squierObject Q G C'.1,
          δ = inv (edgeHom (P := Q) (G := G) s₀ s₀' q₁ hC' hC) := ⟨_, rfl⟩
      have hu : u = ([x] ++ blockWord Q v (L ++ C' :: M)) ++ [z] :=
        hu₀.trans (by simp [blockWord_append, hC', wreathPresentation])
      have hf : HEq (inv (arrowHom (SquierArrow.edge (P := wreathPresentation Q x z v) (G := G) _ _
          (WreathName.inner q₁) hu₀ hw₀)))
          (lmap ([x] ++ blockWord Q v L) (rmap (blockWord Q v M ++ [z])
            (imap (x := x) (z := z) (v := v) δ))) := by
        rw [hδ, imap_inv, rmap_inv, lmap_inv]
        exact heq_inv (congrArg _ (hu₀.trans (by simp [hC', wreathPresentation])))
          (congrArg _ (hw₀.trans (by simp [hC, Presentation.input, wreathPresentation])))
          (edge_heq_context (G := G) L M s₀ s₀' q₁ hC' hC hu₀ hw₀).symm
      exact ⟨L ++ C' :: M, hu, inner_mem (G := G) L M C C' _ δ hw hu hf⟩
    · cases hr
    · cases hr
      have hu : u = ([x] ++ blockWord Q v M) ++ [z] :=
        hu₀.trans (by simp [wreathPresentation])
      refine ⟨M, hu, ?_⟩
      rw [squierLoop_inv hu hw]
      exact inv_mem_range ((congrArg (· ∈ _) (squierLoop_left (G := G) M hu hw hu₀ hw₀)).mpr
        (one_mem _))
    · cases hr
    · cases hr
      have hu : u = ([x] ++ blockWord Q v L) ++ [z] :=
        hu₀.trans (by simp [wreathPresentation])
      refine ⟨L, hu, ?_⟩
      rw [squierLoop_inv hu hw]
      exact inv_mem_range ((congrArg (· ∈ _) (squierLoop_right (G := G) L hu hw hu₀ hw₀)).mpr
        shiftLoop_mem_range)

theorem range_wreathHom (hR : Rigid Q x z v) [Subsingleton (G x)] [Subsingleton (G z)] :
    (wreathHom x z (G := G) (Q := Q) (v := v)).range = ⊤ := by
  have key : ∀ {u w : List α} (f : squierObject (wreathPresentation Q x z v) G u ⟶
      squierObject (wreathPresentation Q x z v) G w) (B : List (Block Q v))
      (hu : u = ([x] ++ blockWord Q v B) ++ [z]),
      ∃ (B' : List (Block Q v)) (hw : w = ([x] ++ blockWord Q v B') ++ [z]),
        squierLoop x z B B' hu hw f ∈ (wreathHom x z (G := G) (Q := Q) (v := v)).range := by
    intro u w f
    induction f using hom_induction with
    | arrow e => exact fun B hu => arrow_mem hR e B hu
    | inv_arrow e => exact fun B hw => inv_arrow_mem hR e B hw
    | id u =>
      intro B hu
      refine ⟨B, hu, ?_⟩
      rw [squierLoop_id]
      exact (wreathHom x z (G := G) (Q := Q) (v := v)).range.one_mem
    | comp f g hf hg =>
      intro B hu
      obtain ⟨B₁, h₁, m₁⟩ := hf B hu
      obtain ⟨B₂, h₂, m₂⟩ := hg B₁ h₁
      exact ⟨B₂, h₂, by rw [squierLoop_comp hu h₁ h₂]; exact mul_mem m₁ m₂⟩
  refine eq_top_iff.mpr fun f _ => ?_
  obtain ⟨B', hw, hm⟩ := key f [] rfl
  have hB : B' = [] := by
    have hb : blockWord Q v B' = [] := by simpa using hw.symm
    exact Identification.eq_nil_of_blockWord_eq_nil hR hb
  subst hB
  exact (congrArg (· ∈ (wreathHom x z (G := G) (Q := Q) (v := v)).range) (squierLoop_nil f)).mp hm

end Squier

end

end B0196
