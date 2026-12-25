module

public import B0015.Program.Move

@[expose] public section

namespace B0015.Poly

open B0015.Statements B0015

theorem move_nil_lt {n d goal r cnt : ℕ} {ys : List Word} {kept : List Word}
    {found : Option (List Word × ℕ)} (hr : r < n) :
    Search.moveAt n d ys goal ⟨r, [], kept, cnt, found⟩ =
      ⟨r + 1, kept.flatMap (Search.childrenAt r), [], cnt, found⟩ := by
  simp [Search.moveAt, hr]

theorem move_nil_ge {n d goal r cnt : ℕ} {ys : List Word} {kept : List Word}
    {found : Option (List Word × ℕ)} (hr : ¬ r < n) :
    Search.moveAt n d ys goal ⟨r, [], kept, cnt, found⟩ = ⟨r, [], kept, cnt, found⟩ := by
  simp [Search.moveAt, hr]

theorem move_cons_short {n d goal r cnt : ℕ} {ys : List Word} {c : Word}
    {todo kept : List Word} {found : Option (List Word × ℕ)}
    (hW : ¬ kept.length + 1 = Search.width d) :
    Search.moveAt n d ys goal ⟨r, c :: todo, kept, cnt, found⟩ =
      ⟨r, todo, c :: kept, cnt, found⟩ := by
  simp [Search.moveAt, Search.placeAt, hW]

theorem move_cons_full {n d goal r cnt : ℕ} {ys : List Word} {c : Word}
    {todo kept : List Word} {found : Option (List Word × ℕ)}
    (hW : kept.length + 1 = Search.width d) :
    Search.moveAt n d ys goal ⟨r, c :: todo, kept, cnt, found⟩ =
      ⟨r, todo, (c :: kept).eraseIdx (Search.lowTagAt n d (wordBit (ys.getD cnt []))), cnt + 1,
        if cnt = goal then some (c :: kept, r) else found⟩ := by
  simp [Search.moveAt, Search.placeAt, hW]

theorem length_drop {c : Word} {kept : List Word} {e : ℕ} (he : e < kept.length + 1) :
    ((c :: kept).eraseIdx e).length = kept.length := by
  rw [List.length_eraseIdx, ite_eq_left (by rw [List.length_cons]; exact he)]
  simp

section Sem

variable {L : ℕ → List ℕ} {n goal : ℕ} {s : Search.Config}

theorem sem_growG (hL : L 1 = encCfg n goal s) (hr : s.round < n)
    (hk : ∀ w ∈ s.kept, w.length = n) (β : List ℕ) :
    growG.sem L β =
      encCfg n goal ⟨s.round + 1, s.kept.flatMap (Search.childrenAt s.round), [], s.count,
        s.found⟩ := by
  rw [growG, sem_app, sem_app, sem_pushAll, seg_grow hL hr hk, seg_found hL, encCfg]
  congr 1
  simp only [topOf, length_children]
  simp [Ex.sem, sem_atN hL, sem_atGoal hL, sem_atRound hL, sem_atCount hL,
    sem_atKept hL, sem_atFlag hL, sem_atFround hL, sem_atFlen hL]

theorem sem_placeG (hL : L 1 = encCfg n goal s) {c : Word} {todo : List Word}
    (hc : s.todo = c :: todo) (β : List ℕ) :
    placeG.sem L β = encCfg n goal ⟨s.round, todo, c :: s.kept, s.count, s.found⟩ := by
  rw [placeG, sem_app, sem_app, sem_app, sem_pushAll, seg_tail hL hc, seg_keep hL hc,
    seg_found hL, encCfg]
  congr 1
  · simp [topOf, Ex.sem, sem_atN hL, sem_atGoal hL, sem_atRound hL, sem_atCount hL,
      sem_atTodo hL, sem_atKept hL, sem_atFlag hL, sem_atFround hL, sem_atFlen hL, hc]

theorem sem_hitE (hL : L 1 = encCfg n goal s) (β : List ℕ) :
    hitE.sem L β = if s.count = goal then 1 else 0 := by
  rw [hitE, sem_eqE, sem_atCount hL, sem_atGoal hL]

theorem sem_fullG (R : Ex → Ex → Ex) (ys : List Word)
    (hR : ∀ j i β, (R j i).sem L β = bitNat (wordBit (ys.getD (j.sem L β) []) (i.sem L β)))
    (hL : L 1 = encCfg n goal s) {c : Word} {todo : List Word} (hc : s.todo = c :: todo)
    (hW : s.kept.length + 1 = Search.width (Search.depth n)) (β : List ℕ) :
    (fullG R).sem L β =
      encCfg n goal ⟨s.round, todo, (c :: s.kept).eraseIdx
        (Search.lowTagAt n (Search.depth n) (wordBit (ys.getD s.count []))), s.count + 1,
        if s.count = goal then some (c :: s.kept, s.round) else s.found⟩ := by
  have he := Search.lowTagAt_lt (n := n) (d := Search.depth n) (wordBit (ys.getD s.count []))
  rw [← hW] at he
  have hlen := length_drop (c := c) he
  rw [fullG, sem_app, sem_app, sem_app, sem_pushAll, seg_tail hL hc,
    seg_drop R ys hR hL hc hW, sem_ifzG, sem_hitE hL, encCfg]
  by_cases hg : s.count = goal
  · rw [ite_eq_left hg, ite_eq_right one_ne_zero, seg_keep hL hc]
    congr 1
    · simp only [topOf, hlen]
      simp [Ex.sem, sem_atN hL, sem_atGoal hL, sem_atRound hL, sem_atCount hL,
        sem_atTodo hL, sem_atKept hL, sem_hitE hL, hg, hc, fFlag, fRound, fRows]
    · simp [hg, fRows]
  · rw [ite_eq_right hg, ite_eq_left rfl, seg_found hL]
    congr 1
    · simp only [topOf, hlen]
      simp [Ex.sem, sem_atN hL, sem_atGoal hL, sem_atRound hL, sem_atCount hL,
        sem_atTodo hL, sem_atKept hL, sem_atFlag hL, sem_atFround hL, sem_atFlen hL,
        sem_hitE hL, hg, hc]
    · simp [hg]

theorem sem_stepG (R : Ex → Ex → Ex) (ys : List Word)
    (hR : ∀ j i β, (R j i).sem L β = bitNat (wordBit (ys.getD (j.sem L β) []) (i.sem L β)))
    (hL : L 1 = encCfg n goal s) (hs : s.Fits n (Search.depth n)) (β : List ℕ) :
    (stepG R).sem L β = encCfg n goal (Search.moveAt n (Search.depth n) ys goal s) := by
  obtain ⟨r, todo, kept, cnt, found⟩ := s
  cases todo with
  | nil =>
    have hT : atTodo.sem L β = 0 := sem_atTodo hL β
    rw [stepG, sem_ifzG, ite_eq_left hT, sem_ifzG, sem_ltE, sem_atRound hL, sem_atN hL]
    by_cases hr : r < n
    · rw [ite_eq_left hr, ite_eq_right one_ne_zero, move_nil_lt hr]
      exact sem_growG hL hr hs.2.2.2.2.2.1 β
    · rw [ite_eq_right hr, ite_eq_left rfl, sem_sameG, hL, move_nil_ge hr]
  | cons c todo =>
    have hT : atTodo.sem L β ≠ 0 := by
      rw [sem_atTodo hL]
      simp
    rw [stepG, sem_ifzG, ite_eq_right hT, sem_ifzG, sem_eqE, sem_addE, sem_atKept hL,
      sem_widthAt hL]
    rw [show (⟨r, c :: todo, kept, cnt, found⟩ : Search.Config).kept.length +
      (Ex.num 1).sem L β = kept.length + 1 from rfl]
    by_cases hW : kept.length + 1 = Search.width (Search.depth n)
    · rw [ite_eq_left hW, ite_eq_right one_ne_zero, move_cons_full hW]
      exact sem_fullG R ys hR hL rfl hW β
    · rw [ite_eq_right hW, ite_eq_left rfl, move_cons_short hW]
      exact sem_placeG hL rfl β

end Sem

def AllPoly : List Ex → Prop
  | [] => True
  | e :: es => e.PolyBounded ∧ AllPoly es

theorem poly_pushAll : ∀ es : List Ex, AllPoly es → (pushAll es).PolyBounded
  | [], _ => poly_nil
  | _ :: es, h => poly_app (poly_push h.1) (poly_pushAll es h.2)

theorem poly_hd (k : ℕ) : (hd k).PolyBounded := poly_get 1 (poly_num k)

theorem poly_keptPos : keptPos.PolyBounded :=
  poly_addE (poly_num 9) (poly_mulE (poly_hd 4) (poly_hd 0))

theorem poly_foundPos : foundPos.PolyBounded :=
  poly_addE poly_keptPos (poly_mulE (poly_hd 5) (poly_hd 0))

theorem poly_posE {P : Ex} (hP : P.PolyBounded) : (posE P).PolyBounded :=
  poly_addE hP (poly_addE (poly_mulE (poly_bv 1) (poly_hd 0)) (poly_bv 0))

theorem poly_wordsAtG {P A : Ex} (hP : P.PolyBounded) (hA : A.PolyBounded) :
    (wordsAtG P A).PolyBounded :=
  poly_loop hA (poly_loop (poly_hd 0) (poly_push (poly_get 1 (poly_posE hP))))

theorem poly_widthAt : widthAt.PolyBounded := poly_widthE (poly_sideE (poly_hd 0))

theorem poly_cutE {R : Ex → Ex → Ex}
    (gR : ∀ j i, j.PolyBounded → i.PolyBounded → (R j i).PolyBounded) : (cutE R).PolyBounded :=
  poly_lowTagE (gR _ _ (poly_hd 3) (poly_bv 0)) (poly_hd 0) (poly_depthE (poly_hd 0)) (poly_sideE
      (poly_hd 0))

theorem poly_ckE {u : Ex} (hu : u.PolyBounded) : (ckE u).PolyBounded :=
  poly_ifz hu (poly_get 1 (poly_addE (poly_num 9) (poly_bv 0)))
    (poly_get 1 (poly_addE poly_keptPos (poly_addE (poly_mulE (poly_subE hu (poly_num 1))
        (poly_hd 0))
      (poly_bv 0))))

theorem poly_skipE {R : Ex → Ex → Ex} (gR : ∀ j i,
    j.PolyBounded → i.PolyBounded → (R j i).PolyBounded) : (skipE R).PolyBounded :=
  poly_ifz (poly_ltE (poly_bv 1) (poly_cutE gR)) (poly_addE (poly_bv 1) (poly_num 1)) (poly_bv 1)

theorem poly_childE : childE.PolyBounded :=
  poly_ifz (poly_eqE (poly_bv 0) (poly_hd 2))
    (poly_get 1 (poly_addE poly_keptPos (poly_addE (poly_mulE (poly_divE (poly_bv 1) (poly_num 2))
        (poly_hd 0))
      (poly_bv 0))))
    (poly_modE (poly_bv 1) (poly_num 2))

theorem poly_hitE : hitE.PolyBounded := poly_eqE (poly_hd 3) (poly_hd 1)

theorem poly_sameG : sameG.PolyBounded :=
  poly_loop (poly_len 1) (poly_push (poly_get 1 (poly_bv 0)))

theorem poly_growG : growG.PolyBounded :=
  poly_app
    (poly_pushAll _ ⟨poly_hd 0, poly_hd 1, poly_addE (poly_hd 2) (poly_num 1), poly_hd 3,
      poly_mulE (poly_num 2) (poly_hd 5), poly_num 0, poly_hd 6, poly_hd 7, poly_hd 8, trivial⟩)
    (poly_app (poly_loop (poly_mulE (poly_num 2) (poly_hd 5)) (poly_loop (poly_hd 0)
        (poly_push poly_childE)))
      (poly_wordsAtG poly_foundPos (poly_hd 8)))

theorem poly_keepG : keepG.PolyBounded :=
  poly_loop (poly_addE (poly_hd 5) (poly_num 1)) (poly_loop (poly_hd 0) (poly_push (poly_ckE
      (poly_bv 1))))

theorem poly_tailG : tailG.PolyBounded :=
  poly_wordsAtG (poly_addE (poly_num 9) (poly_hd 0)) (poly_subE (poly_hd 4) (poly_num 1))

theorem poly_placeG : placeG.PolyBounded :=
  poly_app
    (poly_pushAll _ ⟨poly_hd 0, poly_hd 1, poly_hd 2, poly_hd 3, poly_subE (poly_hd 4) (poly_num 1),
      poly_addE (poly_hd 5) (poly_num 1), poly_hd 6, poly_hd 7, poly_hd 8, trivial⟩)
    (poly_app poly_tailG (poly_app poly_keepG (poly_wordsAtG poly_foundPos (poly_hd 8))))

theorem poly_dropG {R : Ex → Ex → Ex} (gR : ∀ j i,
    j.PolyBounded → i.PolyBounded → (R j i).PolyBounded) : (dropG R).PolyBounded :=
  poly_loop (poly_hd 5) (poly_loop (poly_hd 0) (poly_push (poly_ckE (poly_skipE gR))))

theorem poly_fullG {R : Ex → Ex → Ex} (gR : ∀ j i,
    j.PolyBounded → i.PolyBounded → (R j i).PolyBounded) : (fullG R).PolyBounded :=
  poly_app
    (poly_pushAll _ ⟨poly_hd 0, poly_hd 1, poly_hd 2, poly_addE (poly_hd 3) (poly_num 1),
      poly_subE (poly_hd 4) (poly_num 1), poly_hd 5, poly_ifz poly_hitE (poly_hd 6) (poly_num 1),
      poly_ifz poly_hitE (poly_hd 7) (poly_hd 2),
      poly_ifz poly_hitE (poly_hd 8) (poly_addE (poly_hd 5) (poly_num 1)), trivial⟩)
    (poly_app poly_tailG (poly_app (poly_dropG gR)
      (poly_ifzG poly_hitE (poly_wordsAtG poly_foundPos (poly_hd 8)) poly_keepG)))

theorem poly_stepG {R : Ex → Ex → Ex} (gR : ∀ j i,
    j.PolyBounded → i.PolyBounded → (R j i).PolyBounded) : (stepG R).PolyBounded :=
  poly_ifzG (poly_hd 4) (poly_ifzG (poly_ltE (poly_hd 2) (poly_hd 0)) poly_sameG poly_growG)
    (poly_ifzG (poly_eqE (poly_addE (poly_hd 5) (poly_num 1)) poly_widthAt) poly_placeG
        (poly_fullG gR))

end B0015.Poly
