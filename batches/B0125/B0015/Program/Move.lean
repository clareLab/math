module

public import B0015.Program.Layout

@[expose] public section

namespace B0015.Poly

open B0015.Statements B0015

def hd (k : ℕ) : Ex := .get 1 (.num k)

def atN : Ex := hd 0

def atGoal : Ex := hd 1

def atRound : Ex := hd 2

def atCount : Ex := hd 3

def atTodo : Ex := hd 4

def atKept : Ex := hd 5

def atFlag : Ex := hd 6

def atFround : Ex := hd 7

def atFlen : Ex := hd 8

def keptPos : Ex := addE (.num 9) (mulE atTodo atN)

def foundPos : Ex := addE keptPos (mulE atKept atN)

def posE (P : Ex) : Ex := addE P (addE (mulE (.bv 1) atN) (.bv 0))

def wordsAtG (P A : Ex) : Gen := .loop A (.loop atN (.push (.get 1 (posE P))))

def pushAll : List Ex → Gen
  | [] => .nil
  | e :: es => .app (.push e) (pushAll es)

def depE : Ex := depthE atN

def sideAt : Ex := sideE atN

def widthAt : Ex := widthE sideAt

def cutE (R : Ex → Ex → Ex) : Ex := lowTagE (R atCount (.bv 0)) atN depE sideAt

def ckE (u : Ex) : Ex :=
  .ifz u (.get 1 (addE (.num 9) (.bv 0)))
    (.get 1 (addE keptPos (addE (mulE (subE u (.num 1)) atN) (.bv 0))))

def skipE (R : Ex → Ex → Ex) : Ex := .ifz (ltE (.bv 1) (cutE R)) (addE (.bv 1) (.num 1)) (.bv 1)

def childE : Ex :=
  .ifz (eqE (.bv 0) atRound)
    (.get 1 (addE keptPos (addE (mulE (divE (.bv 1) (.num 2)) atN) (.bv 0))))
    (modE (.bv 1) (.num 2))

def hitE : Ex := eqE atCount atGoal

def sameG : Gen := .loop (.len 1) (.push (.get 1 (.bv 0)))

def growG : Gen :=
  .app
    (pushAll [atN, atGoal, addE atRound (.num 1), atCount, mulE (.num 2) atKept, .num 0, atFlag,
      atFround, atFlen])
    (.app (.loop (mulE (.num 2) atKept) (.loop atN (.push childE))) (wordsAtG foundPos atFlen))

def keepG : Gen := .loop (addE atKept (.num 1)) (.loop atN (.push (ckE (.bv 1))))

def tailG : Gen := wordsAtG (addE (.num 9) atN) (subE atTodo (.num 1))

def placeG : Gen :=
  .app
    (pushAll [atN, atGoal, atRound, atCount, subE atTodo (.num 1), addE atKept (.num 1), atFlag,
      atFround, atFlen])
    (.app tailG (.app keepG (wordsAtG foundPos atFlen)))

def dropG (R : Ex → Ex → Ex) : Gen := .loop atKept (.loop atN (.push (ckE (skipE R))))

def fullG (R : Ex → Ex → Ex) : Gen :=
  .app
    (pushAll [atN, atGoal, atRound, addE atCount (.num 1), subE atTodo (.num 1), atKept,
      .ifz hitE atFlag (.num 1), .ifz hitE atFround atRound,
      .ifz hitE atFlen (addE atKept (.num 1))])
    (.app tailG (.app (dropG R) (.ifz hitE (wordsAtG foundPos atFlen) keepG)))

def stepG (R : Ex → Ex → Ex) : Gen :=
  .ifz atTodo (.ifz (ltE atRound atN) sameG growG)
    (.ifz (eqE (addE atKept (.num 1)) widthAt) placeG (fullG R))

theorem sem_app (g h : Gen) (L : ℕ → List ℕ) (β : List ℕ) :
    (Gen.app g h).sem L β = g.sem L β ++ h.sem L β := rfl

theorem sem_ifzG (c : Ex) (g h : Gen) (L : ℕ → List ℕ) (β : List ℕ) :
    (Gen.ifz c g h).sem L β = if c.sem L β = 0 then g.sem L β else h.sem L β := rfl

theorem sem_pushAll (L : ℕ → List ℕ) (β : List ℕ) :
    ∀ es : List Ex, (pushAll es).sem L β = es.map fun e => e.sem L β
  | [] => rfl
  | e :: es => by
    rw [pushAll, sem_app, sem_pushAll L β es]
    rfl

theorem sem_loop2 {L : ℕ → List ℕ} (A N F : Ex) (m : ℕ) (hN : ∀ β, N.sem L β = m)
    (β : List ℕ) :
    (Gen.loop A (Gen.loop N (Gen.push F))).sem L β =
      grid (A.sem L β) m (fun a i => F.sem L (i :: a :: β)) := by
  simp only [Gen.sem, grid, hN]
  congr 1
  funext a
  exact flatMap_single_map _ _

theorem sem_sameG (L : ℕ → List ℕ) (β : List ℕ) : sameG.sem L β = L 1 := by
  simp only [sameG, Gen.sem, Ex.sem, List.getD_cons_zero]
  rw [flatMap_single_map]
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.length_map, List.length_range] at h1
  simp [List.getD_eq_getElem?_getD, h1]

section Sem

variable {L : ℕ → List ℕ} {n goal : ℕ} {s : Search.Config}

theorem sem_hd (hL : L 1 = encCfg n goal s) {k : ℕ} (hk : k < 9) (β : List ℕ) :
    (hd k).sem L β = (topOf n goal s).getD k 0 := by
  show (L 1).getD k 0 = _
  rw [hL]
  exact enc_top n goal s hk

theorem sem_atN (hL : L 1 = encCfg n goal s) (β : List ℕ) : atN.sem L β = n :=
  sem_hd hL (k := 0) (by norm_num) β

theorem sem_atGoal (hL : L 1 = encCfg n goal s) (β : List ℕ) : atGoal.sem L β = goal :=
  sem_hd hL (k := 1) (by norm_num) β

theorem sem_atRound (hL : L 1 = encCfg n goal s) (β : List ℕ) : atRound.sem L β = s.round :=
  sem_hd hL (k := 2) (by norm_num) β

theorem sem_atCount (hL : L 1 = encCfg n goal s) (β : List ℕ) : atCount.sem L β = s.count :=
  sem_hd hL (k := 3) (by norm_num) β

theorem sem_atTodo (hL : L 1 = encCfg n goal s) (β : List ℕ) :
    atTodo.sem L β = s.todo.length :=
  sem_hd hL (k := 4) (by norm_num) β

theorem sem_atKept (hL : L 1 = encCfg n goal s) (β : List ℕ) :
    atKept.sem L β = s.kept.length :=
  sem_hd hL (k := 5) (by norm_num) β

theorem sem_atFlag (hL : L 1 = encCfg n goal s) (β : List ℕ) :
    atFlag.sem L β = fFlag s.found :=
  sem_hd hL (k := 6) (by norm_num) β

theorem sem_atFround (hL : L 1 = encCfg n goal s) (β : List ℕ) :
    atFround.sem L β = fRound s.found :=
  sem_hd hL (k := 7) (by norm_num) β

theorem sem_atFlen (hL : L 1 = encCfg n goal s) (β : List ℕ) :
    atFlen.sem L β = (fRows s.found).length :=
  sem_hd hL (k := 8) (by norm_num) β

theorem sem_keptPos (hL : L 1 = encCfg n goal s) (β : List ℕ) :
    keptPos.sem L β = 9 + s.todo.length * n := by
  rw [keptPos, sem_addE, sem_mulE, sem_atTodo hL, sem_atN hL]
  rfl

theorem sem_foundPos (hL : L 1 = encCfg n goal s) (β : List ℕ) :
    foundPos.sem L β = 9 + s.todo.length * n + s.kept.length * n := by
  rw [foundPos, sem_addE, sem_mulE, sem_keptPos hL, sem_atKept hL, sem_atN hL]

theorem sem_posE (hL : L 1 = encCfg n goal s) (P : Ex) {p : ℕ} (hP : ∀ β, P.sem L β = p)
    (i a : ℕ) (β : List ℕ) : (posE P).sem L (i :: a :: β) = p + (a * n + i) := by
  rw [posE, sem_addE, sem_addE, sem_mulE, hP, sem_atN hL]
  rfl

theorem sem_wordsAtG (hL : L 1 = encCfg n goal s) (P : Ex) {p : ℕ} (hP : ∀ β, P.sem L β = p)
    (A : Ex) (β : List ℕ) :
    (wordsAtG P A).sem L β =
      grid (A.sem L β) n (fun a i => (encCfg n goal s).getD (p + (a * n + i)) 0) := by
  rw [wordsAtG, sem_loop2 _ _ _ n (sem_atN hL)]
  congr 1
  funext a i
  show (L 1).getD ((posE P).sem L (i :: a :: β)) 0 = _
  rw [sem_posE hL P hP, hL]

theorem sem_widthAt (hL : L 1 = encCfg n goal s) (β : List ℕ) :
    widthAt.sem L β = Search.width (Search.depth n) := by
  rw [widthAt]
  exact sem_widthE L β (by rw [sideAt, sem_sideE, sem_atN hL])

theorem sem_cutE (R : Ex → Ex → Ex) (ys : List Word)
    (hR : ∀ j i β, (R j i).sem L β = bitNat (wordBit (ys.getD (j.sem L β) []) (i.sem L β)))
    (hL : L 1 = encCfg n goal s) (β : List ℕ) :
    (cutE R).sem L β = Search.lowTagAt n (Search.depth n) (wordBit (ys.getD s.count [])) := by
  have hw : ∀ i, (R atCount (.bv 0)).sem L (i :: β) = bitNat (wordBit (ys.getD s.count []) i) := by
    intro i
    rw [hR, sem_atCount hL]
    rfl
  have hm : sideAt.sem L β = 2 ^ depE.sem L β := by
    rw [sideAt, depE, sem_sideE, sem_depthE]
  rw [cutE, sem_lowTagE atN depE sideAt hw hm, depE, sem_depthE, sem_atN hL]

theorem sem_ckE (hL : L 1 = encCfg n goal s) {c : Word} {todo : List Word}
    (hc : s.todo = c :: todo) (u : Ex) {i a v : ℕ} (β : List ℕ)
    (hu : u.sem L (i :: a :: β) = v) (hv : v < s.kept.length + 1) (hi : i < n) :
    (ckE u).sem L (i :: a :: β) = bitNat (wordBit ((c :: s.kept).getD v []) i) := by
  simp only [ckE, Ex.sem, sem_addE, sem_mulE, sem_subE, hu, sem_keptPos hL, sem_atN hL, hL,
    List.getD_cons_zero]
  rcases v with _ | v
  · rw [ite_eq_left rfl, show 9 + i = 9 + (0 * n + i) by simp,
      enc_todo (by rw [hc]; simp) hi, hc]
    rfl
  · rw [ite_eq_right (by omega : v + 1 ≠ 0), Nat.add_sub_cancel, enc_kept (by omega) hi]
    rfl

theorem seg_tail (hL : L 1 = encCfg n goal s) {c : Word} {todo : List Word}
    (hc : s.todo = c :: todo) (β : List ℕ) : tailG.sem L β = bits n todo := by
  rw [tailG, sem_wordsAtG hL _ (p := 9 + n) (fun β => by rw [sem_addE, sem_atN hL]; rfl),
    sem_subE, sem_atTodo hL, bits, hc]
  have e : (Ex.num 1).sem L β = 1 := rfl
  rw [e, List.length_cons, Nat.add_sub_cancel]
  apply grid_congr
  intro a ha i hi
  rw [show 9 + n + (a * n + i) = 9 + ((a + 1) * n + i) by rw [Nat.add_mul, Nat.one_mul]; omega,
    enc_todo (by rw [hc]; simp; omega) hi, hc]
  rfl

theorem seg_found (hL : L 1 = encCfg n goal s) (β : List ℕ) :
    (wordsAtG foundPos atFlen).sem L β = bits n (fRows s.found) := by
  rw [sem_wordsAtG hL _ (sem_foundPos hL), sem_atFlen hL, bits]
  apply grid_congr
  intro a ha i hi
  exact enc_found ha hi

theorem seg_keep (hL : L 1 = encCfg n goal s) {c : Word} {todo : List Word}
    (hc : s.todo = c :: todo) (β : List ℕ) : keepG.sem L β = bits n (c :: s.kept) := by
  rw [keepG, sem_loop2 _ _ _ n (sem_atN hL), sem_addE, sem_atKept hL, bits]
  apply grid_congr
  intro a ha i hi
  exact sem_ckE hL hc (.bv 1) β rfl ha hi

theorem seg_drop (R : Ex → Ex → Ex) (ys : List Word)
    (hR : ∀ j i β, (R j i).sem L β = bitNat (wordBit (ys.getD (j.sem L β) []) (i.sem L β)))
    (hL : L 1 = encCfg n goal s) {c : Word} {todo : List Word} (hc : s.todo = c :: todo)
    (hW : s.kept.length + 1 = Search.width (Search.depth n)) (β : List ℕ) :
    (dropG R).sem L β = bits n ((c :: s.kept).eraseIdx
      (Search.lowTagAt n (Search.depth n) (wordBit (ys.getD s.count [])))) := by
  have he := Search.lowTagAt_lt (n := n) (d := Search.depth n) (wordBit (ys.getD s.count []))
  rw [← hW] at he
  have hlen : ((c :: s.kept).eraseIdx
      (Search.lowTagAt n (Search.depth n) (wordBit (ys.getD s.count [])))).length =
      s.kept.length := by
    rw [List.length_eraseIdx, ite_eq_left (by rw [List.length_cons]; exact he)]
    simp
  rw [dropG, sem_loop2 _ _ _ n (sem_atN hL), sem_atKept hL, bits, hlen]
  apply grid_congr
  intro a ha i hi
  rw [getD_eraseIdx]
  refine sem_ckE hL hc (skipE R) β ?_ (by split_ifs <;> omega) hi
  show (if (ltE (.bv 1) (cutE R)).sem L (i :: a :: β) = 0 then
    (addE (.bv 1) (.num 1)).sem L (i :: a :: β) else (Ex.bv 1).sem L (i :: a :: β)) = _
  rw [sem_ltE, sem_addE, sem_cutE R ys hR hL]
  generalize Search.lowTagAt n (Search.depth n) (wordBit (ys.getD s.count [])) = e
  by_cases h : a < e <;> simp [h, Ex.sem]

theorem seg_grow (hL : L 1 = encCfg n goal s) (hr : s.round < n)
    (hk : ∀ w ∈ s.kept, w.length = n) (β : List ℕ) :
    (Gen.loop (mulE (.num 2) atKept) (Gen.loop atN (Gen.push childE))).sem L β =
      bits n (s.kept.flatMap (Search.childrenAt s.round)) := by
  rw [sem_loop2 _ _ _ n (sem_atN hL), bits, length_children, sem_mulE, sem_atKept hL]
  apply grid_congr
  intro a ha i hi
  have hw : a / 2 < s.kept.length := by
    have : (Ex.num 2).sem L β = 2 := rfl
    rw [this] at ha
    omega
  have hlen : (s.kept.getD (a / 2) []).length = n := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hw, Option.getD_some]
    exact hk _ (List.getElem_mem hw)
  rw [getD_children _ _ _ (by have : (Ex.num 2).sem L β = 2 := rfl; rw [this] at ha; exact ha),
    wordBit_set _ _ _ (by rw [hlen]; exact hr)]
  simp only [childE, Ex.sem, sem_eqE, sem_addE, sem_mulE, sem_divE, sem_modE, sem_keptPos hL,
    sem_atN hL, sem_atRound hL, hL, List.getD_cons_succ, List.getD_cons_zero]
  by_cases h : i = s.round
  · rw [ite_eq_left h, ite_eq_left h, ite_eq_right one_ne_zero, bitNat_mod]
  · rw [ite_eq_right h, ite_eq_right h, ite_eq_left rfl]
    exact enc_kept hw hi

end Sem

end B0015.Poly
