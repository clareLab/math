module

public import B0015.Program.Cut
public import B0015.Program.Scan
public import B0015.Program.Steps
public import B0015.Program.Query
public import B0015.Concrete.Final

@[expose] public section

namespace B0015.Poly

open B0015.Statements B0015

def rowsBitE : Ex :=
  .ifz (ltE (.bv 0) atFlen) (.num 0)
    (.ifz (ltE (.bv 1) atN) (.num 0)
      (.get 1 (addE foundPos (addE (mulE (.bv 0) atN) (.bv 1)))))

def askG : Gen :=
  .ifz atFlag (.push (.num 0))
    (.app (.push (.num 1)) (cnfG 0 (.num 0) atN (depthE atN) (sideE atN) atFround rowsBitE))

def keptBitE : Ex := .ifz (ltE (.bv 0) atN) (.num 0) (.get 1 (posE keptPos))

def pickE : Ex := .fold atKept atKept (.ifz (holdsE keptBitE) (.bv 0) (.bv 1))

def answerG : Gen :=
  .lett pickE
    (.ifz (ltE (.bv 0) atKept) (.push (.num 0))
      (.app (.push (.num 1)) (.app (.push atN) (.loop atN (.push (.get 1 (posE keptPos)))))))

theorem rows_word {n : ℕ} {rows : List Word} (hw : ∀ w ∈ rows, w.length = n) {t i : ℕ}
    (ht : t < rows.length) (hi : n ≤ i) : wordBit (rows.getD t []) i = false := by
  have hm : rows.getD t [] ∈ rows := by
    rw [List.getD_eq_getElem _ _ ht]
    exact List.getElem_mem ht
  exact List.getD_eq_default _ _ (by rw [hw _ hm]; exact hi)

section Sem

variable {L : ℕ → List ℕ} {G : CNF} {post : List ℕ} {n goal : ℕ} {s : Search.Config}

theorem sem_rowsBitE (hL : L 1 = encCfg n goal s) (hw : ∀ w ∈ fRows s.found, w.length = n)
    (t i : ℕ) (β : List ℕ) :
    rowsBitE.sem L (t :: i :: β) = bitNat (Search.rowsAt (fRows s.found) t i) := by
  simp only [rowsBitE, Ex.sem, sem_ltE, sem_addE, sem_mulE, sem_atFlen hL, sem_atN hL,
    sem_foundPos hL, List.getD_cons_zero, List.getD_cons_succ]
  by_cases ht : t < (fRows s.found).length
  · by_cases hi : i < n
    · rw [ite_eq_left ht, ite_eq_left hi, ite_eq_right Nat.one_ne_zero,
        ite_eq_right Nat.one_ne_zero, hL, enc_found ht hi]
      rfl
    · rw [ite_eq_left ht, ite_eq_right hi, ite_eq_right Nat.one_ne_zero,
        ite_eq_left (rfl : (0 : ℕ) = 0)]
      show 0 = bitNat (wordBit _ i)
      rw [rows_word hw ht (by omega)]
      rfl
  · rw [ite_eq_right ht, ite_eq_left (rfl : (0 : ℕ) = 0)]
    show 0 = bitNat (wordBit ((fRows s.found).getD t []) i)
    rw [List.getD_eq_default _ _ (by omega)]
    rfl

theorem sem_askG (hL0 : L 0 = serCNF G ++ post) (hL : L 1 = encCfg n goal s)
    (hw : ∀ e ∈ s.found, ∀ w ∈ e.1, w.length = n) (β : List ℕ) :
    askG.sem L β = serOption serCNF (s.found.map fun e =>
      Search.queryAt n (Search.depth n) G (Search.rowsAt e.1) e.2) := by
  rw [askG, sem_ifzG, sem_atFlag hL]
  cases hf : s.found with
  | none => rfl
  | some e =>
    have hr : ∀ w ∈ fRows s.found, w.length = n := by
      rw [hf]
      exact hw e hf
    have hbit : ∀ t i, rowsBitE.sem L (t :: i :: β) = bitNat (Search.rowsAt e.1 t i) := by
      intro t i
      rw [sem_rowsBitE hL hr t i β, hf]
      rfl
    rw [show fFlag (some e) = 1 from rfl, ite_eq_right Nat.one_ne_zero, sem_app,
      sem_cnfG L β atN (depthE atN) (sideE atN) atFround rowsBitE (q := 0) (b := .num 0)
        (D := Search.depth n) (lay_zero hL0) rfl (by rw [sem_depthE, sem_atN hL])
        (by rw [sem_sideE, sem_atN hL]) hbit, sem_atN hL, sem_atFround hL, hf]
    rfl

theorem sem_keptBitE (hL : L 1 = encCfg n goal s) (hk : ∀ w ∈ s.kept, w.length = n) {a : ℕ}
    (ha : a < s.kept.length) (v : ℕ) (rest : List ℕ) :
    keptBitE.sem L (v :: a :: rest) = bitNat (wordBit (s.kept.getD a []) v) := by
  simp only [keptBitE, Ex.sem, sem_ltE, sem_atN hL, sem_posE hL keptPos (sem_keptPos hL),
    List.getD_cons_zero]
  by_cases hv : v < n
  · rw [ite_eq_left hv, ite_eq_right Nat.one_ne_zero, hL, enc_kept ha hv]
  · rw [ite_eq_right hv, ite_eq_left (rfl : (0 : ℕ) = 0), rows_word hk ha (by omega)]
    rfl

theorem sem_pickStep (hL0 : L 0 = serCNF G ++ post) (hL : L 1 = encCfg n goal s)
    (hk : ∀ w ∈ s.kept, w.length = n) (β : List ℕ) {i : ℕ} (hi : i < s.kept.length) (x : ℕ) :
    (Ex.ifz (holdsE keptBitE) (.bv 0) (.bv 1)).sem L (i :: x :: β) =
      if holds (wordBit (s.kept.getD i [])) G = true then i else x := by
  show (if (holdsE keptBitE).sem L (i :: x :: β) = 0 then i else x) = _
  exact if_congr (holdsE_eq_zero hL0 (fun v => sem_keptBitE hL hk hi v (x :: β))) rfl rfl

theorem sem_pickE (hL0 : L 0 = serCNF G ++ post) (hL : L 1 = encCfg n goal s)
    (hk : ∀ w ∈ s.kept, w.length = n) (β : List ℕ) :
    pickE.sem L β = ((List.range s.kept.length).find?
      (fun a => holds (wordBit (s.kept.getD a [])) G)).getD s.kept.length := by
  show dfold (fun i x => (Ex.ifz (holdsE keptBitE) (.bv 0) (.bv 1)).sem L (i :: x :: β))
    (atKept.sem L β) (atKept.sem L β) = _
  rw [sem_atKept hL,
    dfold_congr (f := fun i x => (Ex.ifz (holdsE keptBitE) (.bv 0) (.bv 1)).sem L (i :: x :: β))
      (g := fun i x => if holds (wordBit (s.kept.getD i [])) G = true then i else x) _ _
      (fun i hi x => sem_pickStep hL0 hL hk β hi x),
    dfold_find (fun i => holds (wordBit (s.kept.getD i [])) G = true)]
  simp only [Bool.decide_eq_true]

theorem sem_answerG (hL0 : L 0 = serCNF G ++ post) (hL : L 1 = encCfg n goal s)
    (hk : ∀ w ∈ s.kept, w.length = n) (β : List ℕ) :
    answerG.sem L β = serOption serBits (s.kept.find? fun w => holds (wordBit w) G) := by
  have hfind : s.kept.find? (fun w => holds (wordBit w) G) =
      ((List.range s.kept.length).find? (fun a => holds (wordBit (s.kept.getD a [])) G)).map
        (fun a => s.kept.getD a []) := by
    have h := List.find?_map (p := fun w => holds (wordBit w) G) (f := fun a => s.kept.getD a [])
      (l := List.range s.kept.length)
    rw [map_range_getD] at h
    exact h
  show (Gen.ifz (ltE (.bv 0) atKept) _ _).sem L (pickE.sem L β :: β) = _
  rw [sem_pickE hL0 hL hk β, hfind, sem_ifzG, sem_ltE, sem_atKept hL]
  cases hr : (List.range s.kept.length).find? (fun a => holds (wordBit (s.kept.getD a [])) G) with
  | none =>
    rw [show (Ex.bv 0).sem L (Option.getD none s.kept.length :: β) = s.kept.length from rfl,
      ite_eq_right (Nat.lt_irrefl _), ite_eq_left (rfl : (0 : ℕ) = 0)]
    rfl
  | some a =>
    have ha : a < s.kept.length := List.mem_range.mp (List.mem_of_find?_eq_some hr)
    have hm : s.kept.getD a [] ∈ s.kept := by
      rw [List.getD_eq_getElem _ _ ha]
      exact List.getElem_mem ha
    have hloop : (Gen.loop atN (.push (.get 1 (posE keptPos)))).sem L (a :: β) =
        (s.kept.getD a []).map bitNat := by
      show (List.range (atN.sem L (a :: β))).flatMap
        (fun i => [(L 1).getD ((posE keptPos).sem L (i :: a :: β)) 0]) = _
      rw [flatMap_single_map, sem_atN hL]
      apply List.ext_getElem
        (by rw [List.length_map, List.length_map, List.length_range, hk _ hm])
      intro i h1 h2
      have hi : i < n := by simpa using h1
      have hi' : i < (s.kept.getD a []).length := by simpa using h2
      rw [List.getElem_map, List.getElem_range, List.getElem_map,
        sem_posE hL keptPos (sem_keptPos hL), hL, enc_kept ha hi]
      unfold wordBit
      rw [List.getD_eq_getElem _ _ hi']
    rw [show (Ex.bv 0).sem L ((some a).getD s.kept.length :: β) = a from rfl,
      ite_eq_left ha, ite_eq_right Nat.one_ne_zero]
    show [(Ex.num 1).sem L (a :: β)] ++ ([atN.sem L (a :: β)] ++
      (Gen.loop atN (.push (.get 1 (posE keptPos)))).sem L (a :: β)) =
      1 :: (s.kept.getD a []).length :: (s.kept.getD a []).map bitNat
    rw [hloop, sem_atN hL, hk _ hm]
    rfl

end Sem

theorem poly_rowsBitE : rowsBitE.PolyBounded :=
  poly_ifz (poly_ltE (poly_bv 0) (poly_hd 8)) (poly_num 0)
    (poly_ifz (poly_ltE (poly_bv 1) (poly_hd 0)) (poly_num 0)
      (poly_get 1 (poly_addE poly_foundPos (poly_addE (poly_mulE (poly_bv 0) (poly_hd 0))
          (poly_bv 1)))))

theorem poly_askG : askG.PolyBounded :=
  poly_ifzG (poly_hd 6) (poly_push (poly_num 0))
    (poly_app (poly_push (poly_num 1))
      (poly_cnfG 0 (poly_num 0) (poly_hd 0) (poly_depthE (poly_hd 0)) (poly_sideE (poly_hd 0))
          (poly_hd 7)
        poly_rowsBitE))

theorem poly_keptBitE : keptBitE.PolyBounded :=
  poly_ifz (poly_ltE (poly_bv 0) (poly_hd 0)) (poly_num 0) (poly_get 1 (poly_posE poly_keptPos))

theorem poly_pickE : pickE.PolyBounded := by
  have hk : ∀ (L : ℕ → List ℕ) β, atKept.sem L β = (L 1).getD 5 0 := fun _ _ => rfl
  refine poly_fold_le (poly_hd 5) (poly_hd 5) (poly_ifz (poly_holdsE poly_keptBitE) (poly_bv 0)
      (poly_bv 1))
    Polynomial.X (fun V L β _ hL => ?_) (fun V L β _ hL i hi a ha => ?_)
  · rw [Polynomial.eval_X, hk]
    exact (getD_le_enc _ _).trans (hL 1)
  · rw [Polynomial.eval_X] at ha ⊢
    have hb : atKept.sem L β ≤ V := by
      rw [hk]
      exact (getD_le_enc _ _).trans (hL 1)
    show (if (holdsE keptBitE).sem L (i :: a :: β) = 0 then i else a) ≤ V
    split_ifs <;> omega

theorem poly_answerG : answerG.PolyBounded :=
  poly_lett poly_pickE
    (poly_ifzG (poly_ltE (poly_bv 0) (poly_hd 5)) (poly_push (poly_num 0))
      (poly_app (poly_push (poly_num 1)) (poly_app (poly_push (poly_hd 0))
        (poly_loop (poly_hd 0) (poly_push (poly_get 1 (poly_posE poly_keptPos)))))))

theorem fullSer_lay (x : CNF × List Word) :
    fullSer x = serCNF x.1 ++ (serWords x.2 ++ offsets (serCNF x.1).length x.2) := by
  rw [fullSer, List.append_assoc]

theorem cut_read (x : CNF × List Word) (L : ℕ → List ℕ) (hL : L 0 = fullSer x) (j i : Ex)
    (β : List ℕ) :
    (cutReadE j i).sem L β = bitNat (wordBit (x.2.getD (j.sem L β) []) (i.sem L β)) :=
  cutReadE_sem (post := []) (by rw [hL, fullSer, List.append_nil]) j i

theorem sem_inputs (x : CNF × List Word) :
    varCountE.sem (inL (fullSer x)) [] = varCount x.1 ∧
      cutCountE.sem (inL (fullSer x)) [] = x.2.length := by
  have h0 : inL (fullSer x) 0 = fullSer x := by simp [inL]
  exact ⟨sem_varCountE (h0.trans (fullSer_lay x)) [],
    cutCountE_sem (G := x.1) (post := offsets (serCNF x.1).length x.2) h0⟩

theorem twoLists_zero (l st : List ℕ) : twoLists l st 0 = l := by simp [twoLists]

theorem polyMap_ask :
    PolyMap fullSer (serOption serCNF) (fun x : CNF × List Word => Search.nextAt x.1 x.2) := by
  refine PolyMap.of_moves cutReadE (fun j i hj hi => poly_cutReadE hj hi) varCountE cutCountE askG
    poly_varCountE poly_cutCountE poly_askG Prod.snd cut_read ?_
  intro x
  obtain ⟨hn, hg⟩ := sem_inputs x
  rw [hn, hg]
  have hs := Search.cycleAt_fits (n := varCount x.1) (d := Search.depth (varCount x.1))
    x.2.length x.2
  exact sem_askG ((twoLists_zero _ _).trans (fullSer_lay x)) (twoLists_one _ _)
    (fun e he => (hs.2.2.2.2.2.2 e he).2.1) _

theorem polyMap_answer :
    PolyMap fullSer (serOption serBits) (fun x : CNF × List Word => Search.outAt x.1 x.2) := by
  refine PolyMap.of_moves cutReadE (fun j i hj hi => poly_cutReadE hj hi) varCountE cutCountE
    answerG poly_varCountE poly_cutCountE poly_answerG Prod.snd cut_read ?_
  intro x
  obtain ⟨hn, hg⟩ := sem_inputs x
  rw [hn, hg]
  have hs := Search.cycleAt_fits (n := varCount x.1) (d := Search.depth (varCount x.1))
    x.2.length x.2
  exact sem_answerG ((twoLists_zero _ _).trans (fullSer_lay x)) (twoLists_one _ _) hs.2.2.2.2.2.1 _

theorem polyMap_nextAt :
    PolyMap (fun x : CNF × List Word => serCNF x.1 ++ serWords x.2) (serOption serCNF)
      (fun x => Search.nextAt x.1 x.2) :=
  PolyMap.comp polyMap_cut polyMap_ask

theorem polyMap_outAt :
    PolyMap (fun x : CNF × List Word => serCNF x.1 ++ serWords x.2) (serOption serBits)
      (fun x => Search.outAt x.1 x.2) :=
  PolyMap.comp polyMap_cut polyMap_answer

theorem machine_poly : Search.machine.Poly := by
  obtain ⟨F₁, h₁, e₁⟩ := polyMap_nextAt
  obtain ⟨F₂, h₂, e₂⟩ := polyMap_outAt
  unfold Adaptive.Poly
  refine ⟨⟨F₁, h₁, fun G ys => ?_⟩, ⟨F₂, h₂, fun G ys => ?_⟩⟩
  · rw [Search.machine_nextAt]
    exact e₁ (G, ys)
  · rw [Search.machine_outAt]
    exact e₂ (G, ys)

end B0015.Poly

namespace B0015

theorem half_radius_search : B0015.Statements.HalfRadiusSearch :=
  Search.search_of_poly Poly.machine_poly

end B0015
