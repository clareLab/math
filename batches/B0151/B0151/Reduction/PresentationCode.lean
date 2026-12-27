module

public import B0151.Reduction.LinearPrimrec
public import B0151.Reduction.Transfer
public import Mathlib.Data.List.Infix

@[expose] public section

namespace B0151

open B0040

def cleanList (n : ℕ) (u : List (ℕ × Bool)) : List (ℕ × Bool) := u.filter fun z => decide (z.1 < n)

theorem listOfWord_wordOfList (n : ℕ) (u : List (ℕ × Bool)) :
    listOfWord n (wordOfList n u) = cleanList n u := by
  induction u with
  | nil => rfl
  | cons z u ih =>
    by_cases h : z.1 < n
    · have e : wordOfList n (z :: u) = (⟨z.1, h⟩, z.2) :: wordOfList n u := by
        simp [wordOfList, h]
      rw [e, cleanList, List.filter_cons_of_pos (by simpa using h)]
      exact congrArg (List.cons z) ih
    · have e : wordOfList n (z :: u) = wordOfList n u := by
        simp [wordOfList, h]
      rw [e, cleanList, List.filter_cons_of_neg (by simpa using h)]
      exact ih

theorem listOfWord_injective (n : ℕ) : Function.Injective (listOfWord n) :=
  List.map_injective_iff.mpr fun _ _ h => Prod.ext (Fin.ext (Prod.mk.inj h).1) (Prod.mk.inj h).2

def relWordsList (n : ℕ) (rels : List (List (ℕ × Bool))) : List (List (ℕ × Bool)) :=
  rels.map (cleanList n) ++
    (List.range n).flatMap fun i => [[(i, true), (i, false)], [(i, false), (i, true)]]

def prefixList (n : ℕ) (rels : List (List (ℕ × Bool))) (w : List (ℕ × Bool)) :
    List (List (ℕ × Bool)) :=
  (relWordsList n rels ++ [cleanList n w]).flatMap List.inits

def letterList (n : ℕ) : List (ℕ × Bool) := (List.range n).flatMap fun a => [(a, true), (a, false)]

def letterRaw {n : ℕ} (l : Fin n × Bool) : ℕ × Bool := (l.1.val, l.2)

theorem letterRaw_injective (n : ℕ) : Function.Injective (letterRaw (n := n)) :=
  fun _ _ h => Prod.ext (Fin.ext (Prod.mk.inj h).1) (Prod.mk.inj h).2

theorem mem_letterList {n : ℕ} {z : ℕ × Bool} :
    z ∈ letterList n ↔ ∃ l : Fin n × Bool, letterRaw l = z := by
  obtain ⟨a, b⟩ := z
  simp only [letterList, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil,
    or_false, letterRaw, Prod.mk.injEq]
  constructor
  · rintro ⟨a', ha', ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact ⟨(⟨_, ha'⟩, true), rfl, rfl⟩
    · exact ⟨(⟨_, ha'⟩, false), rfl, rfl⟩
  · rintro ⟨⟨i, b'⟩, rfl, rfl⟩
    cases b' <;> simp [i.2]

section Presentation

variable {n : ℕ} {rels : List (List (ℕ × Bool))} {w : List (ℕ × Bool)}

theorem mem_relWordsList {y : List (ℕ × Bool)} : y ∈ relWordsList n rels ↔
    ∃ u ∈ (presentationOfLists n rels).relWords, listOfWord n u = y := by
  have hR : (presentationOfLists n rels).relWords = rels.map (wordOfList n) ++
      (List.finRange n).flatMap fun i => [[(i, true), (i, false)], [(i, false), (i, true)]] := rfl
  rw [hR]
  constructor
  · intro hy
    rcases List.mem_append.mp hy with hy | hy
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hy
      exact ⟨wordOfList n r, List.mem_append_left _ (List.mem_map_of_mem hr),
        listOfWord_wordOfList n r⟩
    · obtain ⟨i, hi, hy⟩ := List.mem_flatMap.mp hy
      rw [List.mem_range] at hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl
      · exact ⟨[(⟨i, hi⟩, true), (⟨i, hi⟩, false)], List.mem_append_right _
          (List.mem_flatMap.mpr ⟨⟨i, hi⟩, List.mem_finRange _, List.Mem.head _⟩), rfl⟩
      · exact ⟨[(⟨i, hi⟩, false), (⟨i, hi⟩, true)], List.mem_append_right _
          (List.mem_flatMap.mpr ⟨⟨i, hi⟩, List.mem_finRange _,
            List.Mem.tail _ (List.Mem.head _)⟩), rfl⟩
  · rintro ⟨u, hu, rfl⟩
    rcases List.mem_append.mp hu with hu | hu
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hu
      rw [listOfWord_wordOfList]
      exact List.mem_append_left _ (List.mem_map_of_mem hr)
    · obtain ⟨i, -, hu⟩ := List.mem_flatMap.mp hu
      refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨i.val, List.mem_range.mpr i.2, ?_⟩)
      rcases List.mem_cons.mp hu with rfl | hu
      · exact List.Mem.head _
      · rcases List.mem_cons.mp hu with rfl | hu
        · exact List.Mem.tail _ (List.Mem.head _)
        · exact absurd hu List.not_mem_nil

theorem prefix_map_iff {α β : Type*} (f : α → β) {y : List β} {l : List α} :
    y <+: l.map f ↔ ∃ u, u <+: l ∧ u.map f = y := by
  constructor
  · intro h
    refine ⟨l.take y.length, List.take_prefix _ _, ?_⟩
    rw [List.map_take, ← List.prefix_iff_eq_take.mp h]
  · rintro ⟨u, hu, rfl⟩
    exact hu.map f

theorem mem_prefixList {y : List (ℕ × Bool)} : y ∈ prefixList n rels w ↔
    ∃ u : (presentationOfLists n rels).Pref (wordOfList n w), listOfWord n u.1 = y := by
  constructor
  · intro hy
    obtain ⟨v, hv, hy⟩ := List.mem_flatMap.mp hy
    rw [List.mem_inits] at hy
    rcases List.mem_append.mp hv with hv | hv
    · obtain ⟨u, hu, rfl⟩ := mem_relWordsList.mp hv
      obtain ⟨u', hu', rfl⟩ := (prefix_map_iff _).mp hy
      exact ⟨⟨u', (presentationOfLists n rels).mem_prefixes.mpr
        ⟨u, List.mem_append_left _ hu, hu'⟩⟩, rfl⟩
    · rw [List.mem_singleton] at hv
      subst hv
      rw [← listOfWord_wordOfList] at hy
      obtain ⟨u', hu', rfl⟩ := (prefix_map_iff _).mp hy
      exact ⟨⟨u', (presentationOfLists n rels).mem_prefixes.mpr
        ⟨wordOfList n w, List.mem_append_right _ (List.Mem.head _), hu'⟩⟩, rfl⟩
  · rintro ⟨⟨u, hu⟩, rfl⟩
    obtain ⟨v, hv, hu⟩ := (presentationOfLists n rels).mem_prefixes.mp hu
    refine List.mem_flatMap.mpr ?_
    rcases List.mem_append.mp hv with hv | hv
    · exact ⟨listOfWord n v, List.mem_append_left _ (mem_relWordsList.mpr ⟨v, hv, rfl⟩),
        (List.mem_inits _ _).mpr (hu.map _)⟩
    · obtain rfl := List.mem_singleton.mp hv
      refine ⟨cleanList n w, List.mem_append_right _ (List.mem_singleton_self _), ?_⟩
      rw [List.mem_inits, ← listOfWord_wordOfList]
      exact hu.map _

end Presentation

section Variables

def pvRaw {P : FinPres} {W : Word P.n} (x : PrefVar P W) : (ℕ × ℕ) × List (ℕ × Bool) :=
  ((x.i.val, x.j.val), listOfWord P.n x.b.1)

theorem pvRaw_injective {P : FinPres} {W : Word P.n} :
    Function.Injective (pvRaw (P := P) (W := W)) := by
  rintro ⟨i, j, b⟩ ⟨i', j', b'⟩ h
  simp only [pvRaw, Prod.mk.injEq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have e1 : i = i' := Fin.ext h1
  have e2 : j = j' := Fin.ext h2
  have e3 : b = b' := Subtype.ext (listOfWord_injective _ h3)
  subst e1 e2 e3
  rfl

def pvList (ys : List (List (ℕ × Bool))) : List ((ℕ × ℕ) × List (ℕ × Bool)) :=
  ys.flatMap fun y => [((0, 0), y), ((0, 1), y), ((1, 0), y), ((1, 1), y)]

def pvPairList (ys : List (List (ℕ × Bool))) :
    List (((ℕ × ℕ) × List (ℕ × Bool)) × ((ℕ × ℕ) × List (ℕ × Bool))) :=
  (pvList ys).flatMap fun a => ((pvList ys).filter fun b => decide (a ≠ b)).map fun b => (a, b)

variable {n : ℕ} {rels : List (List (ℕ × Bool))} {w : List (ℕ × Bool)}

theorem mem_pvList {z : (ℕ × ℕ) × List (ℕ × Bool)} : z ∈ pvList (prefixList n rels w) ↔
    ∃ x : PrefVar (presentationOfLists n rels) (wordOfList n w), pvRaw x = z := by
  simp only [pvList, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨y, hy, h⟩
    obtain ⟨u, rfl⟩ := mem_prefixList.mp hy
    rcases h with rfl | rfl | rfl | rfl
    · exact ⟨⟨0, 0, u⟩, rfl⟩
    · exact ⟨⟨0, 1, u⟩, rfl⟩
    · exact ⟨⟨1, 0, u⟩, rfl⟩
    · exact ⟨⟨1, 1, u⟩, rfl⟩
  · rintro ⟨⟨i, j, u⟩, rfl⟩
    refine ⟨listOfWord n u.1, mem_prefixList.mpr ⟨u, rfl⟩, ?_⟩
    fin_cases i <;> fin_cases j <;> simp [pvRaw] <;> rfl

theorem mem_pvPairList {z : ((ℕ × ℕ) × List (ℕ × Bool)) × ((ℕ × ℕ) × List (ℕ × Bool))} :
    z ∈ pvPairList (prefixList n rels w) ↔
      ∃ xx : PrefVarPair (presentationOfLists n rels) (wordOfList n w),
        (pvRaw xx.1.1, pvRaw xx.1.2) = z := by
  simp only [pvPairList, List.mem_flatMap, List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨a, ha, b, ⟨hb, hab⟩, rfl⟩
    obtain ⟨x, rfl⟩ := mem_pvList.mp ha
    obtain ⟨y, rfl⟩ := mem_pvList.mp hb
    exact ⟨⟨(x, y), fun h => hab (congrArg pvRaw h)⟩, rfl⟩
  · rintro ⟨⟨⟨x, y⟩, hxy⟩, rfl⟩
    exact ⟨pvRaw x, mem_pvList.mpr ⟨x, rfl⟩, pvRaw y, ⟨mem_pvList.mpr ⟨y, rfl⟩,
      fun h => hxy (pvRaw_injective h)⟩, rfl⟩

def ciRaw {P : FinPres} {p : ℕ} (c : ChainIdx P p) : (ℕ × Bool) × ℕ × ℕ :=
  (letterRaw c.l, c.k.val, c.i.val)

theorem ciRaw_injective {P : FinPres} {p : ℕ} : Function.Injective (ciRaw (P := P) (p := p)) := by
  rintro ⟨l, k, i⟩ ⟨l', k', i'⟩ h
  simp only [ciRaw, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  have e1 : l = l' := letterRaw_injective _ h1
  have e2 : k = k' := Fin.ext h2
  have e3 : i = i' := Fin.ext h3
  subst e1 e2 e3
  rfl

def ciList (n p : ℕ) : List ((ℕ × Bool) × ℕ × ℕ) :=
  (letterList n).flatMap fun l => (List.range 4).flatMap fun k =>
    (List.range (p - 1)).map fun i => (l, k, i)

theorem mem_ciList {p : ℕ} {z : (ℕ × Bool) × ℕ × ℕ} :
    z ∈ ciList n p ↔ ∃ c : ChainIdx (presentationOfLists n rels) p, ciRaw c = z := by
  obtain ⟨l, k, i⟩ := z
  simp only [ciList, List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨l', hl, k', hk, i', hi, rfl, rfl, rfl⟩
    obtain ⟨l'', rfl⟩ := mem_letterList.mp hl
    exact ⟨⟨l'', ⟨k', hk⟩, ⟨i', hi⟩⟩, rfl⟩
  · rintro ⟨⟨l', k', i'⟩, h⟩
    simp only [ciRaw, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨_, mem_letterList.mpr ⟨l', rfl⟩, k', k'.2, i', i'.2, rfl, rfl, rfl⟩

def sideRaw : Side → Bool
  | .L => false
  | .R => true

def cinstRaw {P : FinPres} {W : Word P.n} : CInst P W → (Bool × List (ℕ × Bool)) × ℕ
  | .left l k => ((false, [letterRaw l]), k.val)
  | .right d k => ((true, listOfWord P.n d.1.1), k.val)

theorem cinstRaw_injective {P : FinPres} {W : Word P.n} :
    Function.Injective (cinstRaw (P := P) (W := W)) := by
  rintro (⟨l, k⟩ | ⟨d, k⟩) (⟨l', k'⟩ | ⟨d', k'⟩) h <;>
    simp only [cinstRaw, Prod.mk.injEq, List.cons.injEq, and_true, true_and, Bool.false_eq_true,
      false_and, Bool.true_eq_false] at h
  · obtain ⟨h1, h2⟩ := h
    rw [letterRaw_injective _ h1, Fin.ext h2]
  · obtain ⟨h1, h2⟩ := h
    have e : d = d' := Subtype.ext (Subtype.ext (listOfWord_injective _ h1))
    rw [e, Fin.ext h2]

def cinstList (n : ℕ) (rels : List (List (ℕ × Bool))) (w : List (ℕ × Bool)) :
    List ((Bool × List (ℕ × Bool)) × ℕ) :=
  ((letterList n).flatMap fun l => (List.range 4).map fun k => ((false, [l]), k)) ++
    ((prefixList n rels w).filter fun d => decide (d ≠ [])).flatMap fun d =>
      (List.range 4).map fun k => ((true, d), k)

theorem mem_cinstList {z : (Bool × List (ℕ × Bool)) × ℕ} : z ∈ cinstList n rels w ↔
    ∃ ι : CInst (presentationOfLists n rels) (wordOfList n w), cinstRaw ι = z := by
  simp only [cinstList, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range,
    List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro (⟨l, hl, k, hk, rfl⟩ | ⟨d, ⟨hd, hne⟩, k, hk, rfl⟩)
    · obtain ⟨l', rfl⟩ := mem_letterList.mp hl
      exact ⟨.left l' ⟨k, hk⟩, rfl⟩
    · obtain ⟨u, rfl⟩ := mem_prefixList.mp hd
      refine ⟨.right ⟨u, fun h => hne ?_⟩ ⟨k, hk⟩, rfl⟩
      rw [h]
      rfl
  · rintro ⟨⟨l, k⟩ | ⟨d, k⟩, rfl⟩
    · exact Or.inl ⟨_, mem_letterList.mpr ⟨l, rfl⟩, k, k.2, rfl⟩
    · refine Or.inr ⟨_, ⟨mem_prefixList.mpr ⟨d.1, rfl⟩, ?_⟩, k, k.2, rfl⟩
      intro h
      exact d.2 (List.map_eq_nil_iff.mp h)

def instRaw {P : FinPres} {W : Word P.n} : Inst P W → ((Bool × List (ℕ × Bool)) × ℕ) ⊕ Bool
  | .chain ι => .inl (cinstRaw ι)
  | .endpt β => .inr β

theorem instRaw_injective {P : FinPres} {W : Word P.n} :
    Function.Injective (instRaw (P := P) (W := W)) := by
  rintro (ι | β) (ι' | β') h <;> simp only [instRaw, Sum.inl.injEq, Sum.inr.injEq,
    reduceCtorEq] at h
  · rw [cinstRaw_injective h]
  · rw [h]

def instList (n : ℕ) (rels : List (List (ℕ × Bool))) (w : List (ℕ × Bool)) :
    List (((Bool × List (ℕ × Bool)) × ℕ) ⊕ Bool) :=
  (cinstList n rels w).map Sum.inl ++ [Sum.inr true, Sum.inr false]

theorem mem_instList {z : ((Bool × List (ℕ × Bool)) × ℕ) ⊕ Bool} : z ∈ instList n rels w ↔
    ∃ ι : Inst (presentationOfLists n rels) (wordOfList n w), instRaw ι = z := by
  simp only [instList, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro (⟨c, hc, rfl⟩ | rfl | rfl)
    · obtain ⟨ι, rfl⟩ := mem_cinstList.mp hc
      exact ⟨.chain ι, rfl⟩
    · exact ⟨.endpt true, rfl⟩
    · exact ⟨.endpt false, rfl⟩
  · rintro ⟨ι | β, rfl⟩
    · exact Or.inl ⟨_, mem_cinstList.mpr ⟨ι, rfl⟩, rfl⟩
    · cases β
      · exact Or.inr (Or.inr rfl)
      · exact Or.inr (Or.inl rfl)

def vpvRaw (s : Bool) (y : List (ℕ × Bool)) : (ℕ × ℕ) × List (ℕ × Bool) :=
  if s then ((0, 1), y) else ((1, 0), y)

def fixedRaw (c : (Bool × List (ℕ × Bool)) × ℕ) : (ℕ × ℕ) × List (ℕ × Bool) :=
  if c.2 = 0 then ((0, 0), c.1.2.dropLast) else if c.2 = 1 then vpvRaw c.1.1 c.1.2.dropLast
  else if c.2 = 2 then ((0, 0), c.1.2) else vpvRaw c.1.1 c.1.2.dropLast

def incomingRaw (c : (Bool × List (ℕ × Bool)) × ℕ) : (ℕ × ℕ) × List (ℕ × Bool) :=
  if c.2 = 0 then vpvRaw c.1.1 c.1.2.dropLast else if c.2 = 1 then ((0, 0), c.1.2.dropLast)
  else if c.2 = 2 then vpvRaw c.1.1 c.1.2.dropLast else ((0, 0), c.1.2)

theorem foldl_last {α : Type*} (l : List α) (d : α) (h : l ≠ []) :
    l.foldl (fun _ a => a) d = l.getLast h := by
  induction l generalizing d with
  | nil => exact absurd rfl h
  | cons a l ih =>
    rcases l with _ | ⟨b, l⟩
    · rfl
    · rw [List.foldl_cons, ih _ (List.cons_ne_nil _ _), List.getLast_cons_cons]

def letterOfRaw (c : (Bool × List (ℕ × Bool)) × ℕ) : ℕ × Bool :=
  c.1.2.foldl (fun _ a => a) (0, false)

variable {P : FinPres} {W : Word P.n}

theorem cinstRaw_side (ι : CInst P W) : (cinstRaw ι).1.1 = sideRaw ι.side := by
  cases ι <;> rfl

theorem cinstRaw_idx (ι : CInst P W) : (cinstRaw ι).2 = ι.idx.val := by
  cases ι <;> rfl

theorem cinstRaw_src (ι : CInst P W) : (cinstRaw ι).1.2.dropLast = listOfWord P.n ι.src.1 := by
  cases ι with
  | left l k => rfl
  | right d k => simp [cinstRaw, CInst.src, listOfWord, List.map_dropLast]

theorem cinstRaw_tgt (ι : CInst P W) : (cinstRaw ι).1.2 = listOfWord P.n ι.tgt.1 := by
  cases ι <;> rfl

theorem dropLast_tgt (ι : CInst P W) :
    (listOfWord P.n ι.tgt.1).dropLast = listOfWord P.n ι.src.1 := by
  rw [← cinstRaw_tgt, cinstRaw_src]

theorem letterOfRaw_cinstRaw (ι : CInst P W) : letterOfRaw (cinstRaw ι) = letterRaw ι.letter := by
  cases ι with
  | left l k => rfl
  | right d k =>
    simp only [letterOfRaw, cinstRaw, CInst.letter, listOfWord]
    rw [foldl_last _ _ (by simpa using d.2), List.getLast_map]
    rfl

theorem pvRaw_vPrefVar (σ : Side) (x : P.Pref W) :
    pvRaw (CInst.vPrefVar σ x) = vpvRaw (sideRaw σ) (listOfWord P.n x.1) := by
  cases σ <;> rfl

theorem fixedRaw_cinstRaw (ι : CInst P W) : fixedRaw (cinstRaw ι) = pvRaw ι.fixed := by
  have hi := cinstRaw_idx ι
  simp only [fixedRaw, CInst.fixed, cinstRaw_tgt, dropLast_tgt, cinstRaw_side, hi]
  rcases (show ι.idx.val = 0 ∨ ι.idx.val = 1 ∨ ι.idx.val = 2 ∨ ι.idx.val = 3 by omega)
    with h | h | h | h <;> simp only [h, ↓reduceIte, pvRaw_vPrefVar] <;> rfl

theorem incomingRaw_cinstRaw (ι : CInst P W) : incomingRaw (cinstRaw ι) = pvRaw ι.incoming := by
  have hi := cinstRaw_idx ι
  simp only [incomingRaw, CInst.incoming, cinstRaw_tgt, dropLast_tgt, cinstRaw_side, hi]
  rcases (show ι.idx.val = 0 ∨ ι.idx.val = 1 ∨ ι.idx.val = 2 ∨ ι.idx.val = 3 by omega)
    with h | h | h | h <;> simp only [h, ↓reduceIte, pvRaw_vPrefVar] <;> rfl

end Variables

section Primrec

theorem primrec_cleanList : Primrec₂ cleanList :=
  primrec_listFilter (p := fun (a : ℕ × List (ℕ × Bool)) (z : ℕ × Bool) => z.1 < a.1)
    Primrec.snd (Primrec.nat_lt.comp (Primrec.fst.comp Primrec.snd) (Primrec.fst.comp Primrec.fst))

theorem primrec_relWordsList : Primrec₂ relWordsList := by
  have hg : Primrec₂ fun (_ : ℕ × List (List (ℕ × Bool))) (i : ℕ) =>
      [[(i, true), (i, false)], [(i, false), (i, true)]] :=
    Primrec.list_cons.comp (Primrec.list_cons.comp (Primrec.pair Primrec.snd (Primrec.const true))
      (Primrec.list_cons.comp (Primrec.pair Primrec.snd (Primrec.const false))
        (Primrec.const [])))
      (Primrec.list_cons.comp (Primrec.list_cons.comp (Primrec.pair Primrec.snd
        (Primrec.const false)) (Primrec.list_cons.comp (Primrec.pair Primrec.snd
          (Primrec.const true)) (Primrec.const []))) (Primrec.const []))
  exact Primrec.list_append.comp (Primrec.list_map Primrec.snd
    (primrec_cleanList.comp (Primrec.fst.comp Primrec.fst) Primrec.snd))
    (Primrec.list_flatMap (Primrec.list_range.comp Primrec.fst) hg)

def initsStep (a : ℕ × Bool) (acc : List (List (ℕ × Bool))) : List (List (ℕ × Bool)) :=
  [] :: acc.map (List.cons a)

theorem inits_eq_foldr (l : List (ℕ × Bool)) : l.inits = l.foldr initsStep [[]] := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.inits_cons, List.foldr_cons, ← ih, initsStep]

theorem primrec_inits : Primrec (List.inits : List (ℕ × Bool) → List (List (ℕ × Bool))) :=
  (Primrec.list_foldr (f := id) (g := fun _ => [[]]) (h := fun _ p => initsStep p.1 p.2)
    Primrec.id (Primrec.const _) (Primrec.list_cons.comp (Primrec.const [])
      (Primrec.list_map (Primrec.snd.comp Primrec.snd)
        (Primrec.list_cons.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
          Primrec.snd)))).of_eq fun l => (inits_eq_foldr l).symm

abbrev PresInput := (ℕ × List (List (ℕ × Bool))) × List (ℕ × Bool)

theorem primrec_prefixList : Primrec fun x : PresInput => prefixList x.1.1 x.1.2 x.2 :=
  Primrec.list_flatMap (Primrec.list_append.comp (primrec_relWordsList.comp
    (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.fst))
    (Primrec.list_cons.comp (primrec_cleanList.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
      (Primrec.const []))) (primrec_inits.comp Primrec.snd)

theorem primrec_letterList : Primrec letterList :=
  Primrec.list_flatMap Primrec.list_range (Primrec.list_cons.comp
    (Primrec.pair Primrec.snd (Primrec.const true)) (Primrec.list_cons.comp
      (Primrec.pair Primrec.snd (Primrec.const false)) (Primrec.const [])))

theorem primrec_pvList : Primrec pvList :=
  Primrec.list_flatMap Primrec.id (Primrec.list_cons.comp (Primrec.pair (Primrec.const (0, 0))
    Primrec.snd) (Primrec.list_cons.comp (Primrec.pair (Primrec.const (0, 1)) Primrec.snd)
      (Primrec.list_cons.comp (Primrec.pair (Primrec.const (1, 0)) Primrec.snd)
        (Primrec.list_cons.comp (Primrec.pair (Primrec.const (1, 1)) Primrec.snd)
          (Primrec.const [])))))

theorem primrec_pvPairList : Primrec pvPairList := by
  have hf : Primrec₂ fun (ys : List (List (ℕ × Bool))) (a : (ℕ × ℕ) × List (ℕ × Bool)) =>
      ((pvList ys).filter fun b => decide (a ≠ b)).map fun b => (a, b) :=
    Primrec.list_map (primrec_listFilter
      (p := fun (c : List (List (ℕ × Bool)) × ((ℕ × ℕ) × List (ℕ × Bool))) b => c.2 ≠ b)
      (primrec_pvList.comp Primrec.fst) (Primrec.eq.comp (Primrec.snd.comp Primrec.fst)
        Primrec.snd).not) (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd)
  exact Primrec.list_flatMap primrec_pvList hf

theorem primrec_ciList (p : ℕ) : Primrec fun n => ciList n p :=
  Primrec.list_flatMap primrec_letterList (Primrec.list_flatMap (Primrec.const (List.range 4))
    (Primrec.list_map (Primrec.const (List.range (p - 1)))
      (Primrec.pair (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
        (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd))))

theorem primrec_cinstList :
    Primrec fun x : PresInput => cinstList x.1.1 x.1.2 x.2 := by
  have h1 : Primrec fun x : PresInput => (letterList x.1.1).flatMap fun l =>
      (List.range 4).map fun k => ((false, [l]), k) :=
    Primrec.list_flatMap (primrec_letterList.comp (Primrec.fst.comp Primrec.fst))
      (Primrec.list_map (Primrec.const (List.range 4)) (Primrec.pair (Primrec.pair
        (Primrec.const false) (Primrec.list_cons.comp (Primrec.snd.comp Primrec.fst)
          (Primrec.const []))) Primrec.snd))
  have hd : Primrec fun x : PresInput =>
      (prefixList x.1.1 x.1.2 x.2).filter fun d => decide (d ≠ []) :=
    primrec_listFilter (p := fun _ d => d ≠ []) primrec_prefixList
      (Primrec.eq.comp Primrec.snd (Primrec.const [])).not
  have h2 : Primrec fun x : PresInput =>
      ((prefixList x.1.1 x.1.2 x.2).filter fun d => decide (d ≠ [])).flatMap fun d =>
        (List.range 4).map fun k => ((true, d), k) :=
    Primrec.list_flatMap hd (Primrec.list_map (Primrec.const (List.range 4))
      (Primrec.pair (Primrec.pair (Primrec.const true) (Primrec.snd.comp Primrec.fst))
        Primrec.snd))
  exact Primrec.list_append.comp h1 h2

theorem primrec_instList : Primrec fun x : PresInput => instList x.1.1 x.1.2 x.2 :=
  Primrec.list_append.comp (Primrec.list_map primrec_cinstList
    (Primrec.sumInl.comp Primrec.snd)) (Primrec.const _)

theorem primrec_vpvRaw : Primrec₂ vpvRaw :=
  Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const true))
    (Primrec.pair (Primrec.const (0, 1)) Primrec.snd)
    (Primrec.pair (Primrec.const (1, 0)) Primrec.snd)

theorem primrec_dropLast : Primrec (List.dropLast : List (ℕ × Bool) → List (ℕ × Bool)) :=
  (Primrec.list_take.comp (Primrec.nat_sub.comp Primrec.list_length (Primrec.const 1))
    Primrec.id).of_eq fun l => by rw [List.dropLast_eq_take]; rfl

theorem primrec_fixedRaw : Primrec fixedRaw := by
  have hk : Primrec fun c : (Bool × List (ℕ × Bool)) × ℕ => c.2 := Primrec.snd
  have hs : Primrec fun c : (Bool × List (ℕ × Bool)) × ℕ => c.1.1 :=
    Primrec.fst.comp Primrec.fst
  have hd : Primrec fun c : (Bool × List (ℕ × Bool)) × ℕ => c.1.2 :=
    Primrec.snd.comp Primrec.fst
  have hsrc := primrec_dropLast.comp hd
  have hv := primrec_vpvRaw.comp hs hsrc
  exact Primrec.ite (Primrec.eq.comp hk (Primrec.const 0))
    (Primrec.pair (Primrec.const (0, 0)) hsrc) (Primrec.ite (Primrec.eq.comp hk (Primrec.const 1))
      hv (Primrec.ite (Primrec.eq.comp hk (Primrec.const 2)) (Primrec.pair (Primrec.const (0, 0))
        hd) hv))

theorem primrec_incomingRaw : Primrec incomingRaw := by
  have hk : Primrec fun c : (Bool × List (ℕ × Bool)) × ℕ => c.2 := Primrec.snd
  have hs : Primrec fun c : (Bool × List (ℕ × Bool)) × ℕ => c.1.1 :=
    Primrec.fst.comp Primrec.fst
  have hd : Primrec fun c : (Bool × List (ℕ × Bool)) × ℕ => c.1.2 :=
    Primrec.snd.comp Primrec.fst
  have hsrc := primrec_dropLast.comp hd
  have hv := primrec_vpvRaw.comp hs hsrc
  exact Primrec.ite (Primrec.eq.comp hk (Primrec.const 0)) hv
    (Primrec.ite (Primrec.eq.comp hk (Primrec.const 1)) (Primrec.pair (Primrec.const (0, 0)) hsrc)
      (Primrec.ite (Primrec.eq.comp hk (Primrec.const 2)) hv
        (Primrec.pair (Primrec.const (0, 0)) hd)))

theorem primrec_letterOfRaw : Primrec letterOfRaw :=
  Primrec.list_foldl (f := fun c : (Bool × List (ℕ × Bool)) × ℕ => c.1.2)
    (g := fun _ => (0, false)) (h := fun _ p => p.2) (Primrec.snd.comp Primrec.fst)
    (Primrec.const (0, false)) (Primrec.snd.comp Primrec.snd)

end Primrec

end B0151
