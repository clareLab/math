module

public import B0151.Reduction.PresentationCode

@[expose] public section

namespace B0151

open B0040 Encodable

abbrev PrefVarRaw := (ℕ × ℕ) × List (ℕ × Bool)

abbrev ChainRaw := (ℕ × Bool) × ℕ × ℕ

abbrev CInstRaw := (Bool × List (ℕ × Bool)) × ℕ

abbrev InstRaw := CInstRaw ⊕ Bool

def gvPref (a : PrefVarRaw) : ℕ := Nat.pair 0 (encode a)

def gvLc (a b : PrefVarRaw) : ℕ := Nat.pair 1 (encode (a, b))

def gvChain (s : Bool) (c : ChainRaw) : ℕ := Nat.pair 2 (encode (s, c))

def gvFx (c : CInstRaw) (i : ℕ) : ℕ := Nat.pair 3 (encode (c, i))

def gvLr (c c' : ChainRaw) : ℕ := Nat.pair 4 (encode (c, c'))

def gvEndv (i : ℕ) : ℕ := Nat.pair 5 i

def gvEndpt (β : Bool) : ℕ := Nat.pair 6 (encode β)

def gvCopy (ι : InstRaw) (v : ℕ) : ℕ := Nat.pair 7 (encode (ι, v))

noncomputable def cubeIdx (p : ℕ) (v : CubeVar p) : ℕ := Fintype.equivFin (CubeVar p) v

noncomputable def cubeRowIdx (p : ℕ) (t : CubeRow p) : ℕ := Fintype.equivFin (CubeRow p) t

theorem cubeIdx_injective (p : ℕ) : Function.Injective (cubeIdx p) :=
  fun _ _ h => (Fintype.equivFin (CubeVar p)).injective (Fin.ext h)

theorem cubeRowIdx_injective (p : ℕ) : Function.Injective (cubeRowIdx p) :=
  fun _ _ h => (Fintype.equivFin (CubeRow p)).injective (Fin.ext h)

section Codes

variable (p : ℕ) {P : FinPres} {W : Word P.n}

noncomputable def gvarCode : GVar p P W → ℕ
  | .pref x => gvPref (pvRaw x)
  | .lc xx => gvLc (pvRaw xx.1.1) (pvRaw xx.1.2)
  | .chain σ c => gvChain (sideRaw σ) (ciRaw c)
  | .fx ι i => gvFx (cinstRaw ι) i
  | .lr c c' => gvLr (ciRaw c) (ciRaw c')
  | .endv i => gvEndv i
  | .endpt β => gvEndpt β
  | .copy ι v => gvCopy (instRaw ι) (cubeIdx p v)

theorem sideRaw_injective : Function.Injective sideRaw := by
  rintro (_ | _) (_ | _) h <;> first | rfl | exact absurd h (by decide)

theorem gvarCode_injective : Function.Injective (gvarCode p (P := P) (W := W)) := by
  intro a b h
  rcases a with x | ⟨⟨x, y⟩, hxy⟩ | ⟨σ, c⟩ | ⟨ι, i⟩ | ⟨c, d⟩ | i | β | ⟨ι, v⟩ <;>
  rcases b with x' | ⟨⟨x', y'⟩, hxy'⟩ | ⟨σ', c'⟩ | ⟨ι', i'⟩ | ⟨c', d'⟩ | i' | β' | ⟨ι', v'⟩ <;>
  simp only [gvarCode, gvPref, gvLc, gvChain, gvFx, gvLr, gvEndv, gvEndpt, gvCopy,
    Nat.pair_eq_pair, encode_inj, Prod.mk.injEq, Nat.reduceEqDiff,
    true_and, false_and, reduceCtorEq] at h <;>
  first
    | rw [pvRaw_injective h]
    | rw [Fin.ext h]
    | rw [h]
    | (obtain ⟨h1, h2⟩ := h
       first
        | (have e1 := pvRaw_injective h1
           have e2 := pvRaw_injective h2
           subst e1 e2
           rfl)
        | rw [sideRaw_injective h1, ciRaw_injective h2]
        | rw [cinstRaw_injective h1, Fin.ext h2]
        | rw [ciRaw_injective h1, ciRaw_injective h2]
        | rw [instRaw_injective h1, cubeIdx_injective p h2])

noncomputable def growCode : GRow p P W → ℕ
  | .lc xx => Nat.pair 0 (encode (pvRaw xx.1.1, pvRaw xx.1.2))
  | .rel r => Nat.pair 1 (encode (listOfWord P.n r.1.1))
  | .fx ι i => Nat.pair 2 (encode (cinstRaw ι, i.val))
  | .lr c c' => Nat.pair 3 (encode (ciRaw c, ciRaw c'))
  | .cube ι t => Nat.pair 4 (encode (instRaw ι, cubeRowIdx p t))
  | .link ι => Nat.pair 5 (encode (instRaw ι))
  | .final => Nat.pair 6 0

theorem growCode_injective : Function.Injective (growCode p (P := P) (W := W)) := by
  intro a b h
  rcases a with ⟨⟨x, y⟩, hxy⟩ | r | ⟨ι, i⟩ | ⟨c, d⟩ | ⟨ι, t⟩ | ι | _ <;>
  rcases b with ⟨⟨x', y'⟩, hxy'⟩ | r' | ⟨ι', i'⟩ | ⟨c', d'⟩ | ⟨ι', t'⟩ | ι' | _ <;>
  simp only [growCode, Nat.pair_eq_pair, encode_inj, Prod.mk.injEq, Nat.reduceEqDiff,
    true_and, false_and, reduceCtorEq] at h <;>
  first
    | rfl
    | rw [instRaw_injective h]
    | rw [Subtype.ext (Subtype.ext (listOfWord_injective _ h))]
    | (obtain ⟨h1, h2⟩ := h
       first
        | (have e1 := pvRaw_injective h1
           have e2 := pvRaw_injective h2
           subst e1 e2
           rfl)
        | rw [cinstRaw_injective h1, Fin.ext h2]
        | rw [ciRaw_injective h1, ciRaw_injective h2]
        | rw [instRaw_injective h1, cubeRowIdx_injective p h2])

end Codes

section Rows

variable (p : ℕ)

def lettersRaw (wc : List (ℕ × Bool)) (ι : InstRaw) (t : ℕ) : ℕ :=
  match ι with
  | .inl c =>
      if c.1.1 then (if t = 0 then gvPref (incomingRaw c)
        else gvChain true (letterOfRaw c, c.2, t - 1))
      else (if t < p - 1 then gvChain false (letterOfRaw c, c.2, t)
        else gvPref (incomingRaw c))
  | .inr β => if t = 1 then gvPref ((0, 0), if β then wc else [])
      else gvEndv (if t = 0 then 0 else t - 1)

def thetaRaw (wc : List (ℕ × Bool)) (ι : InstRaw) (s : Option ℕ) (v : ℕ) : ℕ :=
  s.elim (gvCopy ι v) (lettersRaw p wc ι)

def specialPos : CubeVar p → Option ℕ
  | .arr e => if e.1.1 = o p e.1.1.card ∧ e.1.2 = o p e.1.2.card then some e.1.1.card else none
  | _ => none

def sgnRaw (c : CInstRaw) : ℕ :=
  if (c.1.1 = false ∧ (c.2 = 0 ∨ c.2 = 3)) ∨ (c.1.1 = true ∧ (c.2 = 1 ∨ c.2 = 2)) then
    (1 : ZMod p).val else (-1 : ZMod p).val

noncomputable def linkRaw (ι : InstRaw) : List (ℕ × ℕ) :=
  match ι with
  | .inl c => [(gvCopy ι (cubeIdx p .z), (1 : ZMod p).val), (gvPref (fixedRaw c), sgnRaw p c)]
  | .inr β => [(gvCopy ι (cubeIdx p .z), (1 : ZMod p).val), (gvEndpt β, (-1 : ZMod p).val)]

noncomputable def cubeTable : List (ℕ × List (Option ℕ × ℕ × ℕ)) :=
  (Finset.univ : Finset (CubeRow p)).toList.map fun t =>
    (cubeRowIdx p t, t.row.map fun x => (specialPos p x.1, cubeIdx p x.1, x.2.val))

variable {P : FinPres} {W : Word P.n}

theorem lettersRaw_instRaw (ι : Inst P W) (t : Fin p) :
    lettersRaw p (listOfWord P.n W) (instRaw ι) t.val = gvarCode p (ι.letters p t) := by
  rcases ι with ι | β
  · have e1 := letterOfRaw_cinstRaw ι
    have e2 := incomingRaw_cinstRaw ι
    have e3 := cinstRaw_side ι
    have e4 := cinstRaw_idx ι
    simp only [lettersRaw, instRaw, Inst.letters, CInst.letters]
    rcases hs : ι.side
    · rw [hs] at e3
      simp only [e3, sideRaw, Bool.false_eq_true, ↓reduceIte]
      split_ifs <;> simp [gvarCode, ciRaw, e1, e2, e4, sideRaw]
    · rw [hs] at e3
      simp only [e3, sideRaw, ↓reduceIte]
      split_ifs <;> simp [gvarCode, ciRaw, e1, e2, e4, sideRaw]
  · cases β
    all_goals
      simp only [lettersRaw, instRaw, Inst.letters]
      split_ifs <;>
        first
          | contradiction
          | simp [gvarCode, pvRaw, FinPres.endPref, FinPres.nilPref, listOfWord]

theorem thetaRaw_instRaw (ι : Inst P W) (v : CubeVar p) :
    thetaRaw p (listOfWord P.n W) (instRaw ι) (specialPos p v) (cubeIdx p v) =
      gvarCode p (ι.θ p v) := by
  rcases v with e | e | t | t | t | ⟨f, i, k⟩ | ⟨f, i⟩ | f | _
  · simp only [specialPos, Inst.θ]
    split_ifs
    · exact lettersRaw_instRaw p ι ⟨_, _⟩
    · rfl
  all_goals rfl

theorem sgnRaw_cinstRaw (ι : CInst P W) : sgnRaw p (cinstRaw ι) = ((-ι.sgn : ℤ) : ZMod p).val := by
  have e3 := cinstRaw_side ι
  have e4 := cinstRaw_idx ι
  simp only [sgnRaw, e3, e4, CInst.sgn, CInst.sign]
  rcases (show ι.idx.val = 0 ∨ ι.idx.val = 1 ∨ ι.idx.val = 2 ∨ ι.idx.val = 3 by omega)
    with h | h | h | h <;> rcases hs : ι.side <;> simp [h, sideRaw]

noncomputable def rowData (r : GRow p P W) : ℕ × List (ℕ × ℕ) × ℕ :=
  (growCode p r, r.row.map fun y => (gvarCode p y.1, y.2.val), r.rhs.val)

theorem rowData_lc (xx : PrefVarPair P W) : rowData p (.lc xx) =
    (Nat.pair 0 (encode (pvRaw xx.1.1, pvRaw xx.1.2)), [(gvPref (pvRaw xx.1.1), (1 : ZMod p).val),
      (gvPref (pvRaw xx.1.2), (1 : ZMod p).val),
      (gvLc (pvRaw xx.1.1) (pvRaw xx.1.2), (-1 : ZMod p).val)], (0 : ZMod p).val) := rfl

theorem rowData_rel (r : P.RelIdx W) : rowData p (.rel r) =
    (Nat.pair 1 (encode (listOfWord P.n r.1.1)), [(gvPref ((0, 0), listOfWord P.n r.1.1),
      (1 : ZMod p).val), (gvPref ((0, 0), []), (-1 : ZMod p).val)], (0 : ZMod p).val) := rfl

theorem rowData_fx (ι : CInst P W) (i : Fin (p - 1)) : rowData p (.fx ι i) =
    (Nat.pair 2 (encode (cinstRaw ι, i.val)),
      [(gvChain (cinstRaw ι).1.1 (letterOfRaw (cinstRaw ι), (cinstRaw ι).2, i.val),
        (1 : ZMod p).val), (gvPref (fixedRaw (cinstRaw ι)), (1 : ZMod p).val),
        (gvFx (cinstRaw ι) i.val, (-1 : ZMod p).val)], (0 : ZMod p).val) := by
  rw [cinstRaw_side, letterOfRaw_cinstRaw, cinstRaw_idx, fixedRaw_cinstRaw]
  rfl

theorem rowData_lr (c c' : ChainIdx P p) : rowData p (.lr c c' : GRow p P W) =
    (Nat.pair 3 (encode (ciRaw c, ciRaw c')), [(gvChain false (ciRaw c), (1 : ZMod p).val),
      (gvChain true (ciRaw c'), (1 : ZMod p).val), (gvLr (ciRaw c) (ciRaw c'),
        (-1 : ZMod p).val)], (0 : ZMod p).val) := rfl

theorem rowData_cube (ι : Inst P W) (t : CubeRow p) {wc : List (ℕ × Bool)}
    (hwc : wc = listOfWord P.n W) : rowData p (.cube ι t) =
    (Nat.pair 4 (encode (instRaw ι, cubeRowIdx p t)),
      (t.row.map fun x => (specialPos p x.1, cubeIdx p x.1, x.2.val)).map fun e =>
        (thetaRaw p wc (instRaw ι) e.1 e.2.1, e.2.2), (0 : ZMod p).val) := by
  subst hwc
  simp only [rowData, growCode, GRow.row, GRow.rhs, List.map_map, Function.comp_def,
    thetaRaw_instRaw]

theorem rowData_link (ι : Inst P W) : rowData p (.link ι) =
    (Nat.pair 5 (encode (instRaw ι)), linkRaw p (instRaw ι), (0 : ZMod p).val) := by
  rcases ι with ι | β
  · simp only [rowData, growCode, GRow.row, GRow.rhs, linkRaw, instRaw, List.map_cons,
      List.map_nil, gvarCode, sgnRaw_cinstRaw, fixedRaw_cinstRaw]
  · rfl

theorem rowData_final : rowData p (.final : GRow p P W) =
    (Nat.pair 6 0, [(gvEndpt true, (1 : ZMod p).val), (gvEndpt false, (-1 : ZMod p).val)],
      (1 : ZMod p).val) := rfl

end Rows

section Lists

variable (p : ℕ)

noncomputable def primeRows (x : PresInput) : List (ℕ × List (ℕ × ℕ) × ℕ) :=
  (pvPairList (prefixList x.1.1 x.1.2 x.2)).map (fun ab => (Nat.pair 0 (encode ab),
    [(gvPref ab.1, (1 : ZMod p).val), (gvPref ab.2, (1 : ZMod p).val),
      (gvLc ab.1 ab.2, (-1 : ZMod p).val)], (0 : ZMod p).val)) ++
  ((relWordsList x.1.1 x.1.2).filter fun y => decide (y ≠ [])).map (fun y =>
    (Nat.pair 1 (encode y), [(gvPref ((0, 0), y), (1 : ZMod p).val),
      (gvPref ((0, 0), []), (-1 : ZMod p).val)], (0 : ZMod p).val)) ++
  (cinstList x.1.1 x.1.2 x.2).flatMap (fun c => (List.range (p - 1)).map fun i =>
    (Nat.pair 2 (encode (c, i)), [(gvChain c.1.1 (letterOfRaw c, c.2, i), (1 : ZMod p).val),
      (gvPref (fixedRaw c), (1 : ZMod p).val), (gvFx c i, (-1 : ZMod p).val)],
      (0 : ZMod p).val)) ++
  (ciList x.1.1 p).flatMap (fun c => (ciList x.1.1 p).map fun c' =>
    (Nat.pair 3 (encode (c, c')), [(gvChain false c, (1 : ZMod p).val),
      (gvChain true c', (1 : ZMod p).val), (gvLr c c', (-1 : ZMod p).val)],
      (0 : ZMod p).val)) ++
  (instList x.1.1 x.1.2 x.2).flatMap (fun ι => (cubeTable p).map fun t =>
    (Nat.pair 4 (encode (ι, t.1)), t.2.map (fun e =>
      (thetaRaw p (cleanList x.1.1 x.2) ι e.1 e.2.1, e.2.2)), (0 : ZMod p).val)) ++
  (instList x.1.1 x.1.2 x.2).map (fun ι => (Nat.pair 5 (encode ι), linkRaw p ι,
    (0 : ZMod p).val)) ++
  [(Nat.pair 6 0, [(gvEndpt true, (1 : ZMod p).val), (gvEndpt false, (-1 : ZMod p).val)],
    (1 : ZMod p).val)]

def cubeIdxList : List ℕ := List.range (Fintype.card (CubeVar p))

theorem mem_cubeIdxList {k : ℕ} : k ∈ cubeIdxList p ↔ ∃ v, cubeIdx p v = k := by
  rw [cubeIdxList, List.mem_range]
  constructor
  · intro hk
    exact ⟨(Fintype.equivFin (CubeVar p)).symm ⟨k, hk⟩, by simp [cubeIdx]⟩
  · rintro ⟨v, rfl⟩
    exact (Fintype.equivFin (CubeVar p) v).2

def primeVars (x : PresInput) : List ℕ :=
  (pvList (prefixList x.1.1 x.1.2 x.2)).map gvPref ++
  (pvPairList (prefixList x.1.1 x.1.2 x.2)).map (fun ab => gvLc ab.1 ab.2) ++
  ((ciList x.1.1 p).map (gvChain false) ++ (ciList x.1.1 p).map (gvChain true)) ++
  (cinstList x.1.1 x.1.2 x.2).flatMap (fun c => (List.range (p - 1)).map (gvFx c)) ++
  (ciList x.1.1 p).flatMap (fun c => (ciList x.1.1 p).map (gvLr c)) ++
  (List.range p).map gvEndv ++ [gvEndpt true, gvEndpt false] ++
  (instList x.1.1 x.1.2 x.2).flatMap (fun ι => (cubeIdxList p).map (gvCopy ι))

variable {n : ℕ} {rels : List (List (ℕ × Bool))} {w : List (ℕ × Bool)}

theorem mem_primeVars {z : ℕ} : z ∈ primeVars p ((n, rels), w) ↔
    ∃ v : GVar p (presentationOfLists n rels) (wordOfList n w), gvarCode p v = z := by
  simp only [primeVars, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range,
    List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro (((((((⟨a, ha, rfl⟩ | ⟨ab, hab, rfl⟩) | (⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩)) |
      ⟨c, hc, i, hi, rfl⟩) | ⟨c, hc, c', hc', rfl⟩) | ⟨i, hi, rfl⟩) | (rfl | rfl)) |
      ⟨ι, hι, k, hk, rfl⟩)
    · obtain ⟨x, rfl⟩ := mem_pvList.mp ha
      exact ⟨.pref x, rfl⟩
    · obtain ⟨xx, rfl⟩ := mem_pvPairList.mp hab
      exact ⟨.lc xx, rfl⟩
    · obtain ⟨c, rfl⟩ := (mem_ciList (rels := rels)).mp hc
      exact ⟨.chain .L c, rfl⟩
    · obtain ⟨c, rfl⟩ := (mem_ciList (rels := rels)).mp hc
      exact ⟨.chain .R c, rfl⟩
    · obtain ⟨ι, rfl⟩ := mem_cinstList.mp hc
      exact ⟨.fx ι ⟨i, hi⟩, rfl⟩
    · obtain ⟨c, rfl⟩ := (mem_ciList (rels := rels)).mp hc
      obtain ⟨c', rfl⟩ := (mem_ciList (rels := rels)).mp hc'
      exact ⟨.lr c c', rfl⟩
    · exact ⟨.endv ⟨i, hi⟩, rfl⟩
    · exact ⟨.endpt true, rfl⟩
    · exact ⟨.endpt false, rfl⟩
    · obtain ⟨ι, rfl⟩ := mem_instList.mp hι
      obtain ⟨v, rfl⟩ := (mem_cubeIdxList p).mp hk
      exact ⟨.copy ι v, rfl⟩
  · rintro ⟨v, rfl⟩
    rcases v with x | xx | ⟨σ, c⟩ | ⟨ι, i⟩ | ⟨c, c'⟩ | i | β | ⟨ι, v⟩
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
        ⟨_, mem_pvList.mpr ⟨x, rfl⟩, rfl⟩))))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
        ⟨_, mem_pvPairList.mpr ⟨xx, rfl⟩, rfl⟩))))))
    · rcases σ
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl
          ⟨_, (mem_ciList (rels := rels)).mpr ⟨c, rfl⟩, rfl⟩))))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inr
          ⟨_, (mem_ciList (rels := rels)).mpr ⟨c, rfl⟩, rfl⟩))))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
        ⟨_, mem_cinstList.mpr ⟨ι, rfl⟩, i, i.2, rfl⟩))))
    · exact Or.inl (Or.inl (Or.inl (Or.inr
        ⟨_, mem_ciList.mpr ⟨c, rfl⟩, _, mem_ciList.mpr ⟨c', rfl⟩, rfl⟩)))
    · exact Or.inl (Or.inl (Or.inr ⟨i, i.2, rfl⟩))
    · cases β
      · exact Or.inl (Or.inr (Or.inr rfl))
      · exact Or.inl (Or.inr (Or.inl rfl))
    · exact Or.inr ⟨_, mem_instList.mpr ⟨ι, rfl⟩, _, (mem_cubeIdxList p).mpr ⟨v, rfl⟩, rfl⟩

theorem mem_cubeTable {z : ℕ × List (Option ℕ × ℕ × ℕ)} : z ∈ cubeTable p ↔
    ∃ t : CubeRow p, (cubeRowIdx p t, t.row.map fun x => (specialPos p x.1, cubeIdx p x.1,
      x.2.val)) = z := by
  simp [cubeTable]

theorem mem_primeRows {z : ℕ × List (ℕ × ℕ) × ℕ} : z ∈ primeRows p ((n, rels), w) ↔
    ∃ r : GRow p (presentationOfLists n rels) (wordOfList n w), rowData p r = z := by
  have hwc : cleanList n w = listOfWord (presentationOfLists n rels).n (wordOfList n w) :=
    (listOfWord_wordOfList n w).symm
  simp only [primeRows, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range,
    List.mem_filter, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ((((((⟨ab, hab, rfl⟩ | ⟨y, ⟨hy, hne⟩, rfl⟩) | ⟨c, hc, i, hi, rfl⟩) |
      ⟨c, hc, c', hc', rfl⟩) | ⟨ι, hι, t, ht, rfl⟩) | ⟨ι, hι, rfl⟩) | rfl)
    · obtain ⟨xx, rfl⟩ := mem_pvPairList.mp hab
      exact ⟨.lc xx, rowData_lc p xx⟩
    · obtain ⟨u, hu, rfl⟩ := mem_relWordsList.mp hy
      have hu' : u ∈ (presentationOfLists n rels).prefixes (wordOfList n w) :=
        (presentationOfLists n rels).mem_prefixes.mpr
          ⟨u, List.mem_append_left _ hu, List.prefix_refl u⟩
      refine ⟨.rel ⟨⟨u, hu'⟩, hu, fun h => hne (List.map_eq_nil_iff.mpr h)⟩, rowData_rel p _⟩
    · obtain ⟨ι, rfl⟩ := mem_cinstList.mp hc
      exact ⟨.fx ι ⟨i, hi⟩, rowData_fx p ι ⟨i, hi⟩⟩
    · obtain ⟨c, rfl⟩ := (mem_ciList (rels := rels)).mp hc
      obtain ⟨c', rfl⟩ := (mem_ciList (rels := rels)).mp hc'
      exact ⟨.lr c c', rowData_lr p c c'⟩
    · obtain ⟨ι, rfl⟩ := mem_instList.mp hι
      obtain ⟨t, rfl⟩ := (mem_cubeTable p).mp ht
      exact ⟨.cube ι t, rowData_cube p ι t hwc⟩
    · obtain ⟨ι, rfl⟩ := mem_instList.mp hι
      exact ⟨.link ι, rowData_link p ι⟩
    · exact ⟨.final, rowData_final p⟩
  · rintro ⟨r, rfl⟩
    rcases r with xx | r | ⟨ι, i⟩ | ⟨c, c'⟩ | ⟨ι, t⟩ | ι | _
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
        ⟨_, mem_pvPairList.mpr ⟨xx, rfl⟩, (rowData_lc p xx).symm⟩)))))
    · refine Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
        ⟨_, ⟨mem_relWordsList.mpr ⟨r.1.1, r.2.1, rfl⟩, fun h => r.2.2 ?_⟩,
          (rowData_rel p r).symm⟩)))))
      exact List.map_eq_nil_iff.mp h
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
        ⟨_, mem_cinstList.mpr ⟨ι, rfl⟩, i, i.2, (rowData_fx p ι i).symm⟩))))
    · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨_, (mem_ciList (rels := rels)).mpr ⟨c, rfl⟩, _,
        (mem_ciList (rels := rels)).mpr ⟨c', rfl⟩, (rowData_lr p c c').symm⟩)))
    · refine Or.inl (Or.inl (Or.inr ⟨_, mem_instList.mpr ⟨ι, rfl⟩, _,
        (mem_cubeTable p).mpr ⟨t, rfl⟩, (rowData_cube p ι t hwc).symm⟩))
    · exact Or.inl (Or.inr ⟨_, mem_instList.mpr ⟨ι, rfl⟩, (rowData_link p ι).symm⟩)
    · exact Or.inr (rowData_final p (P := presentationOfLists n rels)
        (W := wordOfList n w)).symm

end Lists

section Primrec

variable {α : Type*} [Primcodable α]

theorem primrec_gvPref : Primrec gvPref := primrec_pair (Primrec.const 0) Primrec.encode

theorem primrec_gvLc : Primrec₂ gvLc :=
  primrec_pair (Primrec.const 1) (Primrec.encode.comp (Primrec.pair Primrec.fst Primrec.snd))

theorem primrec_gvChain : Primrec₂ gvChain :=
  primrec_pair (Primrec.const 2) (Primrec.encode.comp (Primrec.pair Primrec.fst Primrec.snd))

theorem primrec_gvFx : Primrec₂ gvFx :=
  primrec_pair (Primrec.const 3) (Primrec.encode.comp (Primrec.pair Primrec.fst Primrec.snd))

theorem primrec_gvLr : Primrec₂ gvLr :=
  primrec_pair (Primrec.const 4) (Primrec.encode.comp (Primrec.pair Primrec.fst Primrec.snd))

theorem primrec_gvEndv : Primrec gvEndv := primrec_pair (Primrec.const 5) Primrec.id

theorem primrec_gvCopy : Primrec₂ gvCopy :=
  primrec_pair (Primrec.const 7) (Primrec.encode.comp (Primrec.pair Primrec.fst Primrec.snd))

variable (p : ℕ)

theorem primrec_lettersRaw :
    Primrec fun c : (List (ℕ × Bool) × InstRaw) × ℕ => lettersRaw p c.1.1 c.1.2 c.2 := by
  have ht : Primrec fun c : (List (ℕ × Bool) × InstRaw) × ℕ => c.2 := Primrec.snd
  have hg : Primrec₂ fun (c : (List (ℕ × Bool) × InstRaw) × ℕ) (d : CInstRaw) =>
      if d.1.1 then (if c.2 = 0 then gvPref (incomingRaw d)
        else gvChain true (letterOfRaw d, d.2, c.2 - 1))
      else (if c.2 < p - 1 then gvChain false (letterOfRaw d, d.2, c.2)
        else gvPref (incomingRaw d)) := by
    have hd : Primrec fun q : ((List (ℕ × Bool) × InstRaw) × ℕ) × CInstRaw => q.2 :=
      Primrec.snd
    have ht' := ht.comp (Primrec.fst (β := CInstRaw))
    have hin := primrec_gvPref.comp (primrec_incomingRaw.comp hd)
    have hl := primrec_letterOfRaw.comp hd
    exact Primrec.ite
      (Primrec.eq.comp (Primrec.fst.comp (Primrec.fst.comp hd)) (Primrec.const true))
      (Primrec.ite (Primrec.eq.comp ht' (Primrec.const 0)) hin
        (primrec_gvChain.comp (Primrec.const true) (Primrec.pair hl (Primrec.pair
          (Primrec.snd.comp hd) (Primrec.nat_sub.comp ht' (Primrec.const 1))))))
      (Primrec.ite (Primrec.nat_lt.comp ht' (Primrec.const (p - 1)))
        (primrec_gvChain.comp (Primrec.const false) (Primrec.pair hl (Primrec.pair
          (Primrec.snd.comp hd) ht'))) hin)
  have hh : Primrec₂ fun (c : (List (ℕ × Bool) × InstRaw) × ℕ) (β : Bool) =>
      if c.2 = 1 then gvPref ((0, 0), if β then c.1.1 else [])
      else gvEndv (if c.2 = 0 then 0 else c.2 - 1) := by
    have ht' := ht.comp (Primrec.fst (β := Bool))
    exact Primrec.ite (Primrec.eq.comp ht' (Primrec.const 1))
      (primrec_gvPref.comp (Primrec.pair (Primrec.const (0, 0)) (Primrec.ite
        (Primrec.eq.comp Primrec.snd (Primrec.const true))
        (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)) (Primrec.const []))))
      (primrec_gvEndv.comp (Primrec.ite (Primrec.eq.comp ht' (Primrec.const 0))
        (Primrec.const 0) (Primrec.nat_sub.comp ht' (Primrec.const 1))))
  refine (Primrec.sumCasesOn (Primrec.snd.comp Primrec.fst) hg hh).of_eq ?_
  rintro ⟨⟨wc, d | β⟩, t⟩ <;> rfl

theorem primrec_thetaRaw : Primrec fun c : (List (ℕ × Bool) × InstRaw) × Option ℕ × ℕ =>
    thetaRaw p c.1.1 c.1.2 c.2.1 c.2.2 := by
  refine (Primrec.option_casesOn (Primrec.fst.comp Primrec.snd)
    (primrec_gvCopy.comp (Primrec.snd.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))
    ((primrec_lettersRaw p).comp (Primrec.pair (Primrec.fst.comp Primrec.fst)
      Primrec.snd)).to₂).of_eq
    ?_
  rintro ⟨⟨wc, ι⟩, _ | s, v⟩ <;> rfl

theorem primrec_sgnRaw : Primrec (sgnRaw p) := by
  have hs : Primrec fun c : CInstRaw => c.1.1 := Primrec.fst.comp Primrec.fst
  have hk : Primrec fun c : CInstRaw => c.2 := Primrec.snd
  exact Primrec.ite (((Primrec.eq.comp hs (Primrec.const false)).and
    ((Primrec.eq.comp hk (Primrec.const 0)).or (Primrec.eq.comp hk (Primrec.const 3)))).or
    ((Primrec.eq.comp hs (Primrec.const true)).and
    ((Primrec.eq.comp hk (Primrec.const 1)).or (Primrec.eq.comp hk (Primrec.const 2)))))
    (Primrec.const _) (Primrec.const _)

theorem primrec_linkRaw : Primrec (linkRaw p) := by
  have hg : Primrec₂ fun (ι : InstRaw) (c : CInstRaw) =>
      [(gvCopy ι (cubeIdx p .z), (1 : ZMod p).val), (gvPref (fixedRaw c), sgnRaw p c)] :=
    primrec_list2 (Primrec.pair (primrec_gvCopy.comp Primrec.fst (Primrec.const _))
      (Primrec.const _)) (Primrec.pair (primrec_gvPref.comp (primrec_fixedRaw.comp Primrec.snd))
        ((primrec_sgnRaw p).comp Primrec.snd))
  have hh : Primrec₂ fun (ι : InstRaw) (β : Bool) =>
      [(gvCopy ι (cubeIdx p .z), (1 : ZMod p).val), (gvEndpt β, (-1 : ZMod p).val)] :=
    primrec_list2 (Primrec.pair (primrec_gvCopy.comp Primrec.fst (Primrec.const _))
      (Primrec.const _)) (Primrec.pair ((primrec_pair (Primrec.const 6) Primrec.encode).comp
        Primrec.snd) (Primrec.const _))
  refine (Primrec.sumCasesOn Primrec.id hg hh).of_eq ?_
  rintro (c | β) <;> rfl

theorem primrec_primeRows : Primrec (primeRows p) := by
  have hpre := primrec_prefixList
  have hn : Primrec fun x : PresInput => x.1.1 := Primrec.fst.comp Primrec.fst
  have h1 : Primrec fun x : PresInput => (pvPairList (prefixList x.1.1 x.1.2 x.2)).map
      (fun ab => (Nat.pair 0 (encode ab), [(gvPref ab.1, (1 : ZMod p).val),
        (gvPref ab.2, (1 : ZMod p).val), (gvLc ab.1 ab.2, (-1 : ZMod p).val)],
        (0 : ZMod p).val)) := by
    have hab : Primrec fun q : PresInput × (PrefVarRaw × PrefVarRaw) => q.2 := Primrec.snd
    exact Primrec.list_map (primrec_pvPairList.comp hpre) (Primrec.pair
      (primrec_pair (Primrec.const 0) (Primrec.encode.comp hab)) (Primrec.pair (primrec_list3
        (Primrec.pair (primrec_gvPref.comp (Primrec.fst.comp hab)) (Primrec.const _))
        (Primrec.pair (primrec_gvPref.comp (Primrec.snd.comp hab)) (Primrec.const _))
        (Primrec.pair (primrec_gvLc.comp (Primrec.fst.comp hab) (Primrec.snd.comp hab))
          (Primrec.const _))) (Primrec.const _)))
  have h2 : Primrec fun x : PresInput => ((relWordsList x.1.1 x.1.2).filter
      fun y => decide (y ≠ [])).map (fun y => (Nat.pair 1 (encode y),
        [(gvPref ((0, 0), y), (1 : ZMod p).val), (gvPref ((0, 0), []), (-1 : ZMod p).val)],
        (0 : ZMod p).val)) := by
    have hy : Primrec fun q : PresInput × List (ℕ × Bool) => q.2 := Primrec.snd
    exact Primrec.list_map (primrec_listFilter (p := fun _ y => y ≠ [])
      (primrec_relWordsList.comp hn (Primrec.snd.comp Primrec.fst))
      (Primrec.eq.comp Primrec.snd (Primrec.const [])).not) (Primrec.pair
        (primrec_pair (Primrec.const 1) (Primrec.encode.comp hy)) (Primrec.pair (primrec_list2
          (Primrec.pair (primrec_gvPref.comp (Primrec.pair (Primrec.const (0, 0)) hy))
            (Primrec.const _)) (Primrec.const _)) (Primrec.const _)))
  have h3 : Primrec fun x : PresInput => (cinstList x.1.1 x.1.2 x.2).flatMap (fun c =>
      (List.range (p - 1)).map fun i => (Nat.pair 2 (encode (c, i)),
        [(gvChain c.1.1 (letterOfRaw c, c.2, i), (1 : ZMod p).val),
          (gvPref (fixedRaw c), (1 : ZMod p).val), (gvFx c i, (-1 : ZMod p).val)],
        (0 : ZMod p).val)) := by
    have hc : Primrec fun q : (PresInput × CInstRaw) × ℕ => q.1.2 :=
      Primrec.snd.comp Primrec.fst
    have hi : Primrec fun q : (PresInput × CInstRaw) × ℕ => q.2 := Primrec.snd
    exact Primrec.list_flatMap primrec_cinstList (Primrec.list_map
      (Primrec.const (List.range (p - 1))) (Primrec.pair
        (primrec_pair (Primrec.const 2) (Primrec.encode.comp (Primrec.pair hc hi)))
        (Primrec.pair (primrec_list3 (Primrec.pair (primrec_gvChain.comp
          (Primrec.fst.comp (Primrec.fst.comp hc)) (Primrec.pair (primrec_letterOfRaw.comp hc)
            (Primrec.pair (Primrec.snd.comp hc) hi))) (Primrec.const _))
          (Primrec.pair (primrec_gvPref.comp (primrec_fixedRaw.comp hc)) (Primrec.const _))
          (Primrec.pair (primrec_gvFx.comp hc hi) (Primrec.const _))) (Primrec.const _))))
  have h4 : Primrec fun x : PresInput => (ciList x.1.1 p).flatMap (fun c =>
      (ciList x.1.1 p).map fun c' => (Nat.pair 3 (encode (c, c')),
        [(gvChain false c, (1 : ZMod p).val), (gvChain true c', (1 : ZMod p).val),
          (gvLr c c', (-1 : ZMod p).val)], (0 : ZMod p).val)) := by
    have hc : Primrec fun q : (PresInput × ChainRaw) × ChainRaw => q.1.2 :=
      Primrec.snd.comp Primrec.fst
    have hc' : Primrec fun q : (PresInput × ChainRaw) × ChainRaw => q.2 := Primrec.snd
    exact Primrec.list_flatMap ((primrec_ciList p).comp hn) (Primrec.list_map
      ((primrec_ciList p).comp (hn.comp Primrec.fst)) (Primrec.pair
        (primrec_pair (Primrec.const 3) (Primrec.encode.comp (Primrec.pair hc hc')))
        (Primrec.pair (primrec_list3
          (Primrec.pair (primrec_gvChain.comp (Primrec.const false) hc) (Primrec.const _))
          (Primrec.pair (primrec_gvChain.comp (Primrec.const true) hc') (Primrec.const _))
          (Primrec.pair (primrec_gvLr.comp hc hc') (Primrec.const _))) (Primrec.const _))))
  have h5 : Primrec fun x : PresInput => (instList x.1.1 x.1.2 x.2).flatMap (fun ι =>
      (cubeTable p).map fun t => (Nat.pair 4 (encode (ι, t.1)), t.2.map (fun e =>
        (thetaRaw p (cleanList x.1.1 x.2) ι e.1 e.2.1, e.2.2)), (0 : ZMod p).val)) := by
    have hx : Primrec fun q : (PresInput × InstRaw) × (ℕ × List (Option ℕ × ℕ × ℕ)) => q.1.1 :=
      Primrec.fst.comp Primrec.fst
    have hι : Primrec fun q : (PresInput × InstRaw) × (ℕ × List (Option ℕ × ℕ × ℕ)) => q.1.2 :=
      Primrec.snd.comp Primrec.fst
    have ht : Primrec fun q : (PresInput × InstRaw) × (ℕ × List (Option ℕ × ℕ × ℕ)) => q.2 :=
      Primrec.snd
    have hwc := primrec_cleanList.comp (Primrec.fst.comp (Primrec.fst.comp hx))
      (Primrec.snd.comp hx)
    have he : Primrec₂ fun (q : (PresInput × InstRaw) × (ℕ × List (Option ℕ × ℕ × ℕ)))
        (e : Option ℕ × ℕ × ℕ) =>
        (thetaRaw p (cleanList q.1.1.1.1 q.1.1.2) q.1.2 e.1 e.2.1, e.2.2) :=
      Primrec.pair ((primrec_thetaRaw p).comp (Primrec.pair (Primrec.pair
        (hwc.comp Primrec.fst) (hι.comp Primrec.fst)) (Primrec.pair
          (Primrec.fst.comp Primrec.snd) (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))))
        (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
    exact Primrec.list_flatMap primrec_instList (Primrec.list_map (Primrec.const (cubeTable p))
      (Primrec.pair (primrec_pair (Primrec.const 4) (Primrec.encode.comp (Primrec.pair hι
        (Primrec.fst.comp ht)))) (Primrec.pair (Primrec.list_map (Primrec.snd.comp ht) he)
          (Primrec.const _))))
  have h6 : Primrec fun x : PresInput => (instList x.1.1 x.1.2 x.2).map (fun ι =>
      (Nat.pair 5 (encode ι), linkRaw p ι, (0 : ZMod p).val)) :=
    Primrec.list_map primrec_instList (Primrec.pair (primrec_pair (Primrec.const 5)
      (Primrec.encode.comp Primrec.snd)) (Primrec.pair ((primrec_linkRaw p).comp Primrec.snd)
        (Primrec.const _)))
  exact Primrec.list_append.comp (Primrec.list_append.comp (Primrec.list_append.comp
    (Primrec.list_append.comp (Primrec.list_append.comp (Primrec.list_append.comp h1 h2) h3)
      h4) h5) h6) (Primrec.const _)

theorem primrec_primeVars : Primrec (primeVars p) := by
  have hpre := primrec_prefixList
  have hn : Primrec fun x : PresInput => x.1.1 := Primrec.fst.comp Primrec.fst
  have hci := (primrec_ciList p).comp hn
  have v1 : Primrec fun x : PresInput => (pvList (prefixList x.1.1 x.1.2 x.2)).map gvPref :=
    Primrec.list_map (primrec_pvList.comp hpre) (primrec_gvPref.comp Primrec.snd)
  have v2 : Primrec fun x : PresInput =>
      (pvPairList (prefixList x.1.1 x.1.2 x.2)).map (fun ab => gvLc ab.1 ab.2) :=
    Primrec.list_map (primrec_pvPairList.comp hpre)
      (primrec_gvLc.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))
  have v3 : Primrec fun x : PresInput =>
      (ciList x.1.1 p).map (gvChain false) ++ (ciList x.1.1 p).map (gvChain true) :=
    Primrec.list_append.comp
      (Primrec.list_map hci (primrec_gvChain.comp (Primrec.const false) Primrec.snd))
      (Primrec.list_map hci (primrec_gvChain.comp (Primrec.const true) Primrec.snd))
  have v4 : Primrec fun x : PresInput =>
      (cinstList x.1.1 x.1.2 x.2).flatMap (fun c => (List.range (p - 1)).map (gvFx c)) :=
    Primrec.list_flatMap primrec_cinstList (Primrec.list_map
      (Primrec.const (List.range (p - 1))) (primrec_gvFx.comp (Primrec.snd.comp Primrec.fst)
        Primrec.snd))
  have v5 : Primrec fun x : PresInput =>
      (ciList x.1.1 p).flatMap (fun c => (ciList x.1.1 p).map (gvLr c)) :=
    Primrec.list_flatMap hci (Primrec.list_map (hci.comp Primrec.fst)
      (primrec_gvLr.comp (Primrec.snd.comp Primrec.fst) Primrec.snd))
  have v6 : Primrec fun _ : PresInput => (List.range p).map gvEndv :=
    Primrec.list_map (Primrec.const (List.range p)) (primrec_gvEndv.comp Primrec.snd)
  have v8 : Primrec fun x : PresInput =>
      (instList x.1.1 x.1.2 x.2).flatMap (fun ι => (cubeIdxList p).map (gvCopy ι)) :=
    Primrec.list_flatMap primrec_instList (Primrec.list_map
    (Primrec.const (cubeIdxList p)) (primrec_gvCopy.comp (Primrec.snd.comp Primrec.fst)
      Primrec.snd))
  exact Primrec.list_append.comp (Primrec.list_append.comp (Primrec.list_append.comp
    (Primrec.list_append.comp (Primrec.list_append.comp (Primrec.list_append.comp
      (Primrec.list_append.comp v1 v2) v3) v4) v5) v6) (Primrec.const _)) v8

end Primrec

section System

variable (p : ℕ)

noncomputable def primeCode (x : PresInput) : SystemCode :=
  (primeVars p x, normRowsCode p (primeRows p x))

theorem primrec_primeCode : Primrec (primeCode p) :=
  Primrec.pair (primrec_primeVars p) ((primrec_normRowsCode p).comp (primrec_primeRows p))

noncomputable def representsPrimeOf [NeZero p] (P : FinPres) (W : Word P.n) (x : PresInput)
    (hV : ∀ z, z ∈ primeVars p x ↔ ∃ v : GVar p P W, gvarCode p v = z)
    (hR : ∀ z, z ∈ primeRows p x ↔ ∃ r : GRow p P W, rowData p r = z) :
    (primeCode p x).Represents (reduce p P W) :=
  representsOfRaw (GVar p P W) (GRow p P W) GRow.row GRow.rhs (gvarCode p)
    (gvarCode_injective p) (growCode p) (growCode_injective p) _ hV _ hR

noncomputable def representsPrime [NeZero p] (n : ℕ) (rels : List (List (ℕ × Bool)))
    (w : List (ℕ × Bool)) :
    (primeCode p ((n, rels), w)).Represents
      (reduce p (presentationOfLists n rels) (wordOfList n w)) :=
  representsPrimeOf p (presentationOfLists n rels) (wordOfList n w) _
    (fun _ => mem_primeVars p) (fun _ => mem_primeRows p)

end System

end B0151
