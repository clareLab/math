module

public import B0151.Reduction.PrimeCode
public import B0064.Statements.Main

@[expose] public section

namespace B0151

open B0040 Encodable B0064

abbrev GadgetRaw := CInstRaw ⊕ (Bool × ℕ)

def bvPref (a : PrefVarRaw) : ℕ := Nat.pair 0 (encode a)

def bvLc (a b : PrefVarRaw) : ℕ := Nat.pair 1 (encode (a, b))

def bvChain (s : Bool) (c : ChainRaw) : ℕ := Nat.pair 2 (encode (s, c))

def bvFx (c : CInstRaw) : ℕ := Nat.pair 3 (encode c)

def bvLr (c c' : ChainRaw) : ℕ := Nat.pair 4 (encode (c, c'))

def bvEndv (i : ℕ) : ℕ := Nat.pair 5 i

def bvMid (β : Bool) : ℕ := Nat.pair 6 (encode β)

def bvEndpt (β : Bool) : ℕ := Nat.pair 7 (encode β)

def bvGadget (g : GadgetRaw) (i : ℕ) : ℕ := Nat.pair 8 (encode (g, i))

section Codes

variable {P : FinPres} {W : Word P.n}

def chainPairRaw (c : P.Letter × Fin 4) : ChainRaw := (letterRaw c.1, c.2.val, 0)

theorem chainPairRaw_injective : Function.Injective (chainPairRaw (P := P)) := by
  rintro ⟨l, k⟩ ⟨l', k'⟩ h
  simp only [chainPairRaw, Prod.mk.injEq] at h
  rw [letterRaw_injective _ h.1, Fin.ext h.2.1]

def gadgetRaw : BinaryGadget P W → GadgetRaw
  | .chain ι => .inl (cinstRaw ι)
  | .endpt β k => .inr (β, k.val)

theorem gadgetRaw_injective : Function.Injective (gadgetRaw (P := P) (W := W)) := by
  rintro (ι | ⟨β, k⟩) (ι' | ⟨β', k'⟩) h <;>
    simp only [gadgetRaw, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, reduceCtorEq] at h
  · rw [cinstRaw_injective h]
  · rw [h.1, Fin.ext h.2]

def bvarCode : BinaryVar P W → ℕ
  | .pref x => bvPref (pvRaw x)
  | .lc xx => bvLc (pvRaw xx.1.1) (pvRaw xx.1.2)
  | .chain σ c => bvChain (sideRaw σ) (chainPairRaw c)
  | .fx ι => bvFx (cinstRaw ι)
  | .lr c c' => bvLr (chainPairRaw c) (chainPairRaw c')
  | .endv i => bvEndv i
  | .mid β => bvMid β
  | .endpt β => bvEndpt β
  | .gadget g i => bvGadget (gadgetRaw g) i

theorem bvarCode_injective : Function.Injective (bvarCode (P := P) (W := W)) := by
  intro a b h
  rcases a with x | ⟨⟨x, y⟩, hxy⟩ | ⟨σ, c⟩ | ι | ⟨c, d⟩ | i | β | β | ⟨g, i⟩ <;>
  rcases b with x' | ⟨⟨x', y'⟩, hxy'⟩ | ⟨σ', c'⟩ | ι' | ⟨c', d'⟩ | i' | β' | β' | ⟨g', i'⟩ <;>
  simp only [bvarCode, bvPref, bvLc, bvChain, bvFx, bvLr, bvEndv, bvMid, bvEndpt, bvGadget,
    Nat.pair_eq_pair, encode_inj, Prod.mk.injEq, Nat.reduceEqDiff,
    true_and, false_and, reduceCtorEq] at h <;>
  first
    | rw [pvRaw_injective h]
    | rw [cinstRaw_injective h]
    | rw [Fin.ext h]
    | rw [h]
    | (obtain ⟨h1, h2⟩ := h
       first
        | (have e1 := pvRaw_injective h1
           have e2 := pvRaw_injective h2
           subst e1 e2
           rfl)
        | rw [sideRaw_injective h1, chainPairRaw_injective h2]
        | rw [chainPairRaw_injective h1, chainPairRaw_injective h2]
        | rw [gadgetRaw_injective h1, Fin.ext h2])

def browCode : BinaryRow P W → ℕ
  | .lc xx => Nat.pair 0 (encode (pvRaw xx.1.1, pvRaw xx.1.2))
  | .rel r => Nat.pair 1 (encode (listOfWord P.n r.1.1))
  | .fx ι => Nat.pair 2 (encode (cinstRaw ι))
  | .lr c c' => Nat.pair 3 (encode (chainPairRaw c, chainPairRaw c'))
  | .gadget g t => Nat.pair 4 (encode (gadgetRaw g, t.val))
  | .final => Nat.pair 5 0

theorem browCode_injective : Function.Injective (browCode (P := P) (W := W)) := by
  intro a b h
  rcases a with ⟨⟨x, y⟩, hxy⟩ | r | ι | ⟨c, d⟩ | ⟨g, t⟩ | _ <;>
  rcases b with ⟨⟨x', y'⟩, hxy'⟩ | r' | ι' | ⟨c', d'⟩ | ⟨g', t'⟩ | _ <;>
  simp only [browCode, Nat.pair_eq_pair, encode_inj, Prod.mk.injEq, Nat.reduceEqDiff,
    true_and, false_and, reduceCtorEq] at h <;>
  first
    | rfl
    | rw [cinstRaw_injective h]
    | rw [Subtype.ext (Subtype.ext (listOfWord_injective _ h))]
    | (obtain ⟨h1, h2⟩ := h
       first
        | (have e1 := pvRaw_injective h1
           have e2 := pvRaw_injective h2
           subst e1 e2
           rfl)
        | rw [chainPairRaw_injective h1, chainPairRaw_injective h2]
        | rw [gadgetRaw_injective h1, Fin.ext h2])

end Codes

theorem mem_chainPairList {n : ℕ} {rels : List (List (ℕ × Bool))} {z : ChainRaw} :
    z ∈ ciList n 2 ↔ ∃ c : (presentationOfLists n rels).Letter × Fin 4, chainPairRaw c = z := by
  rw [mem_ciList (rels := rels)]
  constructor
  · rintro ⟨⟨l, k, i⟩, rfl⟩
    have hi : i = ⟨0, by decide⟩ := Fin.ext (by have := i.2; omega)
    subst hi
    exact ⟨(l, k), rfl⟩
  · rintro ⟨⟨l, k⟩, rfl⟩
    exact ⟨⟨l, k, ⟨0, by decide⟩⟩, rfl⟩

section Rows

def gadgetLettersRaw (wc : List (ℕ × Bool)) (g : GadgetRaw) (j : ℕ) : ℕ :=
  match g with
  | .inl c =>
      if c.1.1 then (if j = 0 then bvPref (incomingRaw c)
        else if j = 1 then bvChain true (letterOfRaw c, c.2, 0) else bvPref (fixedRaw c))
      else (if j = 0 then bvChain false (letterOfRaw c, c.2, 0)
        else if j = 1 then bvPref (incomingRaw c) else bvPref (fixedRaw c))
  | .inr b =>
      if b.2 = 0 then (if j = 0 then bvEndv 0
        else if j = 1 then bvPref ((0, 0), if b.1 then wc else []) else bvMid b.1)
      else (if j = 0 then bvMid b.1 else if j = 1 then bvEndv 1 else bvEndpt b.1)

def gadgetRowRaw (wc : List (ℕ × Bool)) (g : GadgetRaw) (t : ℕ) : List ℕ :=
  if t = 0 then [gadgetLettersRaw wc g 0, bvGadget g 0, bvGadget g 2]
  else if t = 1 then [gadgetLettersRaw wc g 1, bvGadget g 1, bvGadget g 3]
  else if t = 2 then [gadgetLettersRaw wc g 0, bvGadget g 1, bvGadget g 4]
  else if t = 3 then [bvGadget g 0, gadgetLettersRaw wc g 1, bvGadget g 5]
  else if t = 4 then [bvGadget g 2, bvGadget g 3, bvGadget g 6]
  else if t = 5 then [bvGadget g 4, bvGadget g 5, bvGadget g 7]
  else [bvGadget g 7, bvGadget g 6, gadgetLettersRaw wc g 2]

variable {P : FinPres} {W : Word P.n}

theorem gadgetLettersRaw_eq (g : BinaryGadget P W) (j : Fin 3) :
    gadgetLettersRaw (listOfWord P.n W) (gadgetRaw g) j.val = bvarCode (gadgetLetters g j) := by
  rcases g with ι | ⟨β, k⟩
  · have e1 := letterOfRaw_cinstRaw ι
    have e2 := incomingRaw_cinstRaw ι
    have e3 := cinstRaw_side ι
    have e4 := cinstRaw_idx ι
    have e5 := fixedRaw_cinstRaw ι
    simp only [gadgetLettersRaw, gadgetRaw, gadgetLetters]
    rcases hs : ι.side <;> rw [hs] at e3 <;>
      simp only [e3, sideRaw, Bool.false_eq_true, ↓reduceIte] <;>
      fin_cases j <;> simp [bvarCode, chainPairRaw, chainIndex, e1, e2, e4, e5, sideRaw]
  · simp only [gadgetLettersRaw, gadgetRaw, gadgetLetters]
    fin_cases k <;> cases β <;> fin_cases j <;>
      simp [bvarCode, pvRaw, FinPres.endPref, FinPres.nilPref, listOfWord]

theorem gadgetRowRaw_eq (g : BinaryGadget P W) (t : Fin 7) :
    gadgetRowRaw (listOfWord P.n W) (gadgetRaw g) t.val = (gadgetRow g t).map bvarCode := by
  have h0 := gadgetLettersRaw_eq g 0
  have h1 := gadgetLettersRaw_eq g 1
  have h2 := gadgetLettersRaw_eq g 2
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two] at h0 h1 h2
  fin_cases t <;> simp [gadgetRowRaw, gadgetRow, h0, h1, h2, bvarCode]

def browData (r : BinaryRow P W) : ℕ × List (ℕ × ℕ) × ℕ :=
  (browCode r, r.row.map fun y => (bvarCode y.1, y.2.val), r.rhs.val)

theorem browData_lc (xx : PrefVarPair P W) : browData (.lc xx) =
    (Nat.pair 0 (encode (pvRaw xx.1.1, pvRaw xx.1.2)), [(bvPref (pvRaw xx.1.1), 1),
      (bvPref (pvRaw xx.1.2), 1), (bvLc (pvRaw xx.1.1) (pvRaw xx.1.2), 1)], 0) := rfl

theorem browData_rel (r : P.RelIdx W) : browData (.rel r) =
    (Nat.pair 1 (encode (listOfWord P.n r.1.1)), [(bvPref ((0, 0), listOfWord P.n r.1.1), 1),
      (bvPref ((0, 0), []), 1)], 0) := rfl

theorem browData_fx (ι : CInst P W) : browData (.fx ι) =
    (Nat.pair 2 (encode (cinstRaw ι)),
      [(bvChain (cinstRaw ι).1.1 (letterOfRaw (cinstRaw ι), (cinstRaw ι).2, 0), 1),
        (bvPref (fixedRaw (cinstRaw ι)), 1), (bvFx (cinstRaw ι), 1)], 0) := by
  rw [cinstRaw_side, letterOfRaw_cinstRaw, cinstRaw_idx, fixedRaw_cinstRaw]
  rfl

theorem browData_lr (c c' : P.Letter × Fin 4) : browData (.lr c c' : BinaryRow P W) =
    (Nat.pair 3 (encode (chainPairRaw c, chainPairRaw c')), [(bvChain false (chainPairRaw c), 1),
      (bvChain true (chainPairRaw c'), 1), (bvLr (chainPairRaw c) (chainPairRaw c'), 1)], 0) := rfl

theorem browData_gadget (g : BinaryGadget P W) (t : Fin 7) {wc : List (ℕ × Bool)}
    (hwc : wc = listOfWord P.n W) : browData (.gadget g t) =
    (Nat.pair 4 (encode (gadgetRaw g, t.val)),
      (gadgetRowRaw wc (gadgetRaw g) t.val).map fun v => (v, 1), 0) := by
  subst hwc
  rw [gadgetRowRaw_eq]
  simp only [browData, browCode, BinaryRow.row, BinaryRow.rhs, List.map_map, Function.comp_def]
  rfl

theorem browData_final : browData (.final : BinaryRow P W) =
    (Nat.pair 5 0, [(bvEndpt true, 1), (bvEndpt false, 1)], 1) := rfl

end Rows

section Lists

def gadgetList (x : PresInput) : List GadgetRaw :=
  (cinstList x.1.1 x.1.2 x.2).map Sum.inl ++
    [.inr (true, 0), .inr (true, 1), .inr (false, 0), .inr (false, 1)]

def binaryRows (x : PresInput) : List (ℕ × List (ℕ × ℕ) × ℕ) :=
  (pvPairList (prefixList x.1.1 x.1.2 x.2)).map (fun ab => (Nat.pair 0 (encode ab),
    [(bvPref ab.1, 1), (bvPref ab.2, 1), (bvLc ab.1 ab.2, 1)], 0)) ++
  ((relWordsList x.1.1 x.1.2).filter fun y => decide (y ≠ [])).map (fun y =>
    (Nat.pair 1 (encode y), [(bvPref ((0, 0), y), 1), (bvPref ((0, 0), []), 1)], 0)) ++
  (cinstList x.1.1 x.1.2 x.2).map (fun c => (Nat.pair 2 (encode c),
    [(bvChain c.1.1 (letterOfRaw c, c.2, 0), 1), (bvPref (fixedRaw c), 1), (bvFx c, 1)], 0)) ++
  (ciList x.1.1 2).flatMap (fun c => (ciList x.1.1 2).map fun c' =>
    (Nat.pair 3 (encode (c, c')), [(bvChain false c, 1), (bvChain true c', 1),
      (bvLr c c', 1)], 0)) ++
  (gadgetList x).flatMap (fun g => (List.range 7).map fun t =>
    (Nat.pair 4 (encode (g, t)), (gadgetRowRaw (cleanList x.1.1 x.2) g t).map fun v => (v, 1),
      0)) ++
  [(Nat.pair 5 0, [(bvEndpt true, 1), (bvEndpt false, 1)], 1)]

def binaryVars (x : PresInput) : List ℕ :=
  (pvList (prefixList x.1.1 x.1.2 x.2)).map bvPref ++
  (pvPairList (prefixList x.1.1 x.1.2 x.2)).map (fun ab => bvLc ab.1 ab.2) ++
  ((ciList x.1.1 2).map (bvChain false) ++ (ciList x.1.1 2).map (bvChain true)) ++
  (cinstList x.1.1 x.1.2 x.2).map bvFx ++
  (ciList x.1.1 2).flatMap (fun c => (ciList x.1.1 2).map (bvLr c)) ++
  [bvEndv 0, bvEndv 1, bvMid true, bvMid false, bvEndpt true, bvEndpt false] ++
  (gadgetList x).flatMap (fun g => (List.range 8).map (bvGadget g))

variable {n : ℕ} {rels : List (List (ℕ × Bool))} {w : List (ℕ × Bool)}

theorem mem_gadgetList {z : GadgetRaw} : z ∈ gadgetList ((n, rels), w) ↔
    ∃ g : BinaryGadget (presentationOfLists n rels) (wordOfList n w), gadgetRaw g = z := by
  simp only [gadgetList, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil,
    or_false]
  constructor
  · rintro (⟨c, hc, rfl⟩ | rfl | rfl | rfl | rfl)
    · obtain ⟨ι, rfl⟩ := mem_cinstList.mp hc
      exact ⟨.chain ι, rfl⟩
    · exact ⟨.endpt true 0, rfl⟩
    · exact ⟨.endpt true 1, rfl⟩
    · exact ⟨.endpt false 0, rfl⟩
    · exact ⟨.endpt false 1, rfl⟩
  · rintro ⟨ι | ⟨β, k⟩, rfl⟩
    · exact Or.inl ⟨_, mem_cinstList.mpr ⟨ι, rfl⟩, rfl⟩
    · fin_cases k <;> cases β <;> simp [gadgetRaw]

theorem mem_binaryVars {z : ℕ} : z ∈ binaryVars ((n, rels), w) ↔
    ∃ v : BinaryVar (presentationOfLists n rels) (wordOfList n w), bvarCode v = z := by
  simp only [binaryVars, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range,
    List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ((((((⟨a, ha, rfl⟩ | ⟨ab, hab, rfl⟩) | (⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩)) |
      ⟨c, hc, rfl⟩) | ⟨c, hc, c', hc', rfl⟩) | (rfl | rfl | rfl | rfl | rfl | rfl)) |
      ⟨g, hg, i, hi, rfl⟩)
    · obtain ⟨x, rfl⟩ := mem_pvList.mp ha
      exact ⟨.pref x, rfl⟩
    · obtain ⟨xx, rfl⟩ := mem_pvPairList.mp hab
      exact ⟨.lc xx, rfl⟩
    · obtain ⟨c, rfl⟩ := (mem_chainPairList (rels := rels)).mp hc
      exact ⟨.chain .L c, rfl⟩
    · obtain ⟨c, rfl⟩ := (mem_chainPairList (rels := rels)).mp hc
      exact ⟨.chain .R c, rfl⟩
    · obtain ⟨ι, rfl⟩ := mem_cinstList.mp hc
      exact ⟨.fx ι, rfl⟩
    · obtain ⟨c, rfl⟩ := (mem_chainPairList (rels := rels)).mp hc
      obtain ⟨c', rfl⟩ := (mem_chainPairList (rels := rels)).mp hc'
      exact ⟨.lr c c', rfl⟩
    · exact ⟨.endv 0, rfl⟩
    · exact ⟨.endv 1, rfl⟩
    · exact ⟨.mid true, rfl⟩
    · exact ⟨.mid false, rfl⟩
    · exact ⟨.endpt true, rfl⟩
    · exact ⟨.endpt false, rfl⟩
    · obtain ⟨g, rfl⟩ := mem_gadgetList.mp hg
      exact ⟨.gadget g ⟨i, hi⟩, rfl⟩
  · rintro ⟨v, rfl⟩
    rcases v with x | xx | ⟨σ, c⟩ | ι | ⟨c, c'⟩ | i | β | β | ⟨g, i⟩
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
        ⟨_, mem_pvList.mpr ⟨x, rfl⟩, rfl⟩)))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
        ⟨_, mem_pvPairList.mpr ⟨xx, rfl⟩, rfl⟩)))))
    · rcases σ
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl
          ⟨_, mem_chainPairList.mpr ⟨c, rfl⟩, rfl⟩)))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inr
          ⟨_, mem_chainPairList.mpr ⟨c, rfl⟩, rfl⟩)))))
    · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨_, mem_cinstList.mpr ⟨ι, rfl⟩, rfl⟩)))
    · exact Or.inl (Or.inl (Or.inr
        ⟨_, mem_chainPairList.mpr ⟨c, rfl⟩, _, mem_chainPairList.mpr ⟨c', rfl⟩, rfl⟩))
    · fin_cases i
      · exact Or.inl (Or.inr (Or.inl rfl))
      · exact Or.inl (Or.inr (Or.inr (Or.inl rfl)))
    · cases β
      · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    · cases β
      · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))
      · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
    · exact Or.inr ⟨_, mem_gadgetList.mpr ⟨g, rfl⟩, i, i.2, rfl⟩

theorem mem_binaryRows {z : ℕ × List (ℕ × ℕ) × ℕ} : z ∈ binaryRows ((n, rels), w) ↔
    ∃ r : BinaryRow (presentationOfLists n rels) (wordOfList n w), browData r = z := by
  have hwc : cleanList n w = listOfWord (presentationOfLists n rels).n (wordOfList n w) :=
    (listOfWord_wordOfList n w).symm
  simp only [binaryRows, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range,
    List.mem_filter, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro (((((⟨ab, hab, rfl⟩ | ⟨y, ⟨hy, hne⟩, rfl⟩) | ⟨c, hc, rfl⟩) |
      ⟨c, hc, c', hc', rfl⟩) | ⟨g, hg, t, ht, rfl⟩) | rfl)
    · obtain ⟨xx, rfl⟩ := mem_pvPairList.mp hab
      exact ⟨.lc xx, browData_lc xx⟩
    · obtain ⟨u, hu, rfl⟩ := mem_relWordsList.mp hy
      have hu' : u ∈ (presentationOfLists n rels).prefixes (wordOfList n w) :=
        (presentationOfLists n rels).mem_prefixes.mpr
          ⟨u, List.mem_append_left _ hu, List.prefix_refl u⟩
      exact ⟨.rel ⟨⟨u, hu'⟩, hu, fun h => hne (List.map_eq_nil_iff.mpr h)⟩, browData_rel _⟩
    · obtain ⟨ι, rfl⟩ := mem_cinstList.mp hc
      exact ⟨.fx ι, browData_fx ι⟩
    · obtain ⟨c, rfl⟩ := (mem_chainPairList (rels := rels)).mp hc
      obtain ⟨c', rfl⟩ := (mem_chainPairList (rels := rels)).mp hc'
      exact ⟨.lr c c', browData_lr c c'⟩
    · obtain ⟨g, rfl⟩ := mem_gadgetList.mp hg
      exact ⟨.gadget g ⟨t, ht⟩, browData_gadget g ⟨t, ht⟩ hwc⟩
    · exact ⟨.final, browData_final⟩
  · rintro ⟨r, rfl⟩
    rcases r with xx | r | ι | ⟨c, c'⟩ | ⟨g, t⟩ | _
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
        ⟨_, mem_pvPairList.mpr ⟨xx, rfl⟩, (browData_lc xx).symm⟩))))
    · refine Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
        ⟨_, ⟨mem_relWordsList.mpr ⟨r.1.1, r.2.1, rfl⟩, fun h => r.2.2 ?_⟩,
          (browData_rel r).symm⟩))))
      exact List.map_eq_nil_iff.mp h
    · exact Or.inl (Or.inl (Or.inl (Or.inr
        ⟨_, mem_cinstList.mpr ⟨ι, rfl⟩, (browData_fx ι).symm⟩)))
    · exact Or.inl (Or.inl (Or.inr ⟨_, mem_chainPairList.mpr ⟨c, rfl⟩, _,
        mem_chainPairList.mpr ⟨c', rfl⟩, (browData_lr c c').symm⟩))
    · exact Or.inl (Or.inr ⟨_, mem_gadgetList.mpr ⟨g, rfl⟩, t, t.2,
        (browData_gadget g t hwc).symm⟩)
    · exact Or.inr (browData_final (P := presentationOfLists n rels)
        (W := wordOfList n w)).symm

end Lists

section Primrec

theorem primrec_bvPref : Primrec bvPref := primrec_pair (Primrec.const 0) Primrec.encode

theorem primrec_bvLc : Primrec₂ bvLc :=
  primrec_pair (Primrec.const 1) (Primrec.encode.comp (Primrec.pair Primrec.fst Primrec.snd))

theorem primrec_bvChain : Primrec₂ bvChain :=
  primrec_pair (Primrec.const 2) (Primrec.encode.comp (Primrec.pair Primrec.fst Primrec.snd))

theorem primrec_bvFx : Primrec bvFx := primrec_pair (Primrec.const 3) Primrec.encode

theorem primrec_bvLr : Primrec₂ bvLr :=
  primrec_pair (Primrec.const 4) (Primrec.encode.comp (Primrec.pair Primrec.fst Primrec.snd))

theorem primrec_bvEndv : Primrec bvEndv := primrec_pair (Primrec.const 5) Primrec.id

theorem primrec_bvMid : Primrec bvMid := primrec_pair (Primrec.const 6) Primrec.encode

theorem primrec_bvEndpt : Primrec bvEndpt := primrec_pair (Primrec.const 7) Primrec.encode

theorem primrec_bvGadget : Primrec₂ bvGadget :=
  primrec_pair (Primrec.const 8) (Primrec.encode.comp (Primrec.pair Primrec.fst Primrec.snd))

theorem primrec_gadgetLettersRaw :
    Primrec fun c : (List (ℕ × Bool) × GadgetRaw) × ℕ => gadgetLettersRaw c.1.1 c.1.2 c.2 := by
  have ht : Primrec fun c : (List (ℕ × Bool) × GadgetRaw) × ℕ => c.2 := Primrec.snd
  have hg : Primrec₂ fun (c : (List (ℕ × Bool) × GadgetRaw) × ℕ) (d : CInstRaw) =>
      if d.1.1 then (if c.2 = 0 then bvPref (incomingRaw d)
        else if c.2 = 1 then bvChain true (letterOfRaw d, d.2, 0) else bvPref (fixedRaw d))
      else (if c.2 = 0 then bvChain false (letterOfRaw d, d.2, 0)
        else if c.2 = 1 then bvPref (incomingRaw d) else bvPref (fixedRaw d)) := by
    have hd : Primrec fun q : ((List (ℕ × Bool) × GadgetRaw) × ℕ) × CInstRaw => q.2 :=
      Primrec.snd
    have ht' := ht.comp (Primrec.fst (β := CInstRaw))
    have hin := primrec_bvPref.comp (primrec_incomingRaw.comp hd)
    have hfx := primrec_bvPref.comp (primrec_fixedRaw.comp hd)
    have hch : ∀ s : Bool, Primrec fun q : ((List (ℕ × Bool) × GadgetRaw) × ℕ) × CInstRaw =>
        bvChain s (letterOfRaw q.2, q.2.2, 0) := fun s =>
      primrec_bvChain.comp (Primrec.const s) (Primrec.pair (primrec_letterOfRaw.comp hd)
        (Primrec.pair (Primrec.snd.comp hd) (Primrec.const 0)))
    exact Primrec.ite
      (Primrec.eq.comp (Primrec.fst.comp (Primrec.fst.comp hd)) (Primrec.const true))
      (Primrec.ite (Primrec.eq.comp ht' (Primrec.const 0)) hin
        (Primrec.ite (Primrec.eq.comp ht' (Primrec.const 1)) (hch true) hfx))
      (Primrec.ite (Primrec.eq.comp ht' (Primrec.const 0)) (hch false)
        (Primrec.ite (Primrec.eq.comp ht' (Primrec.const 1)) hin hfx))
  have hh : Primrec₂ fun (c : (List (ℕ × Bool) × GadgetRaw) × ℕ) (b : Bool × ℕ) =>
      if b.2 = 0 then (if c.2 = 0 then bvEndv 0
        else if c.2 = 1 then bvPref ((0, 0), if b.1 then c.1.1 else []) else bvMid b.1)
      else (if c.2 = 0 then bvMid b.1 else if c.2 = 1 then bvEndv 1 else bvEndpt b.1) := by
    have hb : Primrec fun q : ((List (ℕ × Bool) × GadgetRaw) × ℕ) × (Bool × ℕ) => q.2 :=
      Primrec.snd
    have ht' := ht.comp (Primrec.fst (β := Bool × ℕ))
    have hmid := primrec_bvMid.comp (Primrec.fst.comp hb)
    exact Primrec.ite (Primrec.eq.comp (Primrec.snd.comp hb) (Primrec.const 0))
      (Primrec.ite (Primrec.eq.comp ht' (Primrec.const 0)) (Primrec.const _)
        (Primrec.ite (Primrec.eq.comp ht' (Primrec.const 1))
          (primrec_bvPref.comp (Primrec.pair (Primrec.const (0, 0)) (Primrec.ite
            (Primrec.eq.comp (Primrec.fst.comp hb) (Primrec.const true))
            (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)) (Primrec.const [])))) hmid))
      (Primrec.ite (Primrec.eq.comp ht' (Primrec.const 0)) hmid
        (Primrec.ite (Primrec.eq.comp ht' (Primrec.const 1)) (Primrec.const _)
          (primrec_bvEndpt.comp (Primrec.fst.comp hb))))
  refine (Primrec.sumCasesOn (Primrec.snd.comp Primrec.fst) hg hh).of_eq ?_
  rintro ⟨⟨wc, d | b⟩, t⟩ <;> rfl

theorem primrec_gadgetRowRaw :
    Primrec fun c : (List (ℕ × Bool) × GadgetRaw) × ℕ => gadgetRowRaw c.1.1 c.1.2 c.2 := by
  have ht : Primrec fun c : (List (ℕ × Bool) × GadgetRaw) × ℕ => c.2 := Primrec.snd
  have hL : ∀ j : ℕ, Primrec fun c : (List (ℕ × Bool) × GadgetRaw) × ℕ =>
      gadgetLettersRaw c.1.1 c.1.2 j := fun j =>
    primrec_gadgetLettersRaw.comp (Primrec.pair Primrec.fst (Primrec.const j))
  have hG : ∀ i : ℕ, Primrec fun c : (List (ℕ × Bool) × GadgetRaw) × ℕ => bvGadget c.1.2 i :=
    fun i => primrec_bvGadget.comp (Primrec.snd.comp Primrec.fst) (Primrec.const i)
  exact Primrec.ite (Primrec.eq.comp ht (Primrec.const 0)) (primrec_list3 (hL 0) (hG 0) (hG 2))
    (Primrec.ite (Primrec.eq.comp ht (Primrec.const 1)) (primrec_list3 (hL 1) (hG 1) (hG 3))
    (Primrec.ite (Primrec.eq.comp ht (Primrec.const 2)) (primrec_list3 (hL 0) (hG 1) (hG 4))
    (Primrec.ite (Primrec.eq.comp ht (Primrec.const 3)) (primrec_list3 (hG 0) (hL 1) (hG 5))
    (Primrec.ite (Primrec.eq.comp ht (Primrec.const 4)) (primrec_list3 (hG 2) (hG 3) (hG 6))
    (Primrec.ite (Primrec.eq.comp ht (Primrec.const 5)) (primrec_list3 (hG 4) (hG 5) (hG 7))
      (primrec_list3 (hG 7) (hG 6) (hL 2)))))))

theorem primrec_gadgetList : Primrec gadgetList :=
  Primrec.list_append.comp (Primrec.list_map primrec_cinstList
    (Primrec.sumInl.comp Primrec.snd)) (Primrec.const _)

theorem primrec_binaryRows : Primrec binaryRows := by
  have hpre := primrec_prefixList
  have hn : Primrec fun x : PresInput => x.1.1 := Primrec.fst.comp Primrec.fst
  have h1 : Primrec fun x : PresInput => (pvPairList (prefixList x.1.1 x.1.2 x.2)).map
      (fun ab => (Nat.pair 0 (encode ab),
        [(bvPref ab.1, 1), (bvPref ab.2, 1), (bvLc ab.1 ab.2, 1)], 0)) := by
    have hab : Primrec fun q : PresInput × (PrefVarRaw × PrefVarRaw) => q.2 := Primrec.snd
    exact Primrec.list_map (primrec_pvPairList.comp hpre) (Primrec.pair
      (primrec_pair (Primrec.const 0) (Primrec.encode.comp hab)) (Primrec.pair (primrec_list3
        (Primrec.pair (primrec_bvPref.comp (Primrec.fst.comp hab)) (Primrec.const _))
        (Primrec.pair (primrec_bvPref.comp (Primrec.snd.comp hab)) (Primrec.const _))
        (Primrec.pair (primrec_bvLc.comp (Primrec.fst.comp hab) (Primrec.snd.comp hab))
          (Primrec.const _))) (Primrec.const _)))
  have h2 : Primrec fun x : PresInput => ((relWordsList x.1.1 x.1.2).filter
      fun y => decide (y ≠ [])).map (fun y => (Nat.pair 1 (encode y),
        [(bvPref ((0, 0), y), 1), (bvPref ((0, 0), []), 1)], 0)) := by
    have hy : Primrec fun q : PresInput × List (ℕ × Bool) => q.2 := Primrec.snd
    exact Primrec.list_map (primrec_listFilter (p := fun _ y => y ≠ [])
      (primrec_relWordsList.comp hn (Primrec.snd.comp Primrec.fst))
      (Primrec.eq.comp Primrec.snd (Primrec.const [])).not) (Primrec.pair
        (primrec_pair (Primrec.const 1) (Primrec.encode.comp hy)) (Primrec.pair (primrec_list2
          (Primrec.pair (primrec_bvPref.comp (Primrec.pair (Primrec.const (0, 0)) hy))
            (Primrec.const _)) (Primrec.const _)) (Primrec.const _)))
  have h3 : Primrec fun x : PresInput => (cinstList x.1.1 x.1.2 x.2).map (fun c =>
      (Nat.pair 2 (encode c), [(bvChain c.1.1 (letterOfRaw c, c.2, 0), 1),
        (bvPref (fixedRaw c), 1), (bvFx c, 1)], 0)) := by
    have hc : Primrec fun q : PresInput × CInstRaw => q.2 := Primrec.snd
    exact Primrec.list_map primrec_cinstList (Primrec.pair
      (primrec_pair (Primrec.const 2) (Primrec.encode.comp hc)) (Primrec.pair (primrec_list3
        (Primrec.pair (primrec_bvChain.comp (Primrec.fst.comp (Primrec.fst.comp hc))
          (Primrec.pair (primrec_letterOfRaw.comp hc) (Primrec.pair (Primrec.snd.comp hc)
            (Primrec.const 0)))) (Primrec.const _))
        (Primrec.pair (primrec_bvPref.comp (primrec_fixedRaw.comp hc)) (Primrec.const _))
        (Primrec.pair (primrec_bvFx.comp hc) (Primrec.const _))) (Primrec.const _)))
  have h4 : Primrec fun x : PresInput => (ciList x.1.1 2).flatMap (fun c =>
      (ciList x.1.1 2).map fun c' => (Nat.pair 3 (encode (c, c')),
        [(bvChain false c, 1), (bvChain true c', 1), (bvLr c c', 1)], 0)) := by
    have hc : Primrec fun q : (PresInput × ChainRaw) × ChainRaw => q.1.2 :=
      Primrec.snd.comp Primrec.fst
    have hc' : Primrec fun q : (PresInput × ChainRaw) × ChainRaw => q.2 := Primrec.snd
    exact Primrec.list_flatMap ((primrec_ciList 2).comp hn) (Primrec.list_map
      ((primrec_ciList 2).comp (hn.comp Primrec.fst)) (Primrec.pair
        (primrec_pair (Primrec.const 3) (Primrec.encode.comp (Primrec.pair hc hc')))
        (Primrec.pair (primrec_list3
          (Primrec.pair (primrec_bvChain.comp (Primrec.const false) hc) (Primrec.const _))
          (Primrec.pair (primrec_bvChain.comp (Primrec.const true) hc') (Primrec.const _))
          (Primrec.pair (primrec_bvLr.comp hc hc') (Primrec.const _))) (Primrec.const _))))
  have h5 : Primrec fun x : PresInput => (gadgetList x).flatMap (fun g =>
      (List.range 7).map fun t => (Nat.pair 4 (encode (g, t)),
        (gadgetRowRaw (cleanList x.1.1 x.2) g t).map fun v => (v, 1), 0)) := by
    have hx : Primrec fun q : (PresInput × GadgetRaw) × ℕ => q.1.1 :=
      Primrec.fst.comp Primrec.fst
    have hg : Primrec fun q : (PresInput × GadgetRaw) × ℕ => q.1.2 :=
      Primrec.snd.comp Primrec.fst
    have ht : Primrec fun q : (PresInput × GadgetRaw) × ℕ => q.2 := Primrec.snd
    have hwc := primrec_cleanList.comp (Primrec.fst.comp (Primrec.fst.comp hx))
      (Primrec.snd.comp hx)
    exact Primrec.list_flatMap primrec_gadgetList (Primrec.list_map
      (Primrec.const (List.range 7)) (Primrec.pair (primrec_pair (Primrec.const 4)
        (Primrec.encode.comp (Primrec.pair hg ht))) (Primrec.pair (Primrec.list_map
          (primrec_gadgetRowRaw.comp (Primrec.pair (Primrec.pair hwc hg) ht))
          (Primrec.pair Primrec.snd (Primrec.const 1))) (Primrec.const _))))
  exact Primrec.list_append.comp (Primrec.list_append.comp (Primrec.list_append.comp
    (Primrec.list_append.comp (Primrec.list_append.comp h1 h2) h3) h4) h5) (Primrec.const _)

theorem primrec_binaryVars : Primrec binaryVars := by
  have hpre := primrec_prefixList
  have hn : Primrec fun x : PresInput => x.1.1 := Primrec.fst.comp Primrec.fst
  have hci := (primrec_ciList 2).comp hn
  have v1 : Primrec fun x : PresInput => (pvList (prefixList x.1.1 x.1.2 x.2)).map bvPref :=
    Primrec.list_map (primrec_pvList.comp hpre) (primrec_bvPref.comp Primrec.snd)
  have v2 : Primrec fun x : PresInput =>
      (pvPairList (prefixList x.1.1 x.1.2 x.2)).map (fun ab => bvLc ab.1 ab.2) :=
    Primrec.list_map (primrec_pvPairList.comp hpre)
      (primrec_bvLc.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))
  have v3 : Primrec fun x : PresInput =>
      (ciList x.1.1 2).map (bvChain false) ++ (ciList x.1.1 2).map (bvChain true) :=
    Primrec.list_append.comp
      (Primrec.list_map hci (primrec_bvChain.comp (Primrec.const false) Primrec.snd))
      (Primrec.list_map hci (primrec_bvChain.comp (Primrec.const true) Primrec.snd))
  have v4 : Primrec fun x : PresInput => (cinstList x.1.1 x.1.2 x.2).map bvFx :=
    Primrec.list_map primrec_cinstList (primrec_bvFx.comp Primrec.snd)
  have v5 : Primrec fun x : PresInput =>
      (ciList x.1.1 2).flatMap (fun c => (ciList x.1.1 2).map (bvLr c)) :=
    Primrec.list_flatMap hci (Primrec.list_map (hci.comp Primrec.fst)
      (primrec_bvLr.comp (Primrec.snd.comp Primrec.fst) Primrec.snd))
  have v7 : Primrec fun x : PresInput =>
      (gadgetList x).flatMap (fun g => (List.range 8).map (bvGadget g)) :=
    Primrec.list_flatMap primrec_gadgetList (Primrec.list_map
      (Primrec.const (List.range 8)) (primrec_bvGadget.comp (Primrec.snd.comp Primrec.fst)
        Primrec.snd))
  exact Primrec.list_append.comp (Primrec.list_append.comp (Primrec.list_append.comp
    (Primrec.list_append.comp (Primrec.list_append.comp (Primrec.list_append.comp v1 v2) v3)
      v4) v5) (Primrec.const _)) v7

end Primrec

section System

def binaryCode (x : PresInput) : SystemCode := (binaryVars x, normRowsCode 2 (binaryRows x))

theorem primrec_binaryCode : Primrec binaryCode :=
  Primrec.pair primrec_binaryVars ((primrec_normRowsCode 2).comp primrec_binaryRows)

def representsBinaryOf (P : FinPres) (W : Word P.n) (x : PresInput)
    (hV : ∀ z, z ∈ binaryVars x ↔ ∃ v : BinaryVar P W, bvarCode v = z)
    (hR : ∀ z, z ∈ binaryRows x ↔ ∃ r : BinaryRow P W, browData r = z) :
    (binaryCode x).Represents (binarySystem P W) :=
  representsOfRaw (BinaryVar P W) (BinaryRow P W) BinaryRow.row BinaryRow.rhs
    bvarCode bvarCode_injective browCode browCode_injective _ hV _ hR

def representsBinary (n : ℕ) (rels : List (List (ℕ × Bool))) (w : List (ℕ × Bool)) :
    (binaryCode ((n, rels), w)).Represents
      (binarySystem (presentationOfLists n rels) (wordOfList n w)) :=
  representsBinaryOf (presentationOfLists n rels) (wordOfList n w) _
    (fun _ => mem_binaryVars) (fun _ => mem_binaryRows)

end System

end B0151
