module

public import B0127.Coding.GameLists

@[expose] public section

namespace B0127

open B0060.Statements B0060.Statements.BI HaltingGameValue
open Encodable

universe u

namespace GameData

variable (g : GameData)

noncomputable abbrev system : ConstraintSystem := gameSystem g.syncGame

def varEnc : Fin (g.nX + 1) × Fin (g.nA + 1) → List ℕ := fun v => [v.1, v.2]

def conEnc : GameCon g.syncGame → List ℕ
  | .inl x => [0, x]
  | .inr q => [1, q.1.1, q.1.2.1, q.1.2.2.1, q.1.2.2.2]

def valEnc : Fin (g.nX + 1) × Fin (g.nA + 1) → Bool → ℕ := fun _ b => b.toNat

noncomputable abbrev zEnc : Var (system g) → List ℕ :=
  varCode (I := system g) (varEnc g) (conEnc g)

noncomputable abbrev aEnc : (z : Var (system g)) → z.Val → List ℕ :=
  valCode (I := system g) (valEnc g)

noncomputable abbrev tEnc : Table (system g) → List ℕ :=
  tableCode (I := system g) (varEnc g) (conEnc g)

noncomputable abbrev cEnc : Const (system g) → List ℕ :=
  constCode (I := system g) (varEnc g) (conEnc g) (valEnc g)

noncomputable abbrev oEnc : Base (system g) → List ℕ :=
  baseCode (I := system g) (varEnc g) (conEnc g) (valEnc g)

noncomputable abbrev enc : Elt (system g) → List ℕ :=
  eltCode (I := system g) (varEnc g) (conEnc g) (valEnc g)

theorem varEnc_injective : Function.Injective (varEnc g) := by
  rintro ⟨x, a⟩ ⟨y, b⟩ h
  simp only [varEnc, List.cons.injEq, and_true] at h
  exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)

theorem conEnc_injective : Function.Injective (conEnc g) := by
  rintro (x | ⟨⟨x, y, a, b⟩, hq⟩) (x' | ⟨⟨x', y', a', b'⟩, hq'⟩) h <;>
    simp [conEnc, Fin.ext_iff] at h ⊢ <;> exact h

theorem valEnc_injective (x : Fin (g.nX + 1) × Fin (g.nA + 1)) :
    Function.Injective (valEnc g x) := bool_toNat_injective

theorem enc_injective : Function.Injective (enc g) :=
  eltCode_injective (I := system g) (varEnc_injective g) (conEnc_injective g) (valEnc_injective g)

theorem cEnc_injective : Function.Injective (cEnc g) :=
  constCode_injective (I := system g) (varEnc_injective g) (conEnc_injective g)
    (valEnc_injective g)

theorem mem_varCodes {l : List ℕ} : l ∈ varCodes g ↔ ∃ v, varEnc g v = l := by
  simp only [varCodes, List.mem_flatMap, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨x, hx, a, ha, rfl⟩
    exact ⟨(⟨x, hx⟩, ⟨a, ha⟩), rfl⟩
  · rintro ⟨⟨x, a⟩, rfl⟩
    exact ⟨x, x.isLt, a, a.isLt, rfl⟩

theorem mem_forbCodes {l : List ℕ} : l ∈ forbCodes g ↔
    ∃ q : {q : Fin (g.nX + 1) × Fin (g.nX + 1) × Fin (g.nA + 1) × Fin (g.nA + 1) //
      IsForbidden g.syncGame q}, [1, (q.1.1 : ℕ), q.1.2.1, q.1.2.2.1, q.1.2.2.2] = l := by
  simp only [forbCodes, List.mem_flatMap, List.mem_range]
  constructor
  · rintro ⟨x, hx, y, hy, a, ha, b, hb, hl⟩
    by_cases hf : forbB g x y a b = true
    · rw [ite_eq_left hf, List.mem_singleton] at hl
      exact ⟨⟨(⟨x, hx⟩, ⟨y, hy⟩, ⟨a, ha⟩, ⟨b, hb⟩),
        (isForbidden_iff g ⟨x, hx⟩ ⟨y, hy⟩ ⟨a, ha⟩ ⟨b, hb⟩).mpr hf⟩, hl.symm⟩
    · rw [ite_eq_right hf] at hl
      exact absurd hl List.not_mem_nil
  · rintro ⟨⟨⟨x, y, a, b⟩, hq⟩, rfl⟩
    refine ⟨x, x.isLt, y, y.isLt, a, a.isLt, b, b.isLt, ?_⟩
    rw [ite_eq_left ((isForbidden_iff g x y a b).mp hq)]
    exact List.mem_singleton_self _

theorem mem_conCodes {l : List ℕ} : l ∈ conCodes g ↔ ∃ γ : (system g).Con, conEnc g γ = l := by
  simp only [conCodes, List.mem_append, List.mem_map, List.mem_range, mem_forbCodes]
  constructor
  · rintro (⟨x, hx, rfl⟩ | ⟨q, rfl⟩)
    · exact ⟨Sum.inl ⟨x, hx⟩, rfl⟩
    · exact ⟨Sum.inr q, rfl⟩
  · rintro ⟨x | q, rfl⟩
    · exact Or.inl ⟨x, x.isLt, rfl⟩
    · exact Or.inr ⟨q, rfl⟩

theorem conArity_conEnc (γ : (system g).Con) :
    conArity g (conEnc g γ) = (system g).arity γ := by
  rcases γ with x | q <;> rfl

theorem scopeCode_conEnc (γ : (system g).Con) (i : Fin ((system g).arity γ)) :
    scopeCode (conEnc g γ) i = varEnc g ((system g).scope γ i) := by
  rcases γ with x | q
  · rfl
  · change Fin 2 at i
    fin_cases i <;> rfl

theorem toNat_le_one (b : Bool) : b.toNat ≤ 1 := by
  cases b <;> decide

theorem mem_oneHotCodes {l : List ℕ} :
    l ∈ oneHotCodes g ↔ l.length = g.nA + 1 ∧ (∀ e ∈ l, e ≤ 1) ∧ 1 ∈ l := by
  simp only [oneHotCodes, List.mem_flatMap, mem_allLists]
  constructor
  · rintro ⟨l', ⟨h1, h2⟩, hl⟩
    by_cases h : l'.idxOf 1 < l'.length
    · rw [ite_eq_left h, List.mem_singleton] at hl
      subst hl
      refine ⟨h1, fun e he => ?_, List.idxOf_lt_length_iff.mp h⟩
      rcases List.mem_cons.mp (h2 e he) with rfl | he'
      · exact Nat.zero_le _
      · rw [List.mem_singleton.mp he']
    · rw [ite_eq_right h] at hl
      exact absurd hl List.not_mem_nil
  · rintro ⟨h1, h2, h3⟩
    refine ⟨l, ⟨h1, fun e he => ?_⟩, ?_⟩
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (h2 e he) with rfl | rfl
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_singleton_self _)
    · rw [ite_eq_left (List.idxOf_lt_length_iff.mpr h3)]
      exact List.mem_singleton_self _

theorem aEnc_row (γ : (system g).Con) (t : (Var.row (I := system g) γ).Val) :
    aEnc g (.row γ) t = List.ofFn fun i => Bool.toNat (t.1 i) := rfl

theorem mem_allowedCodes (γ : (system g).Con) {l : List ℕ} :
    l ∈ allowedCodes g (conEnc g γ) ↔ ∃ t, aEnc g (.row γ) t = l := by
  rcases γ with x | ⟨q, hq⟩
  · change l ∈ oneHotCodes g ↔ _
    rw [mem_oneHotCodes]
    constructor
    · rintro ⟨h1, h2, h3⟩
      obtain ⟨j, hj, hj1⟩ := List.getElem_of_mem h3
      let t : Fin (g.nA + 1) → Bool := fun a => decide (l.getI a = 1)
      have ht : t ∈ gameAllowed g.syncGame (.inl x) := by
        refine (mem_gameAllowed_inl (G := g.syncGame)).mpr ⟨⟨j, h1 ▸ hj⟩, ?_⟩
        simp only [t, decide_eq_true_eq]
        rw [List.getI_eq_getElem _ hj, hj1]
      refine ⟨⟨t, ht⟩, ?_⟩
      show List.ofFn (fun i : Fin (g.nA + 1) => Bool.toNat (t i)) = l
      refine List.ext_getElem (by simp [h1]) fun a ha1 ha2 => ?_
      rw [List.getElem_ofFn]
      have hle := h2 _ (List.getElem_mem ha2)
      simp only [t]
      rw [List.getI_eq_getElem _ ha2]
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h | h <;> simp [h]
    · rintro ⟨⟨t, ht⟩, rfl⟩
      obtain ⟨a, ha⟩ := (mem_gameAllowed_inl (G := g.syncGame)).mp ht
      refine ⟨List.length_ofFn, fun e he => ?_, ?_⟩
      · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp he
        exact toNat_le_one _
      · refine List.mem_ofFn.mpr ⟨a, ?_⟩
        show Bool.toNat (t a) = 1
        rw [ha]
        rfl
  · change l ∈ [[0, 0], [0, 1], [1, 0]] ↔ _
    constructor
    · intro hl
      have mk : ∀ t : Fin 2 → Bool, ¬ (t 0 = true ∧ t 1 = true) →
          ∃ t' : ↥((system g).allowed (.inr ⟨q, hq⟩)), aEnc g (.row (.inr ⟨q, hq⟩)) t' =
            [(t 0).toNat, (t 1).toNat] := fun t h =>
        ⟨⟨t, (mem_gameAllowed_inr (G := g.syncGame)).mpr h⟩, rfl⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl
      · exact mk ![false, false] (by decide)
      · exact mk ![false, true] (by decide)
      · exact mk ![true, false] (by decide)
    · rintro ⟨⟨t, ht⟩, rfl⟩
      revert t
      intro (t : Fin 2 → Bool) ht
      have h := (mem_gameAllowed_inr (G := g.syncGame)).mp ht
      change [(t 0).toNat, (t 1).toNat] ∈ [[0, 0], [0, 1], [1, 0]]
      revert h
      cases t 0 <;> cases t 1 <;> decide

theorem mem_boolCodes {l : List ℕ} : l ∈ [[0], [1]] ↔ ∃ b : Bool, [b.toNat] = l := by
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro (rfl | rfl)
    · exact ⟨false, rfl⟩
    · exact ⟨true, rfl⟩
  · rintro ⟨_ | _, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr rfl

theorem mem_valCodes (z : Var (system g)) {l : List ℕ} :
    l ∈ valCodes g (zEnc g z) ↔ ∃ a, aEnc g z a = l := by
  cases z with
  | var v =>
    change l ∈ [[0], [1]] ↔ _
    exact mem_boolCodes
  | row γ =>
    change l ∈ allowedCodes g (decodeList (encode (conEnc g γ))) ↔ _
    rw [decodeList_encode]
    exact mem_allowedCodes g γ
  | u =>
    change l ∈ [[0], [1]] ↔ _
    exact mem_boolCodes
  | v =>
    change l ∈ [[0], [1]] ↔ _
    exact mem_boolCodes

theorem mem_zCodes {l : List ℕ} : l ∈ zCodes g ↔ ∃ z, zEnc g z = l := by
  simp only [zCodes, List.mem_append, List.mem_map, mem_varCodes, mem_conCodes, List.mem_cons,
    List.not_mem_nil, or_false]
  constructor
  · rintro ((⟨_, ⟨v, rfl⟩, rfl⟩ | ⟨_, ⟨γ, rfl⟩, rfl⟩) | rfl | rfl)
    · exact ⟨.var v, rfl⟩
    · exact ⟨.row γ, rfl⟩
    · exact ⟨.u, rfl⟩
    · exact ⟨.v, rfl⟩
  · rintro ⟨z | γ | _ | _, rfl⟩
    · exact Or.inl (Or.inl ⟨_, ⟨z, rfl⟩, rfl⟩)
    · exact Or.inl (Or.inr ⟨_, ⟨γ, rfl⟩, rfl⟩)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)

theorem mem_tableCodes {l : List ℕ} : l ∈ tableCodes g ↔ ∃ T, tEnc g T = l := by
  simp only [tableCodes, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range,
    mem_zCodes, mem_conCodes, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ((⟨_, ⟨z, rfl⟩, rfl⟩ | ⟨_, ⟨γ, rfl⟩, i, hi, rfl⟩) | rfl | rfl | rfl)
    · exact ⟨.E z, rfl⟩
    · rw [conArity_conEnc] at hi
      exact ⟨.G γ ⟨i, hi⟩, rfl⟩
    · exact ⟨.NOT, rfl⟩
    · exact ⟨.AND, rfl⟩
    · exact ⟨.M, rfl⟩
  · rintro ⟨z | ⟨γ, i⟩ | _ | _ | _, rfl⟩
    · exact Or.inl (Or.inl ⟨_, ⟨z, rfl⟩, rfl⟩)
    · refine Or.inl (Or.inr ⟨_, ⟨γ, rfl⟩, i, ?_, rfl⟩)
      rw [conArity_conEnc]
      exact i.isLt
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))

theorem mem_constCodes {l : List ℕ} : l ∈ constCodes g ↔ ∃ κ, cEnc g κ = l := by
  simp only [constCodes, List.mem_append, List.mem_map, List.mem_flatMap, mem_zCodes,
    mem_tableCodes, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro (((rfl | rfl | rfl) | ⟨_, ⟨z, rfl⟩, ac, hac, rfl⟩) | ⟨_, ⟨T, rfl⟩, rfl⟩)
    · exact ⟨.zero, rfl⟩
    · exact ⟨.one, rfl⟩
    · exact ⟨.col, rfl⟩
    · obtain ⟨a, rfl⟩ := (mem_valCodes g z).mp hac
      exact ⟨.val z a, rfl⟩
    · exact ⟨.table T, rfl⟩
  · rintro ⟨_ | _ | _ | ⟨z, a⟩ | T, rfl⟩
    · exact Or.inl (Or.inl (Or.inl rfl))
    · exact Or.inl (Or.inl (Or.inr (Or.inl rfl)))
    · exact Or.inl (Or.inl (Or.inr (Or.inr rfl)))
    · exact Or.inl (Or.inr ⟨_, ⟨z, rfl⟩, _, (mem_valCodes g z).mpr ⟨a, rfl⟩, rfl⟩)
    · exact Or.inr ⟨_, ⟨T, rfl⟩, rfl⟩

theorem mem_baseCodes {l : List ℕ} : l ∈ baseCodes g ↔ ∃ o, oEnc g o = l := by
  simp only [baseCodes, List.mem_append, List.mem_map, mem_zCodes, mem_constCodes,
    List.mem_singleton]
  constructor
  · rintro ((⟨_, ⟨z, rfl⟩, rfl⟩ | rfl) | ⟨_, ⟨κ, rfl⟩, rfl⟩)
    · exact ⟨.var z, rfl⟩
    · exact ⟨.s, rfl⟩
    · exact ⟨.const κ, rfl⟩
  · rintro ⟨z | _ | κ, rfl⟩
    · exact Or.inl (Or.inl ⟨_, ⟨z, rfl⟩, rfl⟩)
    · exact Or.inl (Or.inr rfl)
    · exact Or.inr ⟨_, ⟨κ, rfl⟩, rfl⟩

theorem oEnc_bit (b : Bool) : oEnc g (bit (system g) b) = baseBit b.toNat := by
  cases b <;> rfl

theorem getI_ofFn {m : ℕ} (f : Fin m → ℕ) (i : Fin m) : (List.ofFn f).getI i = f i := by
  rw [List.getI_eq_getElem _ (by simp), List.getElem_ofFn]

theorem mem_rowCodes (T : Table (system g)) {tl : List (List ℕ)} :
    tl ∈ rowCodes g (tEnc g T) ↔
      ∃ t ∈ T.tuples (system g), List.ofFn (fun i => oEnc g (t i)) = tl := by
  cases T with
  | E z =>
    change tl ∈ rowsE g (decodeList (encode (zEnc g z))) ↔ _
    rw [decodeList_encode]
    unfold rowsE
    simp only [List.mem_cons, List.mem_map, mem_valCodes, Table.tuples, Set.mem_union]
    constructor
    · rintro (rfl | ⟨_, ⟨a, rfl⟩, rfl⟩)
      · exact ⟨_, Or.inl rfl, rfl⟩
      · exact ⟨_, Or.inr ⟨a, rfl⟩, rfl⟩
    · rintro ⟨t, rfl | ⟨a, rfl⟩, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨_, ⟨a, rfl⟩, rfl⟩
  | G γ i =>
    change tl ∈ rowsG g (decodeList (encode (conEnc g γ))) i ↔ _
    rw [decodeList_encode]
    unfold rowsG
    rw [scopeCode_conEnc]
    simp only [List.mem_cons, List.mem_map, mem_allowedCodes, Table.tuples, Set.mem_union]
    constructor
    · rintro (rfl | ⟨_, ⟨t, rfl⟩, rfl⟩)
      · exact ⟨_, Or.inl rfl, rfl⟩
      · refine ⟨_, Or.inr ⟨t, rfl⟩, ?_⟩
        have hg : (aEnc g (.row γ) t).getI i = Bool.toNat (t.1 i) := getI_ofFn _ _
        rw [hg]
        rfl
    · rintro ⟨t, rfl | ⟨t, rfl⟩, rfl⟩
      · exact Or.inl rfl
      · refine Or.inr ⟨_, ⟨t, rfl⟩, ?_⟩
        have hg : (aEnc g (.row γ) t).getI i = Bool.toNat (t.1 i) := getI_ofFn _ _
        rw [hg]
        rfl
  | NOT =>
    change tl ∈ rowsNOT ↔ _
    unfold rowsNOT
    simp only [List.mem_cons, List.not_mem_nil, or_false, Table.tuples]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨_, Or.inl rfl, rfl⟩
      · exact ⟨_, Or.inr rfl, rfl⟩
    · rintro ⟨t, rfl | rfl, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
  | AND =>
    change tl ∈ [[baseBit 0, baseBit 0, baseBit 0], [baseBit 0, baseBit 1, baseBit 0],
      [baseBit 1, baseBit 0, baseBit 0], [baseBit 1, baseBit 1, baseBit 1]] ↔ _
    simp only [List.mem_cons, List.not_mem_nil, or_false, Table.tuples]
    constructor
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨_, ⟨(false, false), rfl⟩, rfl⟩
      · exact ⟨_, ⟨(false, true), rfl⟩, rfl⟩
      · exact ⟨_, ⟨(true, false), rfl⟩, rfl⟩
      · exact ⟨_, ⟨(true, true), rfl⟩, rfl⟩
    · rintro ⟨t, ⟨⟨_ | _, _ | _⟩, rfl⟩, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
  | M =>
    change tl ∈ (baseCodes g).map (fun w => [baseBit 1, w, w]) ++
      (baseCodes g).map (fun w => [baseBit 0, w, baseBit 0]) ↔ _
    simp only [List.mem_append, List.mem_map, mem_baseCodes, Table.tuples, Set.mem_union]
    constructor
    · rintro (⟨_, ⟨w, rfl⟩, rfl⟩ | ⟨_, ⟨w, rfl⟩, rfl⟩)
      · exact ⟨_, Or.inl ⟨w, rfl⟩, rfl⟩
      · exact ⟨_, Or.inr ⟨w, rfl⟩, rfl⟩
    · rintro ⟨t, ⟨w, rfl⟩ | ⟨w, rfl⟩, rfl⟩
      · exact Or.inl ⟨_, ⟨w, rfl⟩, rfl⟩
      · exact Or.inr ⟨_, ⟨w, rfl⟩, rfl⟩

theorem mem_eltCodes (l : List ℕ) : l ∈ eltCodes g ↔ ∃ w, enc g w = l := by
  simp only [eltCodes, List.mem_append, List.mem_map, List.mem_flatMap, mem_baseCodes,
    mem_tableCodes]
  constructor
  · rintro (⟨_, ⟨o, rfl⟩, rfl⟩ | ⟨_, ⟨T, rfl⟩, _, htl, rfl⟩)
    · exact ⟨.base o, rfl⟩
    · obtain ⟨t, ht, rfl⟩ := (mem_rowCodes g T).mp htl
      exact ⟨.row T t ht, rfl⟩
  · rintro ⟨o | ⟨T, t, ht⟩, rfl⟩
    · exact Or.inl ⟨_, ⟨o, rfl⟩, rfl⟩
    · exact Or.inr ⟨_, ⟨T, rfl⟩, _, (mem_rowCodes g T).mpr ⟨t, ht, rfl⟩, rfl⟩

theorem readCode_enc (j : Fin 4) (w : Elt (system g)) :
    readCode j (enc g w) = enc g (.base (coord (system g) j w)) := by
  cases w with
  | base o =>
    change (if (j : ℕ) = 3 then [0, encode (baseConst [0])] else enc g (.base o)) = _
    by_cases hj : j = 3
    · subst hj
      rfl
    · rw [ite_eq_right (show ¬ ((j : ℕ) = 3) from fun h => hj (Fin.ext h))]
      simp only [coord, hj, ↓reduceIte]
  | row T t ht =>
    have hd : decodeList ((enc g (.row T t ht)).getI 2) =
        (List.ofFn fun i => oEnc g (t i)).map encode := decodeList_encode _
    have h1 : (enc g (.row T t ht)).getI 1 = encode (tEnc g T) := rfl
    unfold readCode
    rw [hd, h1, List.length_map, List.length_ofFn]
    simp only [show (enc g (.row T t ht)).headI = 1 from rfl, one_ne_zero, ↓reduceIte]
    by_cases hlt : (j : ℕ) < T.arity
    · rw [ite_eq_left hlt, List.getI_eq_getElem _ (by simpa using hlt), List.getElem_map,
        List.getElem_ofFn]
      simp only [coord, hlt, ↓reduceDIte]
      rfl
    · rw [ite_eq_right hlt]
      by_cases hj : j = 3
      · subst hj
        simp only [coord, hlt, ↓reduceDIte, ↓reduceIte]
        rfl
      · rw [ite_eq_right (show ¬ ((j : ℕ) = 3) from fun h => hj (Fin.ext h))]
        simp only [coord, hlt, hj, ↓reduceDIte, ↓reduceIte]
        rfl

theorem graph_iff (j : Fin 4) (a b : Elt (system g)) :
    (enc g a, enc g b) ∈ graphCodes g j ↔ (a, b) ∈ graphRel (system g) j := by
  simp only [graphCodes, List.mem_map, Prod.mk.injEq, graphRel, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨x, -, rfl, h⟩
    rw [readCode_enc] at h
    exact (enc_injective g h).symm
  · intro h
    refine ⟨enc g a, (mem_eltCodes g _).mpr ⟨a, rfl⟩, rfl, ?_⟩
    rw [readCode_enc, ← h]

noncomputable def constEquiv : Const (system g) ≃ Fin (dedupList (constCodes g)).length :=
  listEquiv (cEnc g) (cEnc_injective g) (constCodes g) fun _ => mem_constCodes g

theorem card_const : (dedupList (constCodes g)).length = Nat.card (Const (system g)) := by
  rw [Nat.card_congr (constEquiv g), Nat.card_eq_fintype_card, Fintype.card_fin]

noncomputable def constEnum : Const (system g) ≃ Fin (Nat.card (Const (system g))) :=
  (constEquiv g).trans (finCongr (card_const g))

theorem cEnc_constEnum_symm (k : ℕ) (hk : k < Nat.card (Const (system g))) :
    cEnc g ((constEnum g).symm ⟨k, hk⟩) =
      (dedupList (constCodes g)).getI k := by
  have hk' : k < (dedupList (constCodes g)).length := (card_const g).symm ▸ hk
  have h := enc_listEquiv_symm (cEnc g) (cEnc_injective g) (constCodes g)
    (fun _ => mem_constCodes g) ⟨k, hk'⟩
  rw [List.getI_eq_getElem _ hk']
  exact h

theorem enc_base_const (κ : Const (system g)) :
    enc g (.base (.const κ)) = [0, encode (baseConst (cEnc g κ))] := rfl

theorem chain_iff (a b : Elt (system g)) :
    (enc g a, enc g b) ∈ chainCodes g ↔ (a, b) ∈ chainRel (system g) (constEnum g) := by
  simp only [chainCodes, chainOf, List.mem_map, List.mem_range, Prod.mk.injEq, chainRel,
    Set.mem_ofPred_eq]
  constructor
  · rintro ⟨i, hi, ha, hb⟩
    have hc := card_const g
    have hi1 : i + 1 < Nat.card (Const (system g)) := by omega
    refine ⟨i, hi1, ?_⟩
    constructor
    · apply enc_injective g
      rw [← ha, enc_base_const, cEnc_constEnum_symm]
    · apply enc_injective g
      rw [← hb, enc_base_const, cEnc_constEnum_symm]
  · rintro ⟨i, hi, rfl, rfl⟩
    have hc := card_const g
    refine ⟨i, by omega, ?_, ?_⟩
    · rw [enc_base_const, cEnc_constEnum_symm]
    · rw [enc_base_const, cEnc_constEnum_symm]

theorem hasGadgetCode_structCode_iff (Q : Model.{u}) (orac : Bool) :
    Statements.HasGadgetCode Q orac (structCode g) ↔
      HasGadget Q orac (B (system g) (constEnum g)) :=
  hasGadgetCode_binaryCode_iff (B (system g) (constEnum g)) (enc g) (enc_injective g)
    (eltCodes g) (mem_eltCodes g) _ _ _ _ _ (chain_iff g) (graph_iff g 0) (graph_iff g 1)
    (graph_iff g 2) (graph_iff g 3) Q orac

theorem structCode_isBinaryFive : (structCode g).IsBinaryFive :=
  binaryCode_isBinaryFive _ _ _ _ _ _

end GameData

end B0127
