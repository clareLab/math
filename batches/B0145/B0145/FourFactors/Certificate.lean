module

public import B0145.FourFactors.Subspaces
public import B0145.FourFactors.Certificate.Tables

@[expose] public section

namespace B0145.FourFactors

open Statements

theorem bitSmul_add : ∀ (s t : Fin 2) (c : V), bitSmul (s + t) c = bitSmul s c + bitSmul t c := by
  decide

def column (g i : ℕ) : V := decode (field g 4 i)

def columnMap (g : ℕ) : V →+ V where
  toFun v := bitSmul v.1 (column g 0) + bitSmul v.2.1 (column g 1) + bitSmul v.2.2.1 (column g 2) +
    bitSmul v.2.2.2 (column g 3)
  map_zero' := by
    change bitSmul 0 _ + bitSmul 0 _ + bitSmul 0 _ + bitSmul 0 _ = 0
    rw [bitSmul_zero, bitSmul_zero, bitSmul_zero, bitSmul_zero, add_zero, add_zero, add_zero]
  map_add' x y := by
    change bitSmul (x.1 + y.1) _ + bitSmul (x.2.1 + y.2.1) _ + bitSmul (x.2.2.1 + y.2.2.1) _ +
      bitSmul (x.2.2.2 + y.2.2.2) _ = _
    rw [bitSmul_add, bitSmul_add, bitSmul_add, bitSmul_add]
    abel

def columnApply (g n : ℕ) : ℕ :=
  (if n.testBit 0 then field g 4 0 else 0) ^^^ (if n.testBit 1 then field g 4 1 else 0) ^^^
    (if n.testBit 2 then field g 4 2 else 0) ^^^ (if n.testBit 3 then field g 4 3 else 0)

theorem code_bitSmul : ∀ (t : Fin 2) (c : V), code (bitSmul t c) = if t = 1 then code c else 0 := by
  decide +kernel

theorem testBit_code : ∀ v : V, (code v).testBit 0 = decide (v.1 = 1) ∧
    (code v).testBit 1 = decide (v.2.1 = 1) ∧ (code v).testBit 2 = decide (v.2.2.1 = 1) ∧
    (code v).testBit 3 = decide (v.2.2.2 = 1) := by
  decide +kernel

theorem field_four_lt (w i : ℕ) : field w 4 i < 16 := field_lt w 4 i

theorem code_column (g i : ℕ) : code (column g i) = field g 4 i := code_decode (field_four_lt g i)

theorem code_columnMap (g : ℕ) (v : V) : code (columnMap g v) = columnApply g (code v) := by
  obtain ⟨h0, h1, h2, h3⟩ := testBit_code v
  change code (bitSmul v.1 _ + bitSmul v.2.1 _ + bitSmul v.2.2.1 _ + bitSmul v.2.2.2 _) = _
  rw [code_add, code_add, code_add, code_bitSmul, code_bitSmul, code_bitSmul, code_bitSmul,
    columnApply, h0, h1, h2, h3, code_column, code_column, code_column, code_column]
  simp only [decide_eq_true_eq]

def imageMaskAux (g m : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => imageMaskAux g m n ||| if m.testBit n then 1 <<< columnApply g n else 0

def imageMask (g m : ℕ) : ℕ := imageMaskAux g m 16

theorem testBit_imageMaskAux (g m c n : ℕ) :
    (imageMaskAux g m n).testBit c = true ↔ ∃ x < n, m.testBit x = true ∧ columnApply g x = c := by
  induction n with
  | zero => simp [imageMaskAux]
  | succ n ih =>
    rw [imageMaskAux, Nat.testBit_lor, Bool.or_eq_true, ih]
    constructor
    · rintro (⟨x, hx, h⟩ | h)
      · exact ⟨x, by omega, h⟩
      · cases hb : m.testBit n
        · rw [hb] at h
          simp at h
        · simp only [hb, ↓reduceIte, bitAt, decide_eq_true_eq] at h
          exact ⟨n, by omega, hb, h⟩
    · rintro ⟨x, hx, hb, h⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hx with lt | rfl
      · exact Or.inl ⟨x, lt, hb, h⟩
      · right
        simp only [hb, ↓reduceIte, bitAt, decide_eq_true_eq]
        exact h

theorem mem_map_columnMap (g m : ℕ) {P : AddSubgroup V}
    (hP : ∀ v, v ∈ P ↔ m.testBit (code v) = true) (y : V) :
    y ∈ P.map (columnMap g) ↔ (imageMask g m).testBit (code y) = true := by
  rw [AddSubgroup.mem_map, imageMask, testBit_imageMaskAux]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨code x, code_lt x, (hP x).mp hx, (code_columnMap g x).symm⟩
  · rintro ⟨n, hn, hb, h⟩
    refine ⟨decode n, (hP _).mpr (by rw [code_decode hn]; exact hb), code_injective ?_⟩
    rw [code_columnMap, code_decode hn, h]

def invertible (g : ℕ) : Bool := allBelow 15 fun x => columnApply g (x + 1) != 0

theorem columnMap_injective {g : ℕ} (h : invertible g = true) :
    Function.Injective (columnMap g) := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  by_contra ne
  have c0 : code v ≠ 0 := code_ne_zero ne
  have := allBelow_iff.mp h (code v - 1) (by have := code_lt v; omega)
  rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero c0), ← code_columnMap, hv] at this
  exact absurd this (by decide)

noncomputable def columnEquiv (g : ℕ) (h : invertible g = true) : V ≃+ V :=
  AddEquiv.ofBijective (columnMap g)
    ⟨columnMap_injective h, Finite.surjective_of_injective (columnMap_injective h)⟩

theorem mem_map_columnEquiv {g : ℕ} (h : invertible g = true) (m : ℕ) {P : AddSubgroup V}
    (hP : ∀ v, v ∈ P ↔ m.testBit (code v) = true) (y : V) :
    y ∈ P.map (columnEquiv g h).toAddMonoidHom ↔ (imageMask g m).testBit (code y) = true :=
  mem_map_columnMap g m hP y

def repCount : ℕ → ℕ
  | 0 => 1
  | 1 => 2
  | 2 => 5
  | 3 => 18
  | 4 => 73
  | 5 => 311
  | 6 => 1447
  | 7 => 6924
  | _ => 0

def repWord (k r : ℕ) : ℕ := field ((representativeTable k).getD (r / 256) 0) 64 (r % 256)

def repEntry (k r t : ℕ) : ℕ := field (repWord k r) 6 t

def wordSet (k w : ℕ) : Finset (Fin 50) :=
  Finset.univ.image fun t : Fin k => ⟨field w 6 t % 50, Nat.mod_lt _ (by norm_num)⟩

def rep (k r : ℕ) : Finset (Fin 50) := wordSet k (repWord k r)

def repValid (k r : ℕ) : Bool := allBelow k (fun t => decide (repEntry k r t < 50)) &&
  allBelow (k - 1) fun t => decide (repEntry k r t < repEntry k r (t + 1))

theorem mem_rep {k r : ℕ} {j : Fin 50} :
    j ∈ rep k r ↔
      ∃ t : Fin k, (⟨repEntry k r t % 50, Nat.mod_lt _ (by norm_num)⟩ : Fin 50) = j := by
  simp only [rep, wordSet, Finset.mem_image, Finset.mem_univ, true_and]
  rfl

theorem rep_entry {k r : ℕ} (h : repValid k r = true) {t : ℕ} (ht : t < k) :
    repEntry k r t % 50 = repEntry k r t := by
  rw [repValid, Bool.and_eq_true] at h
  exact Nat.mod_eq_of_lt (of_decide_eq_true (allBelow_iff.mp h.1 t ht))

theorem rep_strict {k r : ℕ} (h : repValid k r = true) {t t' : ℕ} (lt : t < t') (ht : t' < k) :
    repEntry k r t < repEntry k r t' := by
  rw [repValid, Bool.and_eq_true] at h
  induction t' with
  | zero => omega
  | succ t' ih =>
    have step := of_decide_eq_true (allBelow_iff.mp h.2 t' (by omega))
    rcases Nat.lt_succ_iff_lt_or_eq.mp lt with lt' | rfl
    · exact (ih lt' (by omega)).trans step
    · exact step

theorem card_rep {k r : ℕ} (h : repValid k r = true) : (rep k r).card = k := by
  rw [rep, wordSet, Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fin]
  intro t t' e
  have e' : repEntry k r t % 50 = repEntry k r t' % 50 := congrArg Fin.val e
  rw [rep_entry h t.isLt, rep_entry h t'.isLt] at e'
  rcases lt_trichotomy t t' with lt | eq | gt
  · exact absurd e' (rep_strict h lt t'.isLt).ne
  · exact eq
  · exact absurd e' (rep_strict h gt t.isLt).ne'

def coverEntry (k x p : ℕ) : ℕ :=
  field ((coverTable k).getD (x / 64) 0) 29 ((x % 64) * (51 - k) + p)

def inRep (k r s : ℕ) : Bool := anyBelow k fun t => repEntry k r t == s

def mapsInto (g m k r : ℕ) : Bool :=
  anyBelow k fun t => imageMask g m == maskOf (repEntry k r t)

def entryValid (k x s e : ℕ) : Bool :=
  decide (e % 8192 < repCount k) && invertible (e >>> 13) &&
    mapsInto (e >>> 13) (maskOf s) k (e % 8192) &&
      allBelow (k - 1) fun t => mapsInto (e >>> 13) (maskOf (repEntry (k - 1) x t)) k (e % 8192)

def coverCheck (k x : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | n + 1, s, p =>
    if inRep (k - 1) x s then coverCheck k x n (s + 1) p
    else entryValid k x s (coverEntry k x p) && coverCheck k x n (s + 1) (p + 1)

def coverValid (k x : ℕ) : Bool := coverCheck k x 50 0 0

theorem coverCheck_sound {k x : ℕ} : ∀ n s p, coverCheck k x n s p = true → ∀ s', s ≤ s' →
    s' < s + n → inRep (k - 1) x s' = false → ∃ e, entryValid k x s' e = true := by
  intro n
  induction n with
  | zero => intro s p _ s' h1 h2; omega
  | succ n ih =>
    intro s p h s' h1 h2 hs'
    rw [coverCheck] at h
    split at h
    · next hin =>
      rcases Nat.eq_or_lt_of_le h1 with rfl | lt
      · rw [hs'] at hin; exact absurd hin (by simp)
      · exact ih _ _ h s' lt (by omega) hs'
    · rw [Bool.and_eq_true] at h
      rcases Nat.eq_or_lt_of_le h1 with rfl | lt
      · exact ⟨_, h.1⟩
      · exact ih _ _ h.2 s' lt (by omega) hs'

theorem coverValid_sound {k x : ℕ} (h : coverValid (k + 1) x = true) {s : ℕ} (hs : s < 50)
    (hn : inRep k x s = false) : ∃ e, entryValid (k + 1) x s e = true :=
  coverCheck_sound 50 0 0 h s (Nat.zero_le s) (by omega) (by simpa using hn)

theorem map_sub_eq {g : ℕ} (h : invertible g = true) {j : Fin 50} {j' : ℕ} (hj' : j' < 50)
    (e : imageMask g (maskOf j) = maskOf j') :
    (sub j).map (columnEquiv g h).toAddMonoidHom = sub ⟨j', hj'⟩ := by
  ext y
  rw [mem_map_columnEquiv h (maskOf j) (fun v => mem_sub) y, e]
  rfl

theorem act_mem_of_mapsInto {g : ℕ} (h : invertible g = true) {k r : ℕ}
    (hr : repValid k r = true) {j : Fin 50} (hm : mapsInto g (maskOf j) k r = true) :
    act (columnEquiv g h) j ∈ rep k r := by
  obtain ⟨t, ht, e⟩ := anyBelow_iff.mp hm
  rw [beq_iff_eq] at e
  have lt : repEntry k r t < 50 := by rw [← rep_entry hr ht]; exact Nat.mod_lt _ (by norm_num)
  rw [act_eq (map_sub_eq h lt e), mem_rep]
  exact ⟨⟨t, ht⟩, Fin.ext (rep_entry hr ht)⟩

theorem entry_sound {k x s e : ℕ} (hx : repValid k x = true)
    (hr : repValid (k + 1) (e % 8192) = true) (hs : s < 50) (h : entryValid (k + 1) x s e = true)
    (hns : (⟨s, hs⟩ : Fin 50) ∉ rep k x) :
    ∃ A : V ≃+ V, (insert ⟨s, hs⟩ (rep k x)).image (act A) = rep (k + 1) (e % 8192) := by
  simp only [entryValid, Bool.and_eq_true, Nat.add_sub_cancel] at h
  obtain ⟨⟨⟨_, hinv⟩, hsm⟩, hall⟩ := h
  refine ⟨columnEquiv _ hinv, Finset.eq_of_subset_of_card_le ?_ ?_⟩
  · intro j hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact act_mem_of_mapsInto hinv hr hsm
    · obtain ⟨⟨t, ht⟩, rfl⟩ := mem_rep.mp hi
      refine act_mem_of_mapsInto hinv hr ?_
      have := allBelow_iff.mp hall t ht
      rwa [show repEntry k x t = repEntry k x t % 50 from (rep_entry hx ht).symm] at this
  · rw [card_rep hr, Finset.card_image_of_injective _ (act_injective _),
      Finset.card_insert_of_notMem hns, card_rep hx]

def cochainWord (k r : ℕ) : ℕ := field ((cochainTable k).getD (r / 256) 0) 64 (r % 256)

def cochain (w : ℕ) (v : V) : V := decode (field w 4 (code v))

def defectCode (w a b : ℕ) : ℕ :=
  (a &&& b) ^^^ field w 4 (a ^^^ b) ^^^ field w 4 a ^^^ field w 4 b

def pairsValid (w m : ℕ) : Bool :=
  allBelow 16 fun a => !m.testBit a || allBelow a fun b => !m.testBit b ||
    m.testBit (defectCode w a b)

def chartValid (w k r : ℕ) : Bool :=
  field w 4 0 == 0 && allBelow k fun t => pairsValid w (maskOf (repEntry k r t))

theorem code_cochain (w : ℕ) (v : V) : code (cochain w v) = field w 4 (code v) :=
  code_decode (field_four_lt w _)

theorem code_defect (w : ℕ) (u v : V) :
    code (defect (cochain w) u v) = defectCode w (code u) (code v) := by
  simp only [defect, code_add, code_carry, code_cochain, defectCode]

theorem compatible_of_pairsValid {w : ℕ} (zero : cochain w 0 = 0) {j : Fin 50}
    (h : pairsValid w (maskOf j) = true) : Compatible (cochain w) (sub j) := by
  have key : ∀ u ∈ sub j, ∀ v ∈ sub j, code v < code u → defect (cochain w) u v ∈ sub j := by
    intro u hu v hv lt
    have h1 := allBelow_iff.mp h (code u) (code_lt u)
    rw [mem_sub.mp hu, Bool.not_true, Bool.false_or] at h1
    have h2 := allBelow_iff.mp h1 (code v) lt
    rw [mem_sub.mp hv, Bool.not_true, Bool.false_or] at h2
    rw [mem_sub, code_defect]
    exact h2
  intro u hu v hv
  rcases lt_trichotomy (code u) (code v) with lt | eq | gt
  · rw [defect_comm]; exact key v hv u hu lt
  · rw [code_injective eq, defect_self _ zero]; exact hv
  · exact key u hu v hv gt

theorem chart_sound {w k r : ℕ} (hr : repValid k r = true) (h : chartValid w k r = true) :
    cochain w 0 = 0 ∧ ∀ j ∈ rep k r, Compatible (cochain w) (sub j) := by
  rw [chartValid, Bool.and_eq_true, beq_iff_eq] at h
  have zero : cochain w 0 = 0 := by
    change decode (field w 4 0) = 0
    rw [h.1]
    rfl
  refine ⟨zero, fun j hj => ?_⟩
  obtain ⟨⟨t, ht⟩, rfl⟩ := mem_rep.mp hj
  apply compatible_of_pairsValid zero
  have := allBelow_iff.mp h.2 t ht
  rwa [show repEntry k r t = repEntry k r t % 50 from (rep_entry hr ht).symm] at this

def fanoWord : ℕ := concatBits 6 [7, 14, 24, 25, 27, 28, 30]

def hyperplaneWord : ℕ := concatBits 6 [7, 14, 24, 25, 31, 32, 34]

def normalFormValid (g m : ℕ) : Bool :=
  (imageMask g m &&& 0xff00 == 0) || (imageMask g m).testBit 8

def sevenValid (r : ℕ) : Bool :=
  match field (cochainWord 7 r) 4 0 with
  | 0 => chartValid (cochainWord 7 r) 7 r
  | 1 => invertible ((cochainWord 7 r >>> 4) % 65536) && allBelow 7 fun t =>
      normalFormValid ((cochainWord 7 r >>> 4) % 65536) (maskOf (repEntry 7 r t))
  | 2 => repWord 7 r == fanoWord
  | 3 => repWord 7 r == hyperplaneWord
  | _ => false

theorem low_half : ∀ v : V, (0xff00 : ℕ).testBit (code v) = false →
    (maskOf 7).testBit (code v) = true := by
  decide +kernel

theorem normalForm_sound {g : ℕ} (h : invertible g = true) {j : Fin 50}
    (hv : normalFormValid g (maskOf j) = true) :
    (sub j).map (columnEquiv g h).toAddMonoidHom ≤ sub 7 ∨
      e3 ∈ (sub j).map (columnEquiv g h).toAddMonoidHom := by
  rw [normalFormValid, Bool.or_eq_true, beq_iff_eq] at hv
  rcases hv with hv | hv
  · left
    intro y hy
    rw [mem_map_columnEquiv h (maskOf j) (fun v => mem_sub) y] at hy
    apply low_half
    have := congrArg (fun n => n.testBit (code y)) hv
    simp only [Nat.testBit_and, hy, Bool.true_and, Nat.zero_testBit] at this
    exact this
  · right
    rw [mem_map_columnEquiv h (maskOf j) (fun v => mem_sub) e3]
    exact hv

def NormalFormSeven (Y : Finset (Fin 50)) : Prop :=
  ∃ A : V ≃+ V, ∀ j ∈ Y,
    (sub j).map A.toAddMonoidHom ≤ sub 7 ∨ e3 ∈ (sub j).map A.toAddMonoidHom

def Chartable (Y : Finset (Fin 50)) : Prop :=
  ∃ α : V → V, α 0 = 0 ∧ ∀ j ∈ Y, Compatible α (sub j)

theorem seven_sound {r : ℕ} (hr : repValid 7 r = true) (h : sevenValid r = true) :
    Chartable (rep 7 r) ∨ NormalFormSeven (rep 7 r) ∨ rep 7 r = wordSet 7 fanoWord ∨
      rep 7 r = wordSet 7 hyperplaneWord := by
  unfold sevenValid at h
  split at h
  · exact Or.inl ⟨_, chart_sound hr h⟩
  · rw [Bool.and_eq_true] at h
    obtain ⟨hinv, hall⟩ := h
    refine Or.inr (Or.inl ⟨columnEquiv _ hinv, fun j hj => ?_⟩)
    obtain ⟨⟨t, ht⟩, rfl⟩ := mem_rep.mp hj
    apply normalForm_sound hinv
    have := allBelow_iff.mp hall t ht
    rwa [show repEntry 7 r t = repEntry 7 r t % 50 from (rep_entry hr ht).symm] at this
  · rw [beq_iff_eq] at h
    exact Or.inr (Or.inr (Or.inl (by rw [rep, h])))
  · rw [beq_iff_eq] at h
    exact Or.inr (Or.inr (Or.inr (by rw [rep, h])))
  · exact absurd h (by simp)

end B0145.FourFactors
