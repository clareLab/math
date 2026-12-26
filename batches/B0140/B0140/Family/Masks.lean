module

public import B0140.Family.Dense
public import Mathlib.Combinatorics.Colex

@[expose] public section

namespace B0140

open B0047

def bitSet (n m : ℕ) : Finset (Fin n) := Finset.univ.filter fun x => m.testBit x.val

def finsetMask {n : ℕ} (E : Finset (Fin n)) : ℕ := ∑ x ∈ E, 2 ^ x.val

def bitValue (a i : ℕ) : ℕ := Nat.land 1 (Nat.shiftRight a i)

def bitCount (n a : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun i c => Nat.add c (bitValue a i)) n

theorem bitValue_eq (a i : ℕ) : bitValue a i = if a.testBit i then 1 else 0 := by
  have h : bitValue a i = (a >>> i) % 2 := Nat.one_and_eq_mod_two _
  rw [h, Nat.testBit, Nat.one_and_eq_mod_two]
  rcases Nat.mod_two_eq_zero_or_one (a >>> i) with h0 | h0 <;> simp [h0]

theorem bitCount_succ (n a : ℕ) :
    bitCount (n + 1) a = bitCount n a + if a.testBit n then 1 else 0 := by
  rw [← bitValue_eq]
  rfl

theorem bitCount_le (n a : ℕ) : bitCount n a ≤ n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [bitCount_succ]
    split_ifs <;> omega

theorem mem_bitSet {n m : ℕ} {x : Fin n} : x ∈ bitSet n m ↔ m.testBit x.val = true := by
  simp [bitSet]

theorem testBit_finsetMask {n : ℕ} (E : Finset (Fin n)) (i : ℕ) :
    (finsetMask E).testBit i = true ↔ ∃ x ∈ E, x.val = i := by
  have hs : finsetMask E = ∑ j ∈ E.map Fin.valEmbedding, 2 ^ j := by
    simp only [finsetMask, Finset.sum_map, Fin.valEmbedding_apply]
  have h := congrArg (i ∈ ·) (Finset.toFinset_bitIndices_sum_two_pow (E.map Fin.valEmbedding))
  simp only [List.mem_toFinset, Nat.mem_bitIndices, Finset.mem_map, Fin.valEmbedding_apply,
    eq_iff_iff] at h
  rw [hs]
  exact h

theorem bitSet_finsetMask {n : ℕ} (E : Finset (Fin n)) : bitSet n (finsetMask E) = E := by
  ext x
  rw [mem_bitSet, testBit_finsetMask]
  exact ⟨fun ⟨y, hy, h⟩ => by rwa [← Fin.ext h], fun hx => ⟨x, hx, rfl⟩⟩

theorem finsetMask_lt {n : ℕ} (E : Finset (Fin n)) : finsetMask E < 2 ^ n := by
  refine Nat.lt_pow_two_of_testBit _ fun i hi => ?_
  by_contra hb
  obtain ⟨x, -, rfl⟩ := (testBit_finsetMask E i).mp (by simpa using hb)
  exact absurd x.isLt (by omega)

theorem bitCount_eq (n a : ℕ) :
    bitCount n a = ((Finset.range n).filter fun i => a.testBit i = true).card := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [bitCount_succ, ih, Finset.range_add_one, Finset.filter_insert]
    by_cases h : a.testBit n = true
    · rw [ite_eq_left h, ite_eq_left h, Finset.card_insert_of_notMem (by simp)]
    · rw [ite_eq_right h, ite_eq_right h, add_zero]

theorem card_bitSet (n m : ℕ) : (bitSet n m).card = bitCount n m := by
  rw [bitCount_eq, ← Finset.card_map Fin.valEmbedding]
  congr 1
  ext i
  simp only [bitSet, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    Fin.valEmbedding_apply, Finset.mem_range]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x.isLt, hx⟩
  · rintro ⟨hi, hb⟩
    exact ⟨⟨i, hi⟩, hb, rfl⟩

theorem bitSet_land (n a b : ℕ) : bitSet n a ∩ bitSet n b = bitSet n (a &&& b) := by
  ext x
  simp only [Finset.mem_inter, mem_bitSet, Nat.testBit_and, Bool.and_eq_true]

theorem card_inter_bitSet {n : ℕ} (m : ℕ) (T : Finset (Fin n)) :
    (bitSet n m ∩ T).card = bitCount n (m &&& finsetMask T) := by
  conv_lhs => rw [← bitSet_finsetMask T]
  rw [bitSet_land, card_bitSet]

theorem bitSet_or_two_pow (n m : ℕ) (c : Fin n) :
    bitSet n (m ||| 2 ^ c.val) = insert c (bitSet n m) := by
  ext x
  rw [Finset.mem_insert, mem_bitSet, mem_bitSet, Nat.testBit_or, Bool.or_eq_true,
    Nat.testBit_two_pow, decide_eq_true_iff, Fin.ext_iff]
  constructor
  · rintro (h | h)
    · exact Or.inr h
    · exact Or.inl h.symm
  · rintro (h | h)
    · exact Or.inr h.symm
    · exact Or.inl h

theorem bitSet_xor_two_pow {n m : ℕ} {x : Fin n} (hx : x ∈ bitSet n m) :
    bitSet n (m ^^^ 2 ^ x.val) = (bitSet n m).erase x := by
  rw [mem_bitSet] at hx
  ext y
  rw [Finset.mem_erase, mem_bitSet, mem_bitSet, Nat.testBit_xor, Nat.testBit_two_pow]
  by_cases hy : y = x
  · subst hy
    simp [hx]
  · have hne : x.val ≠ y.val := fun h => hy (Fin.ext h.symm)
    simp [hy, hne]

theorem bitSet_compl (n t : ℕ) : (bitSet n t)ᶜ = bitSet n (t ^^^ (2 ^ n - 1)) := by
  ext y
  rw [Finset.mem_compl, mem_bitSet, mem_bitSet, Nat.testBit_xor, Nat.testBit_two_pow_sub_one,
    decide_eq_true y.isLt]
  cases t.testBit y.val <;> simp

section PivotStar

variable {L : Type} [Fintype L] [DecidableEq L]

omit [Fintype L] in
theorem sum_pivotStar (c : ℕ) (M : Finset L) (h : L) (T : Finset L) :
    (∑ x ∈ T, if x = h then c else if x ∈ M then 1 else 0) =
      (if h ∈ T then c else 0) + (T ∩ M.erase h).card := by
  have e : ∀ x, (if x = h then c else if x ∈ M then 1 else 0) =
      (if x = h then c else 0) + if x ∈ M.erase h then 1 else 0 := by
    intro x
    by_cases hx : x = h <;> simp [hx]
  rw [Finset.sum_congr rfl fun x _ => e x, Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.sum_boole, Finset.filter_mem_eq_inter, Nat.cast_id]

theorem starCutNat_pivotStar (c : ℕ) (M : Finset L) (h : L) (T : Finset L) :
    starCutNat (fun x => if x = h then c else if x ∈ M then 1 else 0) T =
      min ((if h ∈ T then c else 0) + (T ∩ M.erase h).card)
        ((if h ∈ Tᶜ then c else 0) + (Tᶜ ∩ M.erase h).card) := by
  simp only [starCutNat, sum_pivotStar]

end PivotStar

def starValue (n c m t h : ℕ) : ℕ :=
  min ((if t.testBit h then c else 0) + bitCount n (t &&& (m ^^^ 2 ^ h)))
    ((if t.testBit h then 0 else c) + bitCount n ((t ^^^ (2 ^ n - 1)) &&& (m ^^^ 2 ^ h)))

theorem starCutNat_pivotStar_bitSet {n c m t : ℕ} {h : Fin n} (hh : h ∈ bitSet n m) :
    starCutNat (fun x => if x = h then c else if x ∈ bitSet n m then 1 else 0) (bitSet n t) =
      starValue n c m t h.val := by
  rw [starCutNat_pivotStar]
  simp only [Finset.mem_compl, mem_bitSet]
  rw [← bitSet_xor_two_pow hh, bitSet_compl, bitSet_land, bitSet_land, card_bitSet, card_bitSet,
    starValue]
  by_cases ht : t.testBit h.val = true <;> simp [ht]

def maskEval (l : List (ℕ × ℕ)) (g : ℕ → ℕ) : ℤ := (l.map fun e => (e.1 : ℤ) * (g e.2 : ℤ)).sum

def termMasks {n : ℕ} (l : List (ℕ × Finset (Fin n))) : List (ℕ × ℕ) :=
  l.map fun e => (e.1, finsetMask e.2)

theorem evalTermsInt_eq_maskEval {n : ℕ} (f : Finset (Fin n) → ℕ) (g : ℕ → ℕ)
    (hfg : ∀ X, f X = g (finsetMask X)) (l : List (ℕ × Finset (Fin n))) :
    evalTermsInt (fun X => (f X : ℤ)) l = maskEval (termMasks l) g := by
  simp [evalTermsInt, maskEval, termMasks, Function.comp_def, hfg]

theorem familyFInt_eq_maskEval {k : ℕ} (f : Finset (Label k) → ℕ) (g : ℕ → ℕ)
    (hfg : ∀ X, f X = g (finsetMask X)) :
    familyFInt k (fun X => (f X : ℤ)) =
      maskEval (termMasks (familyLeft k)) g - maskEval (termMasks (familyRight k)) g := by
  rw [familyFInt, evalTermsInt_eq_maskEval f g hfg, evalTermsInt_eq_maskEval f g hfg]

def maskSum (n q : ℕ) (f : ℕ → ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun i c => Nat.add c (Nat.mul (bitValue q i) (f i))) n

theorem maskSum_succ (n q : ℕ) (f : ℕ → ℕ) :
    maskSum (n + 1) q f = maskSum n q f + bitValue q n * f n := rfl

theorem maskSum_const_zero (n q : ℕ) : maskSum n q (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [maskSum_succ, ih, mul_zero, add_zero]

theorem maskSum_add_mul (n q b : ℕ) (f g : ℕ → ℕ) :
    maskSum n q (fun x => f x + b * g x) = maskSum n q f + b * maskSum n q g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [maskSum_succ, maskSum_succ, maskSum_succ, ih]
    ring

theorem maskSum_bitValue (n q t : ℕ) : maskSum n q (bitValue t) = bitCount n (t &&& q) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [maskSum_succ, bitCount_succ, ih, bitValue_eq, bitValue_eq, Nat.testBit_and]
    cases t.testBit n <;> cases q.testBit n <;> simp

def incidence (l : List ℕ) (x : ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun t _ c => Nat.add (bitValue t x) (Nat.mul 256 c)) l

def countDigits (n q : ℕ) : List ℕ → ℕ
  | [] => 0
  | t :: l => bitCount n (t &&& q) + 256 * countDigits n q l

theorem maskSum_incidence (n q : ℕ) (l : List ℕ) :
    maskSum n q (incidence l) = countDigits n q l := by
  induction l with
  | nil => exact maskSum_const_zero n q
  | cons t l ih =>
    change maskSum n q (fun x => bitValue t x + 256 * incidence l x) = _
    rw [maskSum_add_mul, maskSum_bitValue, ih, countDigits]

def starTerms (c h : ℕ) (l : List (ℕ × ℕ)) : ℕ → ℕ → ℕ :=
  List.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun _ _ => 0)
    (fun e _ r a b => Nat.add (Nat.mul e.1 (min (Nat.add (Nat.mul c (bitValue e.2 h)) (a % 256))
      (Nat.add (Nat.mul c (1 - bitValue e.2 h)) (b % 256)))) (r (a / 256) (b / 256))) l

theorem starTerms_cons (c h : ℕ) (e : ℕ × ℕ) (l : List (ℕ × ℕ)) (a b : ℕ) :
    starTerms c h (e :: l) a b = e.1 * min (c * bitValue e.2 h + a % 256)
      (c * (1 - bitValue e.2 h) + b % 256) + starTerms c h l (a / 256) (b / 256) := rfl

theorem digit_mod {a r : ℕ} (ha : a < 256) : (a + 256 * r) % 256 = a := by omega

theorem digit_div {a r : ℕ} (ha : a < 256) : (a + 256 * r) / 256 = r := by omega

theorem starTerms_eq (n c q h : ℕ) (hn : n < 256) (l : List (ℕ × ℕ)) :
    (starTerms c h l (countDigits n (q ^^^ 2 ^ h) (l.map Prod.snd))
      (countDigits n (q ^^^ 2 ^ h) (l.map fun e => e.2 ^^^ (2 ^ n - 1))) : ℤ) =
      maskEval l fun t => starValue n c q t h := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    have hA := bitCount_le n (e.2 &&& (q ^^^ 2 ^ h))
    have hB := bitCount_le n ((e.2 ^^^ (2 ^ n - 1)) &&& (q ^^^ 2 ^ h))
    simp only [List.map_cons, countDigits]
    rw [starTerms_cons, digit_mod (by omega), digit_mod (by omega), digit_div (by omega),
      digit_div (by omega)]
    have hv : min (c * bitValue e.2 h + bitCount n (e.2 &&& (q ^^^ 2 ^ h)))
        (c * (1 - bitValue e.2 h) + bitCount n ((e.2 ^^^ (2 ^ n - 1)) &&& (q ^^^ 2 ^ h))) =
        starValue n c q e.2 h := by
      rw [starValue, bitValue_eq]
      split_ifs <;> simp
    rw [hv]
    simp only [maskEval, List.map_cons, List.sum_cons] at ih ⊢
    push_cast
    rw [ih]

def starCheck (n c q h : ℕ) (L R : List (ℕ × ℕ)) : Bool :=
  q.testBit h && decide (h < n) &&
    decide (starTerms c h L (maskSum n (q ^^^ 2 ^ h) (incidence (L.map Prod.snd)))
        (maskSum n (q ^^^ 2 ^ h) (incidence (L.map fun e => e.2 ^^^ (2 ^ n - 1)))) =
      starTerms c h R (maskSum n (q ^^^ 2 ^ h) (incidence (R.map Prod.snd)))
        (maskSum n (q ^^^ 2 ^ h) (incidence (R.map fun e => e.2 ^^^ (2 ^ n - 1)))))

theorem exists_star_of_starCheck {k c q h : ℕ} (hk : k + 7 < 256)
    (hz : starCheck (k + 7) c q h (termMasks (familyLeft k)) (termMasks (familyRight k)) = true) :
    ∃ x ∈ bitSet (k + 7) q, familyFInt k (fun X => (starCutNat
      (fun y => if y = x then c else if y ∈ bitSet (k + 7) q then 1 else 0) X : ℤ)) = 0 := by
  simp only [starCheck, Bool.and_eq_true, decide_eq_true_eq] at hz
  obtain ⟨⟨hb, hlt⟩, heq⟩ := hz
  simp only [maskSum_incidence] at heq
  have h1 := congrArg (fun z : ℕ => (z : ℤ)) heq
  simp only [starTerms_eq _ _ _ _ hk] at h1
  have hh : (⟨h, hlt⟩ : Fin (k + 7)) ∈ bitSet (k + 7) q := mem_bitSet.mpr hb
  refine ⟨⟨h, hlt⟩, hh, ?_⟩
  rw [familyFInt_eq_maskEval _ (fun t => starValue (k + 7) c q t h), h1, sub_self]
  intro X
  have hX := starCutNat_pivotStar_bitSet (c := c) (t := finsetMask X) hh
  rwa [bitSet_finsetMask] at hX

def tailSet (k : ℕ) : Finset (Label k) := Finset.univ.filter fun x => 7 ≤ x.val

theorem tailCount_bitSet (k m : ℕ) :
    tailCount (bitSet (k + 7) m) = bitCount (k + 7) (m &&& finsetMask (tailSet k)) := by
  rw [← card_inter_bitSet, tailCount]
  congr 1
  ext x
  simp [tailSet]

end B0140
