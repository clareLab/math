module

public import B0128.Group.AlternatingList
public import Mathlib.GroupTheory.FreeGroup.Basic

@[expose] public section

namespace B0128

open B0082

open scoped Polynomial
open Matrix

abbrev NonzeroPair (F : Type*) [Field F] : Type _ := {x : F × F // x.1 ≠ 0 ∧ x.2 ≠ 0}

variable {F : Type*} [Field F] [DecidableEq F] (h : ℕ)

def headLetters : NonzeroPair F × Bool → List (Bool × F)
  | (x, true) => [(false, x.1.2), (true, x.1.1 ^ h)]
  | (x, false) => [(true, x.1.1 ^ h), (false, x.1.2)]

def tailLetters : NonzeroPair F × Bool → List (Bool × F)
  | (x, true) => [(false, -x.1.2), (true, (-x.1.1) ^ h)]
  | (x, false) => [(true, (-x.1.1) ^ h), (false, -x.1.2)]

def letters (y : NonzeroPair F × Bool) : List (Bool × F) :=
  headLetters h y ++ tailLetters h y

def junctionLetters : NonzeroPair F × Bool → NonzeroPair F × Bool → List (Bool × F)
  | (x, true), (x', false) =>
    if x'.1.1 = x.1.1 then [(false, 0), (true, 0), (true, 0), (false, x'.1.2 - x.1.2)]
    else [(false, -x.1.2), (true, 0), (true, (-x.1.1) ^ h + x'.1.1 ^ h), (false, x'.1.2)]
  | (x, false), (x', true) =>
    if x'.1.2 = x.1.2 then [(true, 0), (false, 0), (false, 0), (true, (-x.1.1) ^ h + x'.1.1 ^ h)]
    else [(true, (-x.1.1) ^ h), (false, 0), (false, -x.1.2 + x'.1.2), (true, x'.1.1 ^ h)]
  | (x, true), (x', true) => tailLetters h (x, true) ++ headLetters h (x', true)
  | (x, false), (x', false) => tailLetters h (x, false) ++ headLetters h (x', false)

def mergedFrom : NonzeroPair F × Bool → List (NonzeroPair F × Bool) → List (Bool × F)
  | y, [] => tailLetters h y
  | y, y' :: rest => junctionLetters h y y' ++ mergedFrom y' rest

def mergedLetters : List (NonzeroPair F × Bool) → List (Bool × F)
  | [] => []
  | y :: rest => headLetters h y ++ mergedFrom h y rest

theorem factorRow_ne_factorCol (τ : Bool) : factorRow τ ≠ factorCol τ := by
  cases τ <;> decide

omit [DecidableEq F] in
theorem factor_mul_factor (τ : Bool) (c c' : F) : factor τ c * factor τ c' = factor τ (c + c') := by
  unfold factor
  rw [transvection_mul_transvection_same _ _ (factorRow_ne_factorCol τ), map_add, add_mul]

variable {h}

theorem letterProduct_junction (hfrob : ∀ a b : F, (a + b) ^ h = a ^ h + b ^ h) (hh : 0 < h)
    (y y' : NonzeroPair F × Bool) :
    letterProduct (junctionLetters h y y') =
      letterProduct (tailLetters h y ++ headLetters h y') := by
  obtain ⟨x, ε⟩ := y
  obtain ⟨x', ε'⟩ := y'
  have hneg : ∀ c : F, (-c) ^ h + c ^ h = 0 := fun c => by
    rw [← hfrob, neg_add_cancel, zero_pow hh.ne']
  cases ε <;> cases ε'
  · rfl
  · simp only [junctionLetters, tailLetters, headLetters]
    split_ifs with hb
    · simp only [letterProduct, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
        mul_one, factor_zero, one_mul, List.cons_append, List.nil_append]
      rw [hb, ← mul_assoc (factor false _) (factor false _), factor_mul_factor,
        neg_add_cancel, factor_zero, one_mul, factor_mul_factor]
    · simp only [letterProduct, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
        mul_one, factor_zero, one_mul, List.cons_append, List.nil_append]
      rw [← mul_assoc (factor false _) (factor false _), factor_mul_factor]
  · simp only [junctionLetters, tailLetters, headLetters]
    split_ifs with ha
    · simp only [letterProduct, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
        mul_one, factor_zero, one_mul, List.cons_append, List.nil_append]
      rw [ha, ← mul_assoc (factor true _) (factor true _), factor_mul_factor, hneg,
        factor_zero, one_mul, factor_mul_factor]
      congr 1
      ring
    · simp only [letterProduct, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
        mul_one, factor_zero, one_mul, List.cons_append, List.nil_append]
      rw [← mul_assoc (factor true _) (factor true _), factor_mul_factor]
  · rfl

theorem letterProduct_mergedFrom (hfrob : ∀ a b : F, (a + b) ^ h = a ^ h + b ^ h) (hh : 0 < h) :
    ∀ (rest : List (NonzeroPair F × Bool)) (y : NonzeroPair F × Bool),
      letterProduct (mergedFrom h y rest) =
        letterProduct (tailLetters h y) * letterProduct (rest.flatMap (letters h)) := by
  intro rest
  induction rest with
  | nil =>
    intro y
    simp [mergedFrom, letterProduct_nil]
  | cons y' rest ih =>
    intro y
    rw [mergedFrom, letterProduct_append, ih, letterProduct_junction hfrob hh,
      List.flatMap_cons, letterProduct_append, letterProduct_append, letters,
      letterProduct_append]
    simp only [mul_assoc]

theorem letterProduct_mergedLetters (hfrob : ∀ a b : F, (a + b) ^ h = a ^ h + b ^ h)
    (hh : 0 < h) (W : List (NonzeroPair F × Bool)) :
    letterProduct (mergedLetters h W) = letterProduct (W.flatMap (letters h)) := by
  cases W with
  | nil => rfl
  | cons y rest =>
    rw [mergedLetters, letterProduct_append, letterProduct_mergedFrom hfrob hh,
      List.flatMap_cons, letterProduct_append, letters, letterProduct_append, mul_assoc]

theorem letterTypes_headLetters (_hh : 0 < h) (y : NonzeroPair F × Bool) :
    letterTypes (headLetters h y) = [!y.2, y.2] := by
  obtain ⟨⟨⟨a, b⟩, ha, hb⟩, ε⟩ := y
  have ha' : a ^ h ≠ 0 := pow_ne_zero _ ha
  cases ε <;> simp [headLetters, letterTypes, ha', hb]

theorem letterTypes_tailLetters (_hh : 0 < h) (y : NonzeroPair F × Bool) :
    letterTypes (tailLetters h y) = [!y.2, y.2] := by
  obtain ⟨⟨⟨a, b⟩, ha, hb⟩, ε⟩ := y
  have ha' : (-a) ^ h ≠ 0 := pow_ne_zero _ (neg_ne_zero.2 ha)
  cases ε <;> simp [tailLetters, letterTypes, ha', hb]

theorem letterTypes_junction (hfrob : ∀ a b : F, (a + b) ^ h = a ^ h + b ^ h) (_hh : 0 < h)
    (y y' : NonzeroPair F × Bool) (hyy : y.2 ≠ y'.2 → y.1 ≠ y'.1) :
    (letterTypes (junctionLetters h y y')).IsChain (· ≠ ·) ∧
      (letterTypes (junctionLetters h y y')).head? = some (!y.2) ∧
      (letterTypes (junctionLetters h y y')).getLast? = some y'.2 := by
  obtain ⟨⟨⟨a, b⟩, ha, hb⟩, ε⟩ := y
  obtain ⟨⟨⟨a', b'⟩, ha', hb'⟩, ε'⟩ := y'
  have hpa : a ^ h ≠ 0 := pow_ne_zero _ ha
  have hpa' : a' ^ h ≠ 0 := pow_ne_zero _ ha'
  have hna : (-a) ^ h ≠ 0 := pow_ne_zero _ (neg_ne_zero.2 ha)
  have hnb : -b ≠ 0 := neg_ne_zero.2 hb
  cases ε <;> cases ε'
  · simp [junctionLetters, tailLetters, headLetters, letterTypes, hna, hnb, hpa', hb']
  · have hx : (a, b) ≠ (a', b') := fun he => hyy (by simp) (Subtype.ext he)
    simp only [junctionLetters]
    split_ifs with hbb
    · have haa : (-a) ^ h + a' ^ h ≠ 0 := by
        rw [← hfrob]
        refine pow_ne_zero _ fun h0 => hx ?_
        rw [hbb, (neg_add_eq_zero.1 h0).symm]
      simp [letterTypes, haa]
    · have hbb' : -b + b' ≠ 0 := fun h0 => hbb (neg_add_eq_zero.1 h0).symm
      simp [letterTypes, hna, hbb', hpa']
  · have hx : (a, b) ≠ (a', b') := fun he => hyy (by simp) (Subtype.ext he)
    simp only [junctionLetters]
    split_ifs with haa
    · have hbb : b' - b ≠ 0 := fun h0 => hx (by rw [haa, sub_eq_zero.1 h0])
      simp [letterTypes, hbb]
    · have haa' : (-a) ^ h + a' ^ h ≠ 0 := by
        rw [← hfrob]
        exact pow_ne_zero _ fun h0 => haa (neg_add_eq_zero.1 h0).symm
      simp [letterTypes, hnb, haa', hb']
  · simp [junctionLetters, tailLetters, headLetters, letterTypes, hna, hnb, hpa', hb']

theorem letterTypes_mergedFrom (hfrob : ∀ a b : F, (a + b) ^ h = a ^ h + b ^ h) (hh : 0 < h) :
    ∀ (rest : List (NonzeroPair F × Bool)) (y : NonzeroPair F × Bool),
      FreeGroup.IsReduced (y :: rest) →
      (letterTypes (mergedFrom h y rest)).IsChain (· ≠ ·) ∧
        (letterTypes (mergedFrom h y rest)).head? = some (!y.2) := by
  intro rest
  induction rest with
  | nil =>
    intro y _
    rw [mergedFrom, letterTypes_tailLetters hh]
    cases y.2 <;> simp
  | cons y' rest ih =>
    intro y hred
    unfold FreeGroup.IsReduced at hred
    rw [List.isChain_cons_cons] at hred
    obtain ⟨hyy, hred'⟩ := hred
    obtain ⟨ih1, ih2⟩ := ih y' hred'
    have hyy' : y.2 ≠ y'.2 → y.1 ≠ y'.1 := fun hne heq => hne (hyy heq)
    obtain ⟨j1, j2, j3⟩ := letterTypes_junction hfrob hh y y' hyy'
    rw [mergedFrom, letterTypes_append]
    refine ⟨List.isChain_append.2 ⟨j1, ih1, fun u hu w hw => ?_⟩, ?_⟩
    · rw [j3, Option.mem_some_iff] at hu
      rw [ih2, Option.mem_some_iff] at hw
      subst hu
      subst hw
      cases y'.2 <;> simp
    · rw [List.head?_append, j2]
      rfl

theorem letterTypes_mergedLetters (hfrob : ∀ a b : F, (a + b) ^ h = a ^ h + b ^ h) (hh : 0 < h)
    (y : NonzeroPair F × Bool) (rest : List (NonzeroPair F × Bool))
    (hred : FreeGroup.IsReduced (y :: rest)) :
    (letterTypes (mergedLetters h (y :: rest))).IsChain (· ≠ ·) ∧
      0 < (letterTypes (mergedLetters h (y :: rest))).length := by
  obtain ⟨m1, m2⟩ := letterTypes_mergedFrom hfrob hh rest y hred
  rw [mergedLetters, letterTypes_append, letterTypes_headLetters hh]
  refine ⟨List.isChain_append.2 ⟨?_, m1, fun u hu w hw => ?_⟩, by simp⟩
  · cases y.2 <;> simp
  · rw [m2, Option.mem_some_iff] at hw
    simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.mem_some_iff] at hu
    subst hu
    subst hw
    cases y.2 <;> simp

theorem length_mergedFrom :
    ∀ (rest : List (NonzeroPair F × Bool)) (y : NonzeroPair F × Bool),
      (mergedFrom h y rest).length = 4 * rest.length + 2 := by
  intro rest
  induction rest with
  | nil =>
    intro y
    obtain ⟨x, ε⟩ := y
    cases ε <;> rfl
  | cons y' rest ih =>
    intro y
    rw [mergedFrom, List.length_append, ih, List.length_cons]
    obtain ⟨x, ε⟩ := y
    obtain ⟨x', ε'⟩ := y'
    cases ε <;> cases ε' <;> simp only [junctionLetters, tailLetters, headLetters] <;>
      (try split_ifs) <;> simp <;> ring

theorem length_letterTypes_mergedLetters_le (y : NonzeroPair F × Bool)
    (rest : List (NonzeroPair F × Bool)) :
    (letterTypes (mergedLetters h (y :: rest))).length ≤ 4 * (rest.length + 1) := by
  have h1 : (letterTypes (mergedLetters h (y :: rest))).length ≤
      (mergedLetters h (y :: rest)).length := by
    unfold letterTypes
    rw [List.length_map]
    exact List.length_filter_le _ _
  have h2 : (mergedLetters h (y :: rest)).length = 4 * (rest.length + 1) := by
    rw [mergedLetters, List.length_append, length_mergedFrom]
    obtain ⟨x, ε⟩ := y
    cases ε <;> simp [headLetters] <;> ring
  omega

end B0128
