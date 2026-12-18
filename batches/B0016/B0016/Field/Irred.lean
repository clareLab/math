module

public import B0016.Defs.Field
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.FieldTheory.PrimitiveElement
public import Mathlib.RingTheory.AdjoinRoot

@[expose] public section

namespace B0016

open Polynomial

def bitZ (b : Bool) : ZMod 2 := if b then 1 else 0

noncomputable def listPoly (l : List Bool) : (ZMod 2)[X] :=
  l.foldr (fun b q => C (bitZ b) + X * q) 0

noncomputable def modPoly (d : ℕ) : (ZMod 2)[X] := listPoly (modulus d)

theorem bitZ_false : bitZ false = 0 := rfl

theorem bitZ_true : bitZ true = 1 := rfl

theorem bitZ_xor (a b : Bool) : bitZ (a ^^ b) = bitZ a + bitZ b := by
  cases a <;> cases b <;> decide

theorem bitZ_and (a b : Bool) : bitZ (a && b) = bitZ a * bitZ b := by
  cases a <;> cases b <;> decide

theorem bitZ_inj {a b : Bool} (h : bitZ a = bitZ b) : a = b := by
  revert h
  cases a <;> cases b <;> decide

theorem bitZ_decide (x : ZMod 2) : bitZ (decide (x = 1)) = x := by
  revert x
  decide

theorem two_eq_zero_poly : (2 : (ZMod 2)[X]) = 0 := by
  exact_mod_cast CharP.cast_eq_zero (ZMod 2)[X] 2

theorem listPoly_nil : listPoly [] = 0 := rfl

theorem listPoly_cons (b : Bool) (l : List Bool) :
    listPoly (b :: l) = C (bitZ b) + X * listPoly l := rfl

theorem getD_ge (l : List Bool) {j : ℕ} (h : l.length ≤ j) : l.getD j false = false := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]
  rfl

theorem getD_ofFn {n : ℕ} (f : Fin n → Bool) (j : ℕ) :
    (List.ofFn f).getD j false = Statements.ext f j := by
  unfold Statements.ext
  split
  · simp [List.getD_eq_getElem?_getD, *]
  · exact getD_ge _ (by simp; omega)

theorem coeff_listPoly (l : List Bool) (j : ℕ) : (listPoly l).coeff j = bitZ (l.getD j false) := by
  induction l generalizing j with
  | nil => simp [listPoly_nil, bitZ]
  | cons b l ih =>
    cases j with
    | zero => simp [listPoly_cons, coeff_C]
    | succ j => simp [listPoly_cons, coeff_X_mul, ih]

theorem listPoly_append (l₁ l₂ : List Bool) :
    listPoly (l₁ ++ l₂) = listPoly l₁ + X ^ l₁.length * listPoly l₂ := by
  induction l₁ with
  | nil => simp [listPoly_nil]
  | cons b l ih =>
    simp only [List.cons_append, listPoly_cons, ih, List.length_cons]
    ring

theorem listPoly_zipWith (t : Bool) (l₁ l₂ : List Bool) (h : l₁.length = l₂.length) :
    listPoly (List.zipWith (fun u v => u ^^ (t && v)) l₁ l₂) =
      listPoly l₁ + C (bitZ t) * listPoly l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => simp [listPoly_nil]
    | cons _ _ => simp at h
  | cons a l ih =>
    cases l₂ with
    | nil => simp at h
    | cons b m =>
      simp only [List.zipWith_cons_cons, listPoly_cons, bitZ_xor, bitZ_and, C_add, C_mul]
      rw [ih m (by simpa using h)]
      ring

theorem degree_listPoly_lt (l : List Bool) : (listPoly l).degree < l.length := by
  rw [degree_lt_iff_coeff_zero]
  intro m hm
  rw [coeff_listPoly, getD_ge l hm, bitZ_false]

theorem listPoly_eq_zero_iff (l : List Bool) : listPoly l = 0 ↔ l.any id = false := by
  induction l with
  | nil => simp [listPoly_nil]
  | cons b l ih =>
    constructor
    · intro h
      have h0 := congrArg (fun q => q.coeff 0) h
      simp only [listPoly_cons, coeff_add, coeff_C_zero, coeff_X_mul_zero, add_zero,
        coeff_zero] at h0
      have hb : b = false := bitZ_inj (h0.trans bitZ_false.symm)
      subst hb
      have hq : X * listPoly l = 0 := by simpa [listPoly_cons, bitZ_false] using h
      rcases mul_eq_zero.mp hq with hX | hl
      · exact absurd hX X_ne_zero
      · simpa using ih.mp hl
    · intro h
      simp only [List.any_cons, Bool.or_eq_false_iff, id] at h
      rw [listPoly_cons, ih.mpr h.2, h.1, bitZ_false]
      simp

theorem listPoly_replicate (n : ℕ) : listPoly (List.replicate n false) = 0 :=
  (listPoly_eq_zero_iff _).mpr (by simp)

theorem length_remStep (f r : List Bool) (c : Bool) (hf : 1 ≤ f.length)
    (hr : r.length = f.length) : (remStep f r c).length = f.length := by
  simp only [remStep, List.length_zipWith, List.length_cons, List.length_dropLast, hr]
  omega

theorem remStep_dvd (f r : List Bool) (c : Bool) (hf : 1 ≤ f.length)
    (hr : r.length = f.length) :
    X ^ f.length + listPoly f ∣ C (bitZ c) + X * listPoly r - listPoly (remStep f r c) := by
  rcases List.eq_nil_or_concat r with h0 | ⟨s, t, rfl⟩
  · subst h0
    simp at hr
    omega
  have hs : (c :: s).length = f.length := by simp at hr ⊢; omega
  obtain ⟨m, hm⟩ : ∃ m, f.length = m + 1 := ⟨f.length - 1, by omega⟩
  have hsm : s.length = m := by simp at hr; omega
  refine ⟨C (bitZ t), ?_⟩
  simp only [remStep, List.concat_eq_append, List.dropLast_concat, List.getLastD_concat]
  rw [listPoly_zipWith t _ _ hs, listPoly_append, listPoly_cons, listPoly_cons, listPoly_nil,
    hsm, hm]
  linear_combination (-(C (bitZ t) * listPoly f)) * two_eq_zero_poly

theorem prem_spec (f a : List Bool) (hf : 1 ≤ f.length) :
    (prem f a).length = f.length ∧
      X ^ f.length + listPoly f ∣ listPoly a - listPoly (prem f a) := by
  unfold prem
  rw [List.foldl_reverse]
  induction a with
  | nil => simp [listPoly_nil, listPoly_replicate]
  | cons c a ih =>
    simp only [List.foldr_cons]
    obtain ⟨hl, hd⟩ := ih
    refine ⟨length_remStep _ _ _ hf hl, ?_⟩
    have := dvd_add (Dvd.dvd.mul_left hd X) (remStep_dvd f _ c hf hl)
    convert this using 1
    rw [listPoly_cons]
    ring

theorem degree_X_pow_add_listPoly (f : List Bool) :
    (X ^ f.length + listPoly f).degree = (f.length : WithBot ℕ) := by
  rw [add_comm, degree_add_eq_right_of_degree_lt]
  · simp
  · simpa using degree_listPoly_lt f

theorem prem_any_iff (f a : List Bool) (hf : 1 ≤ f.length) :
    (prem f a).any id = false ↔ X ^ f.length + listPoly f ∣ listPoly a := by
  obtain ⟨hl, hd⟩ := prem_spec f a hf
  constructor
  · intro h
    rw [(listPoly_eq_zero_iff _).mpr h, sub_zero] at hd
    exact hd
  · intro h
    rw [← listPoly_eq_zero_iff]
    have h2 : X ^ f.length + listPoly f ∣ listPoly (prem f a) := by
      have := dvd_sub h hd
      simpa using this
    refine eq_zero_of_dvd_of_degree_lt h2 ?_
    rw [degree_X_pow_add_listPoly, ← hl]
    exact degree_listPoly_lt _

theorem length_lowBits (n j : ℕ) : (lowBits n j).length = n := by
  simp [lowBits]

theorem listPoly_monicOf (n j : ℕ) : listPoly (monicOf n j) = X ^ n + listPoly (lowBits n j) := by
  rw [monicOf, listPoly_append, listPoly_cons, listPoly_nil, length_lowBits, bitZ_true]
  simp only [map_one, mul_zero, add_zero, mul_one]
  ring

theorem monic_monicOf (n j : ℕ) : (listPoly (monicOf n j)).Monic := by
  rw [listPoly_monicOf]
  apply monic_X_pow_add
  simpa [length_lowBits] using degree_listPoly_lt (lowBits n j)

theorem natDegree_monicOf (n j : ℕ) : (listPoly (monicOf n j)).natDegree = n := by
  have h := degree_X_pow_add_listPoly (lowBits n j)
  rw [length_lowBits, ← listPoly_monicOf] at h
  exact natDegree_eq_of_degree_eq_some h

theorem lowBits_onto (n : ℕ) (l : List Bool) (hl : l.length = n) :
    ∃ j < 2 ^ n, lowBits n j = l := by
  induction n generalizing l with
  | zero =>
    refine ⟨0, by norm_num, ?_⟩
    simp at hl
    simp [lowBits, hl]
  | succ n ih =>
    cases l with
    | nil => simp at hl
    | cons b l =>
      obtain ⟨j, hj, hjl⟩ := ih l (by simpa using hl)
      refine ⟨2 * j + (if b then 1 else 0), ?_, ?_⟩
      · rw [pow_succ]
        split <;> omega
      · rw [← hjl]
        simp only [lowBits, List.ofFn_succ, Fin.val_zero, Fin.val_succ, Nat.testBit_zero,
          Nat.testBit_add_one, List.cons.injEq]
        constructor
        · cases b <;> simp
        · have h2 : (2 * j + (if b then 1 else 0)) / 2 = j := by split <;> omega
          rw [h2]

theorem exists_monicOf (g : (ZMod 2)[X]) (hg : g.Monic) :
    ∃ j < 2 ^ g.natDegree, g = listPoly (monicOf g.natDegree j) := by
  set n := g.natDegree with hn
  obtain ⟨j, hj, hjl⟩ := lowBits_onto n (List.ofFn fun i : Fin n => decide (g.coeff i = 1))
    (by simp)
  refine ⟨j, hj, ?_⟩
  rw [listPoly_monicOf, hjl]
  ext k
  rw [coeff_add, coeff_X_pow, coeff_listPoly, getD_ofFn]
  unfold Statements.ext
  rcases lt_trichotomy k n with hk | hk | hk
  · rw [ite_eq_right (by omega), dite_eq_left hk, bitZ_decide, zero_add]
  · subst hk
    rw [ite_eq_left rfl, dite_eq_right (lt_irrefl _), bitZ_false, add_zero]
    exact hg.coeff_natDegree
  · rw [ite_eq_right (by omega), dite_eq_right (by omega), bitZ_false, add_zero]
    exact coeff_eq_zero_of_natDegree_lt hk

theorem noSmallFactor_iff (d k : ℕ) (hd : 1 ≤ d) :
    noSmallFactor d k = true ↔ Irreducible (listPoly (monicOf d k)) := by
  have hm := monic_monicOf d k
  have hn := natDegree_monicOf d k
  have h1 : listPoly (monicOf d k) ≠ 1 := by
    intro h
    rw [h, natDegree_one] at hn
    omega
  rw [hm.irreducible_iff_lt_natDegree_lt h1, hn]
  simp only [noSmallFactor, List.all_eq_true, List.mem_range, Finset.mem_Ioc]
  constructor
  · intro h q hq hq' hdvd
    obtain ⟨j, hj, hqj⟩ := exists_monicOf q hq
    have hlen : 1 ≤ (lowBits q.natDegree j).length := by rw [length_lowBits]; omega
    have hany := h (q.natDegree - 1) (by omega) j (by
      rw [show q.natDegree - 1 + 1 = q.natDegree by omega]
      exact hj)
    rw [show q.natDegree - 1 + 1 = q.natDegree by omega] at hany
    have hf := (prem_any_iff _ (monicOf d k) hlen).mpr (by
      rw [length_lowBits, ← listPoly_monicOf, ← hqj]
      exact hdvd)
    rw [hf] at hany
    exact Bool.false_ne_true hany
  · intro h e he j hj
    by_contra hne
    have hlen : 1 ≤ (lowBits (e + 1) j).length := by rw [length_lowBits]; omega
    have hdvd := (prem_any_iff _ (monicOf d k) hlen).mp (by simpa using hne)
    rw [length_lowBits, ← listPoly_monicOf] at hdvd
    exact h _ (monic_monicOf (e + 1) j) (by rw [natDegree_monicOf]; omega) hdvd

theorem exists_irreducible_monic (d : ℕ) (hd : 1 ≤ d) :
    ∃ q : (ZMod 2)[X], q.Monic ∧ Irreducible q ∧ q.natDegree = d := by
  obtain ⟨α, hα⟩ := Field.exists_primitive_element (ZMod 2) (GaloisField 2 d)
  have hi : IsIntegral (ZMod 2) α := Algebra.IsIntegral.isIntegral α
  refine ⟨minpoly (ZMod 2) α, minpoly.monic hi, minpoly.irreducible hi, ?_⟩
  rw [← IntermediateField.adjoin.finrank hi, hα, IntermediateField.finrank_top',
    GaloisField.finrank 2 (by omega)]

theorem noSmallFactor_modIndex (d : ℕ) (hd : 1 ≤ d) : noSmallFactor d (modIndex d) = true := by
  obtain ⟨q, hq, hirr, hdeg⟩ := exists_irreducible_monic d hd
  obtain ⟨j, hj, hqj⟩ := exists_monicOf q hq
  rw [hdeg] at hj hqj
  have hj' : noSmallFactor d j = true := (noSmallFactor_iff d j hd).mpr (hqj ▸ hirr)
  have hs : ((List.range (2 ^ d)).find? (noSmallFactor d)).isSome := by
    rw [List.find?_isSome]
    exact ⟨j, List.mem_range.mpr hj, hj'⟩
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp hs
  have hmk : modIndex d = k := by simp [modIndex, hk]
  rw [hmk]
  exact List.find?_some hk

theorem modulus_irreducible {d : ℕ} (hd : 1 ≤ d) : Irreducible (modPoly d) :=
  (noSmallFactor_iff d _ hd).mp (noSmallFactor_modIndex d hd)

theorem modulus_natDegree (d : ℕ) : (modPoly d).natDegree = d := natDegree_monicOf d _

theorem modulus_monic (d : ℕ) : (modPoly d).Monic := monic_monicOf d _

theorem modulus_eq (d : ℕ) : modulus d = lowBits d (modIndex d) ++ [true] := rfl

theorem modulus_getD_self (d : ℕ) : (modulus d).getD d false = true := by
  rw [modulus_eq, List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp [length_lowBits])]
  simp [length_lowBits]

theorem modulus_getD_gt (d j : ℕ) (hj : d < j) : (modulus d).getD j false = false :=
  getD_ge _ (by simp [modulus_eq, length_lowBits]; omega)

theorem coeff_modPoly (d j : ℕ) : (modPoly d).coeff j = bitZ ((modulus d).getD j false) :=
  coeff_listPoly _ _

end B0016
