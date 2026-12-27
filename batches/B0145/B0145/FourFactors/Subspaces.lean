module

public import B0145.FourFactors.Lift
public import B0145.FourFactors.Bits
public import Mathlib.GroupTheory.Coset.Card
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace B0145.FourFactors

open Statements

def bitOf (n i : ℕ) : Fin 2 := if n.testBit i then 1 else 0

def code (v : V) : ℕ := v.1.val + 2 * v.2.1.val + 4 * v.2.2.1.val + 8 * v.2.2.2.val

def decode (n : ℕ) : V := (bitOf n 0, bitOf n 1, bitOf n 2, bitOf n 3)

theorem code_lt : ∀ v : V, code v < 16 := by decide

theorem decode_code : ∀ v : V, decode (code v) = v := by decide +kernel

theorem code_injective : Function.Injective code := fun u v h => by
  rw [← decode_code u, h, decode_code]

theorem code_decode_fin : ∀ n : Fin 16, code (decode n) = n := by decide +kernel

theorem code_decode {n : ℕ} (h : n < 16) : code (decode n) = n := code_decode_fin ⟨n, h⟩

theorem code_add : ∀ u v : V, code (u + v) = code u ^^^ code v := by decide +kernel

theorem code_zero : code 0 = 0 := rfl

theorem code_carry : ∀ u v : V, code (carry u v) = code u &&& code v := by decide +kernel

theorem zero_eq_code : ∀ v : V, (0 = code v) ↔ v = 0 := by decide

theorem decode_eq_zero_iff : ∀ n : Fin 16, decode n = 0 ↔ (n : ℕ) = 0 := by decide +kernel

theorem decode_inj : ∀ n m : Fin 16, decode n = decode m ↔ (n : ℕ) = m := by decide +kernel

theorem bit_code (a b : V) : (1 <<< code a).testBit (code b) = decide (b = a) := by
  rw [bitAt, decide_eq_decide]
  exact ⟨fun h => (code_injective h).symm, fun h => h ▸ rfl⟩

def planes : ℕ := concatBits 16 [0x000f, 0x0033, 0x0055, 0x0069, 0x0099, 0x00a5, 0x00c3,
  0x00ff, 0x0303, 0x0505, 0x0609, 0x0909, 0x0a05, 0x0c03, 0x0f0f, 0x1111, 0x1221, 0x1441,
  0x1881, 0x2121, 0x2211, 0x2481, 0x2841, 0x3003, 0x3333, 0x3cc3, 0x4141, 0x4281, 0x4411,
  0x4821, 0x5005, 0x5555, 0x5aa5, 0x6009, 0x6699, 0x6969, 0x8181, 0x8241, 0x8421, 0x8811,
  0x9009, 0x9669, 0x9999, 0xa005, 0xa5a5, 0xaa55, 0xc003, 0xc3c3, 0xcc33, 0xf00f]

def maskOf (j : ℕ) : ℕ := field planes 16 j

theorem planes_closed : allBelow 50 (fun j => allBelow 16 fun a => allBelow 16 fun b =>
    !(maskOf j).testBit a || !(maskOf j).testBit b || (maskOf j).testBit (a ^^^ b)) = true := by
  decide +kernel

theorem planes_zero : allBelow 50 (fun j => (maskOf j).testBit 0) = true := by decide +kernel

theorem planes_distinct : allBelow 50 (fun i => allBelow i fun j =>
    anyBelow 16 fun c => (maskOf i).testBit c != (maskOf j).testBit c) = true := by
  decide +kernel

theorem sub_add_mem (j : Fin 50) {u v : V} (hu : (maskOf j).testBit (code u) = true)
    (hv : (maskOf j).testBit (code v) = true) : (maskOf j).testBit (code (u + v)) = true := by
  have h := allBelow_iff.mp (allBelow_iff.mp (allBelow_iff.mp planes_closed j j.isLt) _
    (code_lt u)) _ (code_lt v)
  rw [hu, hv] at h
  rw [code_add]
  simpa using h

def sub (j : Fin 50) : AddSubgroup V where
  carrier := {v | (maskOf j).testBit (code v) = true}
  add_mem' := sub_add_mem j
  zero_mem' := allBelow_iff.mp planes_zero j j.isLt
  neg_mem' := fun {v} hv => by
    change (maskOf j).testBit (code (-v)) = true
    rw [neg_eq_self]
    exact hv

theorem mem_sub {j : Fin 50} {v : V} : v ∈ sub j ↔ (maskOf j).testBit (code v) = true := Iff.rfl

theorem sub_injective : Function.Injective sub := by
  have key : ∀ i j : Fin 50, j < i → sub i ≠ sub j := by
    intro i j lt h
    obtain ⟨c, hc, ne⟩ := anyBelow_iff.mp
      (allBelow_iff.mp (allBelow_iff.mp planes_distinct i i.isLt) j lt)
    have mem : decode c ∈ sub i ↔ decode c ∈ sub j := by rw [h]
    rw [mem_sub, mem_sub, code_decode hc] at mem
    revert ne
    cases hi : (maskOf i).testBit c <;> cases hj : (maskOf j).testBit c <;> simp_all
  intro i j h
  rcases lt_trichotomy i j with lt | eq | gt
  · exact absurd h.symm (key j i lt)
  · exact eq
  · exact absurd h (key i j gt)

def spanMask2 (a b : ℕ) : ℕ := (1 <<< 0) ||| (1 <<< a) ||| (1 <<< b) ||| (1 <<< (a ^^^ b))

def spanMask3 (a b c : ℕ) : ℕ :=
  spanMask2 a b ||| (1 <<< c) ||| (1 <<< (a ^^^ c)) ||| (1 <<< (b ^^^ c)) |||
    (1 <<< (a ^^^ b ^^^ c))

def span2 (u v : V) : List V := [0, u, v, u + v]

def span3 (u v w : V) : List V := [0, u, v, u + v, w, u + w, v + w, u + v + w]

theorem testBit_span2 (u v x : V) :
    (spanMask2 (code u) (code v)).testBit (code x) = true ↔ x ∈ span2 u v := by
  change ((1 <<< code (0 : V)) ||| (1 <<< code u) ||| (1 <<< code v) |||
    (1 <<< (code u ^^^ code v))).testBit (code x) = true ↔ _
  rw [← code_add]
  simp only [Nat.testBit_lor, bit_code, Bool.or_eq_true, decide_eq_true_eq, span2,
    List.mem_cons, List.not_mem_nil, or_false, or_assoc]

theorem testBit_span3 (u v w x : V) :
    (spanMask3 (code u) (code v) (code w)).testBit (code x) = true ↔ x ∈ span3 u v w := by
  change ((1 <<< code (0 : V)) ||| (1 <<< code u) ||| (1 <<< code v) |||
    (1 <<< (code u ^^^ code v)) ||| (1 <<< code w) ||| (1 <<< (code u ^^^ code w)) |||
    (1 <<< (code v ^^^ code w)) ||| (1 <<< (code u ^^^ code v ^^^ code w))).testBit (code x) =
      true ↔ _
  simp only [← code_add, Nat.testBit_lor, bit_code, Bool.or_eq_true, decide_eq_true_eq, span3,
    List.mem_cons, List.not_mem_nil, or_false, or_assoc]

theorem pairs_indexed : allBelow 16 (fun a => allBelow 16 fun b =>
    a == 0 || b == 0 || a == b || anyBelow 50 fun j => maskOf j == spanMask2 a b) = true := by
  decide +kernel

theorem triples_indexed : allBelow 16 (fun a => allBelow 16 fun b => allBelow 16 fun c =>
    a == 0 || b == 0 || a == b || c == 0 || c == a || c == b || c == (a ^^^ b) ||
      anyBelow 50 fun j => maskOf j == spanMask3 a b c) = true := by
  decide +kernel

theorem planes_spanned : allBelow 50 (fun j => anyBelow 16 fun a => anyBelow 16 fun b =>
    (a != 0 && b != 0 && a != b && maskOf j == spanMask2 a b) ||
      anyBelow 16 fun c => a != 0 && b != 0 && a != b && c != 0 && c != a && c != b &&
        c != (a ^^^ b) && maskOf j == spanMask3 a b c) = true := by
  decide +kernel

theorem code_ne_zero {u : V} (h : u ≠ 0) : code u ≠ 0 := fun e => h ((zero_eq_code u).mp e.symm)

theorem exists_sub_span2 {u v : V} (hu : u ≠ 0) (hv : v ≠ 0) (huv : u ≠ v) :
    ∃ j : Fin 50, ∀ x, x ∈ sub j ↔ x ∈ span2 u v := by
  have h := allBelow_iff.mp (allBelow_iff.mp pairs_indexed _ (code_lt u)) _ (code_lt v)
  have ne : code u ≠ code v := fun e => huv (code_injective e)
  simp only [Bool.or_eq_true, beq_iff_eq, code_ne_zero hu, code_ne_zero hv, ne,
    false_or] at h
  obtain ⟨j, hj, eq⟩ := anyBelow_iff.mp h
  refine ⟨⟨j, hj⟩, fun x => ?_⟩
  rw [mem_sub, ← testBit_span2]
  rw [beq_iff_eq] at eq
  exact iff_of_eq (congrArg (fun m => m.testBit (code x) = true) eq)

theorem exists_sub_span3 {u v w : V} (hu : u ≠ 0) (hv : v ≠ 0) (huv : u ≠ v) (hw : w ≠ 0)
    (hwu : w ≠ u) (hwv : w ≠ v) (hwuv : w ≠ u + v) :
    ∃ j : Fin 50, ∀ x, x ∈ sub j ↔ x ∈ span3 u v w := by
  have h := allBelow_iff.mp (allBelow_iff.mp (allBelow_iff.mp triples_indexed _ (code_lt u)) _
    (code_lt v)) _ (code_lt w)
  have ne : code u ≠ code v := fun e => huv (code_injective e)
  have ne1 : code w ≠ code u := fun e => hwu (code_injective e)
  have ne2 : code w ≠ code v := fun e => hwv (code_injective e)
  have ne3 : code w ≠ (code u ^^^ code v) := fun e => hwuv (code_injective (e.trans
    (code_add u v).symm))
  simp only [Bool.or_eq_true, beq_iff_eq, code_ne_zero hu, code_ne_zero hv, code_ne_zero hw, ne,
    ne1, ne2, ne3, false_or] at h
  obtain ⟨j, hj, eq⟩ := anyBelow_iff.mp h
  refine ⟨⟨j, hj⟩, fun x => ?_⟩
  rw [mem_sub, ← testBit_span3]
  rw [beq_iff_eq] at eq
  exact iff_of_eq (congrArg (fun m => m.testBit (code x) = true) eq)

theorem sub_spanned (j : Fin 50) :
    (∃ u v : V, u ≠ 0 ∧ v ≠ 0 ∧ u ≠ v ∧ ∀ x, x ∈ sub j ↔ x ∈ span2 u v) ∨
      ∃ u v w : V, u ≠ 0 ∧ v ≠ 0 ∧ u ≠ v ∧ w ≠ 0 ∧ w ≠ u ∧ w ≠ v ∧ w ≠ u + v ∧
        ∀ x, x ∈ sub j ↔ x ∈ span3 u v w := by
  obtain ⟨a, ha, h⟩ := anyBelow_iff.mp (allBelow_iff.mp planes_spanned j j.isLt)
  obtain ⟨b, hb, h⟩ := anyBelow_iff.mp h
  have da := code_decode ha
  have db := code_decode hb
  have dec : ∀ {n : ℕ} (hn : n < 16), decode n = 0 → n = 0 := fun {n} hn e =>
    (decode_eq_zero_iff ⟨n, hn⟩).mp e
  have deq : ∀ {n m : ℕ} (hn : n < 16) (hm : m < 16), decode n = decode m → n = m :=
    fun {n m} hn hm e => (decode_inj ⟨n, hn⟩ ⟨m, hm⟩).mp e
  rw [Bool.or_eq_true] at h
  rcases h with h | h
  · simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at h
    obtain ⟨⟨⟨a0, b0⟩, ab⟩, eq⟩ := h
    refine Or.inl ⟨decode a, decode b, fun e => a0 (dec ha e), fun e => b0 (dec hb e),
      fun e => ab (deq ha hb e), fun x => ?_⟩
    rw [mem_sub, ← testBit_span2, da, db, eq]
  · obtain ⟨c, hc, h⟩ := anyBelow_iff.mp h
    have dc := code_decode hc
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨a0, b0⟩, ab⟩, c0⟩, ca⟩, cb⟩, cab⟩, eq⟩ := h
    refine Or.inr ⟨decode a, decode b, decode c, fun e => a0 (dec ha e),
      fun e => b0 (dec hb e), fun e => ab (deq ha hb e), fun e => c0 (dec hc e),
      fun e => ca (deq hc ha e), fun e => cb (deq hc hb e), fun e => cab ?_,
      fun x => ?_⟩
    · have := congrArg code e
      rw [code_add, dc, da, db] at this
      exact this
    · rw [mem_sub, ← testBit_span3, da, db, dc, eq]

theorem mem_map_span2 {A : V ≃+ V} {P : AddSubgroup V} {u v : V}
    (h : ∀ x, x ∈ P ↔ x ∈ span2 u v) (y : V) :
    y ∈ P.map A.toAddMonoidHom ↔ y ∈ span2 (A u) (A v) := by
  rw [AddSubgroup.mem_map_equiv, h]
  simp only [span2, List.mem_cons, List.not_mem_nil, or_false,
    AddEquiv.symm_apply_eq, map_zero, map_add]

theorem mem_map_span3 {A : V ≃+ V} {P : AddSubgroup V} {u v w : V}
    (h : ∀ x, x ∈ P ↔ x ∈ span3 u v w) (y : V) :
    y ∈ P.map A.toAddMonoidHom ↔ y ∈ span3 (A u) (A v) (A w) := by
  rw [AddSubgroup.mem_map_equiv, h]
  simp only [span3, List.mem_cons, List.not_mem_nil, or_false,
    AddEquiv.symm_apply_eq, map_zero, map_add]

theorem exists_index (A : V ≃+ V) (j : Fin 50) :
    ∃ j' : Fin 50, (sub j).map A.toAddMonoidHom = sub j' := by
  have inj : ∀ {a b : V}, a ≠ b → A a ≠ A b := fun ne e => ne (A.injective e)
  have nz : ∀ {a : V}, a ≠ 0 → A a ≠ 0 := fun ne e => ne (A.injective (e.trans (map_zero A).symm))
  rcases sub_spanned j with ⟨u, v, hu, hv, huv, h⟩ | ⟨u, v, w, hu, hv, huv, hw, hwu, hwv, hwuv, h⟩
  · obtain ⟨j', hj'⟩ := exists_sub_span2 (nz hu) (nz hv) (inj huv)
    refine ⟨j', AddSubgroup.ext fun y => ?_⟩
    rw [mem_map_span2 h, hj']
  · have hwuv' : A w ≠ A u + A v := by rw [← map_add]; exact inj hwuv
    obtain ⟨j', hj'⟩ := exists_sub_span3 (nz hu) (nz hv) (inj huv) (nz hw) (inj hwu) (inj hwv)
      hwuv'
    refine ⟨j', AddSubgroup.ext fun y => ?_⟩
    rw [mem_map_span3 h, hj']

noncomputable def act (A : V ≃+ V) (j : Fin 50) : Fin 50 := (exists_index A j).choose

theorem sub_act (A : V ≃+ V) (j : Fin 50) : sub (act A j) = (sub j).map A.toAddMonoidHom :=
  (exists_index A j).choose_spec.symm

theorem act_eq {A : V ≃+ V} {j j' : Fin 50} (h : (sub j).map A.toAddMonoidHom = sub j') :
    act A j = j' := sub_injective ((sub_act A j).trans h)

theorem act_trans (A B : V ≃+ V) (j : Fin 50) : act (A.trans B) j = act B (act A j) := by
  apply act_eq
  rw [sub_act, sub_act, AddSubgroup.map_map]
  rfl

theorem act_symm (A : V ≃+ V) (j : Fin 50) : act A.symm (act A j) = j := by
  apply act_eq
  rw [sub_act, AddSubgroup.map_map, show A.symm.toAddMonoidHom.comp A.toAddMonoidHom =
    AddMonoidHom.id V from AddMonoidHom.ext fun x => A.symm_apply_apply x, AddSubgroup.map_id]

theorem act_symm' (A : V ≃+ V) (j : Fin 50) : act A (act A.symm j) = j := by
  simpa using act_symm A.symm j

theorem act_injective (A : V ≃+ V) : Function.Injective (act A) := fun i j h => by
  rw [← act_symm A i, h, act_symm]

theorem span2_nodup : ∀ u v : V, u ≠ 0 → v ≠ 0 → u ≠ v → (span2 u v).Nodup := by
  decide +kernel

theorem triples_nodup : allBelow 16 (fun a => allBelow 16 fun b => allBelow 16 fun c =>
    a == 0 || b == 0 || a == b || c == 0 || c == a || c == b || c == (a ^^^ b) ||
      decide [0, a, b, a ^^^ b, c, a ^^^ c, b ^^^ c, a ^^^ b ^^^ c].Nodup) = true := by
  decide +kernel

theorem span3_nodup (u v w : V) (hu : u ≠ 0) (hv : v ≠ 0) (huv : u ≠ v) (hw : w ≠ 0)
    (hwu : w ≠ u) (hwv : w ≠ v) (hwuv : w ≠ u + v) : (span3 u v w).Nodup := by
  have h := allBelow_iff.mp (allBelow_iff.mp (allBelow_iff.mp triples_nodup _ (code_lt u)) _
    (code_lt v)) _ (code_lt w)
  have ne : code u ≠ code v := fun e => huv (code_injective e)
  have ne1 : code w ≠ code u := fun e => hwu (code_injective e)
  have ne2 : code w ≠ code v := fun e => hwv (code_injective e)
  have ne3 : code w ≠ (code u ^^^ code v) := fun e => hwuv (code_injective (e.trans
    (code_add u v).symm))
  simp only [Bool.or_eq_true, beq_iff_eq, code_ne_zero hu, code_ne_zero hv, code_ne_zero hw, ne,
    ne1, ne2, ne3, false_or, decide_eq_true_eq] at h
  refine List.Nodup.of_map code ?_
  simpa only [span3, List.map_cons, List.map_nil, code_add, code_zero] using h

theorem card_V : Nat.card V = 16 := by
  simp [Nat.card_eq_fintype_card, Fintype.card_prod]

open Classical in
theorem card_eq_filter (P : AddSubgroup V) :
    Nat.card P = (Finset.univ.filter fun v : V => v ∈ P).card := by
  rw [Nat.card_eq_fintype_card, ← Fintype.card_subtype]

theorem exists_other {P : AddSubgroup V} {L : List V} (h : L.length < Nat.card P) :
    ∃ x ∈ P, x ∉ L := by
  classical
  by_contra hne
  push Not at hne
  have sub : (Finset.univ.filter fun v : V => v ∈ P) ⊆ L.toFinset := fun x hx =>
    List.mem_toFinset.mpr (hne x (Finset.mem_filter.mp hx).2)
  have := (Finset.card_le_card sub).trans (List.toFinset_card_le L)
  rw [← card_eq_filter] at this
  omega

theorem eq_of_list {P : AddSubgroup V} {L : List V} (nd : L.Nodup) (hc : Nat.card P = L.length)
    (hL : ∀ x ∈ L, x ∈ P) : ∀ x, x ∈ P ↔ x ∈ L := by
  classical
  have sub : L.toFinset ⊆ Finset.univ.filter fun v : V => v ∈ P := fun x hx =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hL x (List.mem_toFinset.mp hx)⟩
  have eq := Finset.eq_of_subset_of_card_le sub (by
    rw [← card_eq_filter, List.toFinset_card_of_nodup nd, hc])
  intro x
  rw [← List.mem_toFinset, eq, Finset.mem_filter]
  simp

theorem eq_sub_of_card (P : AddSubgroup V) (h : Nat.card P = 4 ∨ Nat.card P = 8) :
    ∃ j, P = sub j := by
  have c4 : 4 ≤ Nat.card P := by omega
  obtain ⟨u, hu, hu0⟩ := exists_other (P := P) (L := [0]) (by simp; omega)
  obtain ⟨v, hv, hv0⟩ := exists_other (P := P) (L := [0, u]) (by simp; omega)
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hu0 hv0
  have hs2 : ∀ x ∈ span2 u v, x ∈ P := by
    simp only [span2, List.mem_cons, List.not_mem_nil, or_false]
    rintro x (rfl | rfl | rfl | rfl)
    · exact P.zero_mem
    · exact hu
    · exact hv
    · exact P.add_mem hu hv
  rcases h with h | h
  · obtain ⟨j, hj⟩ := exists_sub_span2 hu0 hv0.1 (Ne.symm hv0.2)
    refine ⟨j, AddSubgroup.ext fun x => ?_⟩
    rw [hj, eq_of_list (span2_nodup u v hu0 hv0.1 (Ne.symm hv0.2)) (by rw [h]; rfl) hs2]
  · obtain ⟨w, hw, hw0⟩ := exists_other (P := P) (L := span2 u v) (by rw [h]; simp [span2])
    simp only [span2, List.mem_cons, List.not_mem_nil, or_false,
      not_or] at hw0
    obtain ⟨hw1, hw2, hw3, hw4⟩ := hw0
    have hs3 : ∀ x ∈ span3 u v w, x ∈ P := by
      simp only [span3, List.mem_cons, List.not_mem_nil, or_false]
      rintro x (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact P.zero_mem
      · exact hu
      · exact hv
      · exact P.add_mem hu hv
      · exact hw
      · exact P.add_mem hu hw
      · exact P.add_mem hv hw
      · exact P.add_mem (P.add_mem hu hv) hw
    obtain ⟨j, hj⟩ := exists_sub_span3 hu0 hv0.1 (Ne.symm hv0.2) hw1 hw2 hw3 hw4
    refine ⟨j, AddSubgroup.ext fun x => ?_⟩
    rw [hj, eq_of_list (span3_nodup u v w hu0 hv0.1 (Ne.symm hv0.2) hw1 hw2 hw3 hw4)
      (by rw [h]; rfl) hs3]

theorem card_cases (P : AddSubgroup V) :
    Nat.card P ≤ 2 ∨ Nat.card P = 4 ∨ Nat.card P = 8 ∨ P = ⊤ := by
  have dvd := P.card_addSubgroup_dvd_card
  rw [card_V, show (16 : ℕ) = 2 ^ 4 by norm_num, Nat.dvd_prime_pow Nat.prime_two] at dvd
  obtain ⟨i, hi, eq⟩ := dvd
  interval_cases i
  · left; rw [eq]; norm_num
  · left; rw [eq]; norm_num
  · right; left; rw [eq]; norm_num
  · right; right; left; rw [eq]; norm_num
  · right; right; right
    rw [← AddSubgroup.card_eq_iff_eq_top, eq, card_V]
    norm_num

theorem carry_zero_left : ∀ v : V, carry 0 v = 0 := by decide

theorem carry_self : ∀ u : V, carry u u = u := by decide

theorem carry_comm : ∀ u v : V, carry u v = carry v u := by decide

theorem defect_zero_left (α : V → V) (zero : α 0 = 0) (v : V) : defect α 0 v = 0 := by
  rw [defect, carry_zero_left, zero_add, zero_add, zero, add_zero, twice]

theorem defect_comm (α : V → V) (u v : V) : defect α u v = defect α v u := by
  rw [defect, defect, carry_comm, add_comm u v]
  abel

theorem defect_self (α : V → V) (zero : α 0 = 0) (u : V) : defect α u u = u := by
  rw [defect, carry_self, twice, zero, add_zero, add_assoc, twice, add_zero]

theorem compatible_top (α : V → V) : Compatible α ⊤ := fun _ _ _ _ => AddSubgroup.mem_top _

theorem compatible_of_card_le_two {P : AddSubgroup V} (h : Nat.card P ≤ 2) (α : V → V)
    (zero : α 0 = 0) : Compatible α P := by
  intro u hu v hv
  by_cases u0 : u = 0
  · rw [u0, defect_zero_left α zero]; exact P.zero_mem
  by_cases v0 : v = 0
  · rw [v0, defect_comm, defect_zero_left α zero]; exact P.zero_mem
  by_cases uv : u = v
  · rw [uv, defect_self α zero]; exact hv
  exfalso
  have three : 3 ≤ Nat.card P := by
    classical
    rw [card_eq_filter]
    have sub : ({0, u, v} : Finset V) ⊆ Finset.univ.filter fun x : V => x ∈ P := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · simp [P.zero_mem]
      · simp [hu]
      · simp [hv]
    refine le_trans ?_ (Finset.card_le_card sub)
    rw [Finset.card_eq_three.mpr ⟨0, u, v, Ne.symm u0, Ne.symm v0, uv, rfl⟩]
  omega

theorem compatible_of_card (P : AddSubgroup V) (α : V → V) (zero : α 0 = 0)
    (h : ∀ j, P = sub j → Compatible α P) : Compatible α P := by
  rcases card_cases P with c | c | c | c
  · exact compatible_of_card_le_two c α zero
  · obtain ⟨j, rfl⟩ := eq_sub_of_card P (Or.inl c)
    exact h j rfl
  · obtain ⟨j, rfl⟩ := eq_sub_of_card P (Or.inr c)
    exact h j rfl
  · rw [c]; exact compatible_top α

end B0145.FourFactors
