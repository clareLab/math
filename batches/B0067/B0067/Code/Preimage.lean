module

public import B0047.Quantum.Product
public import Mathlib.Data.ZMod.Defs

@[expose] public section

namespace B0067

open B0047

def PuncturedTetracode (u : Fin 3 → ZMod 3) : Prop := u 2 = u 0 + u 1

instance decPuncturedTetracode : DecidablePred PuncturedTetracode := fun u =>
  inferInstanceAs (Decidable (u 2 = u 0 + u 1))

def deletedCoordinate (u : Fin 3 → ZMod 3) : ZMod 3 := u 0 + 2 * u 1

theorem card_puncturedTetracode : ∀ (Y : Finset (Fin 3)) (c : ZMod 3),
    (Finset.univ.filter fun u : Fin 3 → ZMod 3 =>
      PuncturedTetracode u ∧ deletedCoordinate u = c ∧ ∀ s ∈ Y, u s = 0).card =
      3 ^ (if Y = ∅ then 1 else 0) * (if 2 ≤ Y.card → c = 0 then 1 else 0) := by
  decide +kernel

def deletedCoordinates {ι E : Type} (x : (ι × Fin 3) ⊕ E → ZMod 3) : ι ⊕ E → ZMod 3 :=
  Sum.elim (fun i => deletedCoordinate fun s => x (.inl (i, s))) fun e => x (.inr e)

def PreimageCode {ι E : Type} (D : (ι ⊕ E → ZMod 3) → Prop)
    (x : (ι × Fin 3) ⊕ E → ZMod 3) : Prop :=
  (∀ i, PuncturedTetracode fun s => x (.inl (i, s))) ∧ D (deletedCoordinates x)

instance decPreimageCode {ι E : Type} [Fintype ι] (D : (ι ⊕ E → ZMod 3) → Prop)
    [DecidablePred D] : DecidablePred (PreimageCode D) := fun x =>
  inferInstanceAs (Decidable
    ((∀ i, PuncturedTetracode fun s => x (.inl (i, s))) ∧ D (deletedCoordinates x)))

theorem preimageCode_zero {ι E : Type} {D : (ι ⊕ E → ZMod 3) → Prop} (hD : D 0) :
    PreimageCode D 0 := by
  refine ⟨fun i => ?_, ?_⟩
  · simp [PuncturedTetracode]
  · have h : deletedCoordinates (0 : (ι × Fin 3) ⊕ E → ZMod 3) = 0 := by
      funext j
      cases j <;> simp [deletedCoordinates, deletedCoordinate]
    rw [h]
    exact hD

theorem deletedCoordinates_sub {ι E : Type} (x y : (ι × Fin 3) ⊕ E → ZMod 3) :
    deletedCoordinates (x - y) = deletedCoordinates x - deletedCoordinates y := by
  funext j
  cases j with
  | inl i =>
    simp only [deletedCoordinates, deletedCoordinate, Sum.elim_inl, Pi.sub_apply]
    ring
  | inr e => rfl

theorem preimageCode_sub {ι E : Type} {D : (ι ⊕ E → ZMod 3) → Prop}
    (hD : ∀ t t', D t → D t' → D (t - t')) {x y : (ι × Fin 3) ⊕ E → ZMod 3}
    (hx : PreimageCode D x) (hy : PreimageCode D y) : PreimageCode D (x - y) := by
  refine ⟨fun i => ?_, ?_⟩
  · have h1 : x (.inl (i, 2)) = x (.inl (i, 0)) + x (.inl (i, 1)) := hx.1 i
    have h2 : y (.inl (i, 2)) = y (.inl (i, 0)) + y (.inl (i, 1)) := hy.1 i
    show (x - y) (.inl (i, 2)) = (x - y) (.inl (i, 0)) + (x - y) (.inl (i, 1))
    simp only [Pi.sub_apply, h1, h2]
    ring
  · rw [deletedCoordinates_sub]
    exact hD _ _ hx.2 hy.2

def vanishingCoord {ι E : Type} (Z : (ι × Fin 3) ⊕ E → Prop) [DecidablePred Z] : ι ⊕ E → Prop
  | .inl i => 2 ≤ (Finset.univ.filter fun s => Z (.inl (i, s))).card
  | .inr e => Z (.inr e)

instance decVanishingCoord {ι E : Type} (Z : (ι × Fin 3) ⊕ E → Prop) [DecidablePred Z] :
    DecidablePred (vanishingCoord Z) := fun j =>
  match j with
  | .inl i => inferInstanceAs (Decidable (2 ≤ (Finset.univ.filter fun s => Z (.inl (i, s))).card))
  | .inr e => inferInstanceAs (Decidable (Z (.inr e)))

theorem card_filter_eq_vanish {E : Type} [Fintype E] [DecidableEq E] (t : E → ZMod 3)
    (Z : E → Prop) [DecidablePred Z] :
    (Finset.univ.filter fun z : E → ZMod 3 => ∀ e, z e = t e ∧ (Z e → z e = 0)).card =
      if ∀ e, Z e → t e = 0 then 1 else 0 := by
  split_ifs with h
  · rw [Finset.card_eq_one]
    refine ⟨t, ?_⟩
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hz
      funext e
      exact (hz e).1
    · rintro rfl
      exact fun e => ⟨rfl, h e⟩
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro z _ hz
    refine h fun e he => ?_
    rw [← (hz e).1]
    exact (hz e).2 he

theorem card_preimageCode_fibre {ι E : Type} [Fintype ι] [DecidableEq ι] [Fintype E]
    [DecidableEq E] (D : (ι ⊕ E → ZMod 3) → Prop) [DecidablePred D]
    (Z : (ι × Fin 3) ⊕ E → Prop) [DecidablePred Z] (t : ι ⊕ E → ZMod 3) (hD : D t) :
    ((Finset.univ.filter fun x => PreimageCode D x ∧ ∀ c, Z c → x c = 0).filter
      fun x => deletedCoordinates x = t).card =
      3 ^ (Finset.univ.filter fun i => ∀ s, ¬ Z (.inl (i, s))).card *
        if ∀ j, vanishingCoord Z j → t j = 0 then 1 else 0 := by
  rw [Finset.filter_filter]
  have key : ∀ x : (ι × Fin 3) ⊕ E → ZMod 3,
      ((PreimageCode D x ∧ ∀ c, Z c → x c = 0) ∧ deletedCoordinates x = t) ↔
        ((∀ i, PuncturedTetracode (fun s => x (.inl (i, s))) ∧
            deletedCoordinate (fun s => x (.inl (i, s))) = t (.inl i) ∧
            ∀ s, Z (.inl (i, s)) → x (.inl (i, s)) = 0) ∧
          ∀ e, x (.inr e) = t (.inr e) ∧ (Z (.inr e) → x (.inr e) = 0)) := by
    intro x
    constructor
    · rintro ⟨⟨⟨hP, -⟩, hZ⟩, ht⟩
      subst ht
      exact ⟨fun i => ⟨hP i, rfl, fun s hs => hZ _ hs⟩, fun e => ⟨rfl, hZ _⟩⟩
    · rintro ⟨h1, h2⟩
      have ht : deletedCoordinates x = t := by
        funext j
        cases j with
        | inl i => exact (h1 i).2.1
        | inr e => exact (h2 e).1
      refine ⟨⟨⟨fun i => (h1 i).1, ht ▸ hD⟩, fun c hc => ?_⟩, ht⟩
      cases c with
      | inl a => exact (h1 a.1).2.2 a.2 hc
      | inr e => exact (h2 e).2 hc
  have hprod : (Finset.univ.filter fun x : (ι × Fin 3) ⊕ E → ZMod 3 =>
      (∀ i, PuncturedTetracode (fun s => x (.inl (i, s))) ∧
        deletedCoordinate (fun s => x (.inl (i, s))) = t (.inl i) ∧
        ∀ s, Z (.inl (i, s)) → x (.inl (i, s)) = 0) ∧
      ∀ e, x (.inr e) = t (.inr e) ∧ (Z (.inr e) → x (.inr e) = 0)).card =
      (∏ i, (Finset.univ.filter fun u : Fin 3 → ZMod 3 => PuncturedTetracode u ∧
        deletedCoordinate u = t (.inl i) ∧ ∀ s, Z (.inl (i, s)) → u s = 0).card) *
      (Finset.univ.filter fun z : E → ZMod 3 =>
        ∀ e, z e = t (.inr e) ∧ (Z (.inr e) → z e = 0)).card := by
    rw [← card_filter_curry (fun (i : ι) (u : Fin 3 → ZMod 3) => PuncturedTetracode u ∧
      deletedCoordinate u = t (.inl i) ∧ ∀ s, Z (.inl (i, s)) → u s = 0)]
    exact card_filter_sum (fun y : ι × Fin 3 → ZMod 3 => ∀ i,
      PuncturedTetracode (fun s => y (i, s)) ∧ deletedCoordinate (fun s => y (i, s)) = t (.inl i) ∧
        ∀ s, Z (.inl (i, s)) → y (i, s) = 0)
      (fun z : E → ZMod 3 => ∀ e, z e = t (.inr e) ∧ (Z (.inr e) → z e = 0))
  rw [(card_filter_iff key).trans hprod,
    card_filter_eq_vanish (fun e => t (.inr e)) fun e => Z (.inr e)]
  have hfac : ∀ i, (Finset.univ.filter fun u : Fin 3 → ZMod 3 =>
      PuncturedTetracode u ∧ deletedCoordinate u = t (.inl i) ∧
        ∀ s, Z (.inl (i, s)) → u s = 0).card =
      3 ^ (if (Finset.univ.filter fun s => Z (.inl (i, s))) = ∅ then 1 else 0) *
        (if 2 ≤ (Finset.univ.filter fun s => Z (.inl (i, s))).card → t (.inl i) = 0
          then 1 else 0) := by
    intro i
    rw [← card_puncturedTetracode]
    exact card_filter_iff fun u => by simp
  rw [Finset.prod_congr rfl fun i _ => hfac i, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, Fintype.prod_boole, Finset.sum_boole, Nat.cast_id]
  have hz : (Finset.univ.filter fun i =>
      (Finset.univ.filter fun s => Z (.inl (i, s))) = ∅).card =
      (Finset.univ.filter fun i => ∀ s, ¬ Z (.inl (i, s))).card :=
    card_filter_iff fun i => by simp [Finset.filter_eq_empty_iff]
  rw [hz, mul_assoc]
  congr 1
  by_cases hA : ∀ i, 2 ≤ (Finset.univ.filter fun s => Z (.inl (i, s))).card → t (.inl i) = 0
  · by_cases hB : ∀ e, Z (.inr e) → t (.inr e) = 0
    · have hAB : ∀ j, vanishingCoord Z j → t j = 0 := by
        intro j
        cases j with
        | inl i => exact hA i
        | inr e => exact hB e
      rw [ite_eq_left_of_eq_true _ _ (eq_true hA), ite_eq_left_of_eq_true _ _ (eq_true hB),
        ite_eq_left_of_eq_true _ _ (eq_true hAB), mul_one]
    · have hAB : ¬ ∀ j, vanishingCoord Z j → t j = 0 := fun h => hB fun e => h (.inr e)
      rw [ite_eq_right_of_eq_false _ _ (eq_false hB), ite_eq_right_of_eq_false _ _ (eq_false hAB),
        mul_zero]
  · have hAB : ¬ ∀ j, vanishingCoord Z j → t j = 0 := fun h => hA fun i => h (.inl i)
    rw [ite_eq_right_of_eq_false _ _ (eq_false hA), ite_eq_right_of_eq_false _ _ (eq_false hAB),
      zero_mul]

theorem card_preimageCode {ι E : Type} [Fintype ι] [DecidableEq ι] [Fintype E]
    [DecidableEq E] (D : (ι ⊕ E → ZMod 3) → Prop) [DecidablePred D]
    (Z : (ι × Fin 3) ⊕ E → Prop) [DecidablePred Z] :
    (Finset.univ.filter fun x => PreimageCode D x ∧ ∀ c, Z c → x c = 0).card =
      3 ^ (Finset.univ.filter fun i => ∀ s, ¬ Z (.inl (i, s))).card *
        (Finset.univ.filter fun t => D t ∧ ∀ j, vanishingCoord Z j → t j = 0).card := by
  have hmaps : Set.MapsTo deletedCoordinates
      ((Finset.univ.filter fun x => PreimageCode D x ∧ ∀ c, Z c → x c = 0 :
        Finset ((ι × Fin 3) ⊕ E → ZMod 3)) : Set ((ι × Fin 3) ⊕ E → ZMod 3))
      (Finset.univ.filter D : Finset (ι ⊕ E → ZMod 3)) := by
    intro x hx
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hx ⊢
    exact hx.1.2
  rw [Finset.card_eq_sum_card_fiberwise hmaps,
    Finset.sum_congr rfl fun t ht => card_preimageCode_fibre D Z t (Finset.mem_filter.mp ht).2,
    ← Finset.mul_sum]
  congr 1
  rw [Finset.sum_filter, Finset.card_filter]
  exact Finset.sum_congr rfl fun t _ => by rw [ite_and]

end B0067
