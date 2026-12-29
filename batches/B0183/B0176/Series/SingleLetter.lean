module

public import B0176.Series.Equivalences

@[expose] public section

noncomputable section

namespace B0176

open Finset

universe u v w

namespace Series

variable {B : Type u} {X : Type w}

theorem coeff_ofPowerSeries_replicate [Semiring B] (x : X) (p : PowerSeries B) (k : ℕ) :
    (ofPowerSeries x p).coeff (List.replicate k x) = PowerSeries.coeff k p := by
  simp [ofPowerSeries]

theorem coeff_ofPowerSeries_of_not [Semiring B] {x : X} (p : PowerSeries B) {w : List X}
    (hw : ¬ ∀ b ∈ w, b = x) : (ofPowerSeries x p).coeff w = 0 := by
  have h : w ≠ List.replicate w.length x := fun h => hw (List.eq_replicate_iff.mp h).2
  simp [ofPowerSeries, h]

theorem coeff_mul_replicate [Ring B] (f g : Series B X) (x : X) (n : ℕ) :
    (f * g).coeff (List.replicate n x) =
      ∑ i ∈ range (n + 1), f.coeff (List.replicate i x) * g.coeff (List.replicate (n - i) x) := by
  rw [coeff_mul, List.length_replicate]
  refine sum_congr rfl fun i hi => ?_
  have hi' : i ≤ n := by have := mem_range.mp hi; omega
  rw [List.take_replicate, List.drop_replicate, Nat.min_eq_left hi']

theorem eq_replicate_of_forall {x : X} {w : List X} (hw : ∀ b ∈ w, b = x) :
    w = List.replicate w.length x :=
  List.eq_replicate_iff.mpr ⟨rfl, hw⟩

section Ring

variable [Ring B]

theorem coeff_powerSeries_mul (p q : PowerSeries B) (n : ℕ) :
    PowerSeries.coeff n (p * q) =
      ∑ i ∈ range (n + 1), PowerSeries.coeff i p * PowerSeries.coeff (n - i) q := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

def ofPowerSeriesHom (x : X) : PowerSeries B →+* Series B X where
  toFun := ofPowerSeries x
  map_one' := by
    ext w
    by_cases hw : ∀ b ∈ w, b = x
    · rw [eq_replicate_of_forall hw, coeff_ofPowerSeries_replicate, PowerSeries.coeff_one,
        coeff_one, List.length_replicate]
    · rw [coeff_ofPowerSeries_of_not _ hw, coeff_one, ite_eq_right]
      intro h
      exact absurd (fun b hb => by simp [List.length_eq_zero_iff.mp h] at hb) hw
  map_mul' p q := by
    ext w
    by_cases hw : ∀ b ∈ w, b = x
    · rw [eq_replicate_of_forall hw, coeff_ofPowerSeries_replicate, coeff_mul_replicate,
        coeff_powerSeries_mul]
      simp only [coeff_ofPowerSeries_replicate]
    · rw [coeff_ofPowerSeries_of_not _ hw, coeff_mul]
      refine (sum_eq_zero fun i _ => ?_).symm
      by_cases h1 : ∀ b ∈ w.take i, b = x
      · have h2 : ¬ ∀ b ∈ w.drop i, b = x := by
          intro h2
          apply hw
          intro b hb
          rw [← List.take_append_drop i w, List.mem_append] at hb
          exact hb.elim (h1 b) (h2 b)
        rw [coeff_ofPowerSeries_of_not _ h2, mul_zero]
      · rw [coeff_ofPowerSeries_of_not _ h1, zero_mul]
  map_zero' := by
    ext w
    by_cases hw : ∀ b ∈ w, b = x
    · rw [eq_replicate_of_forall hw, coeff_ofPowerSeries_replicate, map_zero, coeff_zero]
    · rw [coeff_ofPowerSeries_of_not _ hw, coeff_zero]
  map_add' p q := by
    ext w
    by_cases hw : ∀ b ∈ w, b = x
    · rw [eq_replicate_of_forall hw, coeff_ofPowerSeries_replicate, map_add, coeff_add,
        coeff_ofPowerSeries_replicate, coeff_ofPowerSeries_replicate]
    · rw [coeff_ofPowerSeries_of_not _ hw, coeff_add, coeff_ofPowerSeries_of_not _ hw,
        coeff_ofPowerSeries_of_not _ hw, add_zero]

theorem ofPowerSeriesHom_apply (x : X) (p : PowerSeries B) :
    ofPowerSeriesHom x p = ofPowerSeries x p := rfl

def restrictToLetter (x : X) : Series B X →+* PowerSeries B where
  toFun f := PowerSeries.mk fun n => f.coeff (List.replicate n x)
  map_one' := by
    refine PowerSeries.ext fun n => ?_
    rw [PowerSeries.coeff_mk, coeff_one, PowerSeries.coeff_one, List.length_replicate]
  map_mul' f g := by
    refine PowerSeries.ext fun n => ?_
    rw [PowerSeries.coeff_mk, coeff_mul_replicate, coeff_powerSeries_mul]
    simp only [PowerSeries.coeff_mk]
  map_zero' := by
    refine PowerSeries.ext fun n => ?_
    rw [PowerSeries.coeff_mk, coeff_zero, map_zero]
  map_add' f g := by
    refine PowerSeries.ext fun n => ?_
    rw [PowerSeries.coeff_mk, coeff_add, map_add, PowerSeries.coeff_mk, PowerSeries.coeff_mk]

theorem coeff_restrictToLetter (x : X) (f : Series B X) (n : ℕ) :
    PowerSeries.coeff n (restrictToLetter x f) = f.coeff (List.replicate n x) :=
  PowerSeries.coeff_mk n (fun n => f.coeff (List.replicate n x))

theorem restrictToLetter_ofPowerSeries (x : X) (p : PowerSeries B) :
    restrictToLetter x (ofPowerSeries x p) = p := by
  refine PowerSeries.ext fun n => ?_
  rw [coeff_restrictToLetter, coeff_ofPowerSeries_replicate]

theorem ofPowerSeries_injective (x : X) :
    Function.Injective (ofPowerSeries (B := B) x) := fun p q h => by
  rw [← restrictToLetter_ofPowerSeries x p, h, restrictToLetter_ofPowerSeries]

end Ring

theorem map_ofPowerSeries {C' : Type v} [Ring B] [Ring C'] (f : B →+* C') (x : X)
    (p : PowerSeries B) : map f (ofPowerSeries x p) = ofPowerSeries x (PowerSeries.map f p) := by
  ext w
  by_cases hw : ∀ b ∈ w, b = x
  · show f ((ofPowerSeries x p).coeff w) = _
    rw [eq_replicate_of_forall hw, coeff_ofPowerSeries_replicate, coeff_ofPowerSeries_replicate,
      PowerSeries.coeff_map]
  · show f ((ofPowerSeries x p).coeff w) = _
    rw [coeff_ofPowerSeries_of_not _ hw, coeff_ofPowerSeries_of_not _ hw, map_zero]

end Series

end B0176
