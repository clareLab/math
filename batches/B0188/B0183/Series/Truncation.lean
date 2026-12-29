module

public import B0176.Series.Equivalences
public import Mathlib.RingTheory.TwoSidedIdeal.Basic
public import Mathlib.Data.Set.Finite.List
public import Mathlib.RingTheory.Nilpotent.Basic

@[expose] public section

open B0176 B0176.Series

noncomputable section

namespace B0183

namespace Series

universe u w

variable (k : Type u) [CommRing k] (X : Type w)

def lengthIdeal (n : ℕ) : TwoSidedIdeal (Series k X) :=
  TwoSidedIdeal.mk' {f | ∀ w : List X, w.length < n → f.coeff w = 0}
    (fun _ _ => rfl)
    (fun {f g} hf hg w hw => by rw [coeff_add, hf w hw, hg w hw, add_zero])
    (fun {f} hf w hw => by rw [coeff_neg, hf w hw, neg_zero])
    (fun {f g} hg w hw => by
      rw [coeff_mul]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [hg _ (by rw [List.length_drop]; omega), mul_zero])
    (fun {f g} hf w hw => by
      rw [coeff_mul]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [hf _ (by rw [List.length_take]; omega), zero_mul])

abbrev Truncated (n : ℕ) := (lengthIdeal k X n).ringCon.Quotient

variable {k X}

def truncate (n : ℕ) : Series k X →+* Truncated k X n := RingCon.mk' _

theorem truncate_eq_iff {n : ℕ} {f g : Series k X} :
    truncate n f = truncate n g ↔ ∀ w : List X, w.length < n → f.coeff w = g.coeff w := by
  change ((f : (lengthIdeal k X n).ringCon.Quotient) = g) ↔ _
  rw [RingCon.eq]
  change (∀ w : List X, w.length < n → (f - g).coeff w = 0) ↔ _
  simp only [coeff_sub, sub_eq_zero]

theorem truncate_surjective (n : ℕ) : Function.Surjective (truncate n : Series k X → _) :=
  Quotient.mk''_surjective

def ofWords (n : ℕ) (s : {w : List X // w.length < n} → k) : Series k X :=
  ⟨fun w => if h : w.length < n then s ⟨w, h⟩ else 0⟩

theorem finite_truncated [Finite k] [Finite X] (n : ℕ) : Finite (Truncated k X n) := by
  have : Finite {w : List X // w.length < n} := (List.finite_length_lt (α := X) n).to_subtype
  refine Finite.of_surjective (fun s => truncate n (ofWords n s)) fun q => ?_
  obtain ⟨f, rfl⟩ := truncate_surjective n q
  refine ⟨fun w => f.coeff w.1, truncate_eq_iff.mpr fun w hw => ?_⟩
  change (if h : w.length < n then f.coeff w else 0) = f.coeff w
  simp [hw]

theorem coeff_pow_eq_zero {f : Series k X} (hf : f.coeff [] = 0) :
    ∀ (m : ℕ) (w : List X), w.length < m → (f ^ m).coeff w = 0
  | 0, _, hw => absurd hw (Nat.not_lt_zero _)
  | m + 1, w, hw => by
    rw [pow_succ', coeff_mul]
    refine Finset.sum_eq_zero fun i hi' => ?_
    have hi'' := Finset.mem_range.mp hi'
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · rw [List.take_zero, hf, zero_mul]
    · rw [coeff_pow_eq_zero hf m _ (by rw [List.length_drop]; omega), mul_zero]

theorem isNilpotent_truncate {n : ℕ} {f : Series k X} (hf : f.coeff [] = 0) :
    IsNilpotent (truncate n f) := by
  refine ⟨n, ?_⟩
  rw [← map_pow, ← map_zero (truncate n), truncate_eq_iff]
  intro w hw
  rw [coeff_pow_eq_zero hf n w hw, coeff_zero]

theorem isUnit_one_add_truncate {n : ℕ} {f : Series k X} (hf : f.coeff [] = 0) :
    IsUnit (1 + truncate n f) :=
  (isNilpotent_truncate hf).isUnit_one_add

end Series

end B0183
