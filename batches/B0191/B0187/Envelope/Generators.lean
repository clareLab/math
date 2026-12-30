module

public import B0187.Envelope.Operators
public import B0187.Envelope.Valuation
public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import Mathlib.RingTheory.Adjoin.Basic

@[expose] public section

namespace B0187

noncomputable section

open Finsupp

universe u v

variable {A : Type u} [Ring A]

def parityProjection : Operator A :=
  diagonal fun y => if Even (twoAdicValuation y) then 1 else 0

def dyadicShift (β : ℕ → A) : Operator A :=
  weightedShift (fun y => 2 ^ (twoAdicValuation y + 1))
    (fun y => if IsShiftClass (twoAdicValuation y) y then β (twoAdicValuation y) else 0)

def residueProjection (m : ℕ) (x : ℤ) : Operator A :=
  diagonal fun y => if (2 : ℤ) ^ m ∣ y - x then 1 else 0

def envelopeGenerators (β : ℕ → A) : Set (Operator A) :=
  {translation 1, translation (-1), parityProjection, dyadicShift β}

def envelopeSubring (β : ℕ → A) : Subring (Operator A) :=
  Subring.closure (envelopeGenerators β)

def envelopeSubalgebra (k : Type v) [CommRing k] [Algebra k A] (β : ℕ → A) :
    Subalgebra k (Operator A) :=
  Algebra.adjoin k (envelopeGenerators β)

theorem envelopeSubring_le (k : Type v) [CommRing k] [Algebra k A] (β : ℕ → A) :
    envelopeSubring β ≤ (envelopeSubalgebra k β).toSubring :=
  Subring.closure_le.2 fun _ hx => Algebra.subset_adjoin hx

theorem sum_translation_conj (m : ℕ) (c : ℤ → A) :
    ∑ t ∈ Finset.range (2 ^ m), translation (t : ℤ) * diagonal c * translation (-(t : ℤ)) =
      diagonal fun y => ∑ t ∈ Finset.range (2 ^ m), c (y - t) := by
  simp only [translation_conj]
  rw [← map_sum]
  congr 1
  funext y
  simp

theorem diagonal_residue_sum (m : ℕ) (x : ℤ) :
    ∑ t ∈ Finset.range (2 ^ m), translation (t : ℤ) *
      diagonal (fun y => if (2 : ℤ) ^ m ∣ y - x then (1 : A) else 0) * translation (-(t : ℤ)) =
      1 := by
  rw [sum_translation_conj]
  have : (fun y : ℤ => ∑ t ∈ Finset.range (2 ^ m),
      (if (2 : ℤ) ^ m ∣ y - t - x then (1 : A) else 0)) = 1 := by
    funext y
    exact sum_residue_indicator m x y
  rw [this, map_one]

section Subring

variable (S : Subring (Operator A))

theorem translation_mem (h₁ : translation 1 ∈ S) (h₂ : translation (-1) ∈ S) (n : ℤ) :
    translation n ∈ S := by
  induction n using Int.induction_on with
  | zero => rw [translation_zero]; exact S.one_mem
  | succ n ih => rw [← translation_mul]; exact S.mul_mem ih h₁
  | pred n ih => rw [sub_eq_add_neg, ← translation_mul]; exact S.mul_mem ih h₂

theorem diagonal_shift_mem (h₁ : translation 1 ∈ S) (h₂ : translation (-1) ∈ S) (c : ℤ → A)
    (hc : diagonal c ∈ S) (n : ℤ) : diagonal (fun y => c (y - n)) ∈ S := by
  rw [← translation_conj]
  exact S.mul_mem (S.mul_mem (translation_mem S h₁ h₂ n) hc) (translation_mem S h₁ h₂ _)

theorem diagonal_zeroClass_mem (h₁ : translation 1 ∈ S) (h₂ : translation (-1) ∈ S)
    (hE : parityProjection ∈ S) (m : ℕ) :
    diagonal (fun y => if (2 : ℤ) ^ m ∣ 3 * y + 1 then (1 : A) else 0) ∈ S := by
  induction m with
  | zero =>
    have h : (fun y : ℤ => if (2 : ℤ) ^ 0 ∣ 3 * y + 1 then (1 : A) else 0) = 1 := by
      funext y
      simp
    rw [h, map_one]
    exact S.one_mem
  | succ m ih =>
    set P : ℤ → A := fun y => if (Even (twoAdicValuation y) ↔ Even m) then 1 else 0 with hPdef
    have hP : diagonal P ∈ S := by
      by_cases hm : Even m
      · have h : P = fun y => if Even (twoAdicValuation y) then 1 else 0 := by
          funext y
          simp [P, hm]
        rw [h]
        exact hE
      · have h : P = 1 - fun y => if Even (twoAdicValuation y) then 1 else 0 := by
          funext y
          by_cases h' : Even (twoAdicValuation y) <;> simp [P, hm, h']
        rw [h, map_sub, map_one]
        exact S.sub_mem S.one_mem hE
    have hP' : diagonal (fun y => P (y - -(2 : ℤ) ^ (m + 1))) ∈ S :=
      diagonal_shift_mem S h₁ h₂ P hP _
    have hfun : (fun y : ℤ => if (2 : ℤ) ^ (m + 1) ∣ 3 * y + 1 then (1 : A) else 0) =
        (fun y => if (2 : ℤ) ^ m ∣ 3 * y + 1 then (1 : A) else 0) *
          (1 - (P * fun y => P (y - -(2 : ℤ) ^ (m + 1)))) := by
      funext y
      simp only [Pi.mul_apply, Pi.sub_apply, Pi.one_apply, P, sub_neg_eq_add]
      by_cases hm : (2 : ℤ) ^ m ∣ 3 * y + 1
      · rw [ite_eq_left hm, one_mul, if_congr (pow_succ_dvd_iff_parity m y hm) rfl rfl]
        split_ifs <;> simp_all
      · rw [ite_eq_right hm, zero_mul,
          ite_eq_right fun h => hm ((pow_dvd_pow 2 (Nat.le_succ m)).trans h)]
    rw [hfun, map_mul, map_sub, map_one, map_mul]
    exact S.mul_mem ih (S.sub_mem S.one_mem (S.mul_mem hP hP'))

theorem residueProjection_mem (h₁ : translation 1 ∈ S) (h₂ : translation (-1) ∈ S)
    (hE : parityProjection ∈ S) (m : ℕ) (x : ℤ) : (residueProjection m x : Operator A) ∈ S := by
  obtain ⟨s, hs⟩ := exists_three_mul_of_residue m x
  have h : (fun y : ℤ => if (2 : ℤ) ^ m ∣ y - x then (1 : A) else 0) =
      fun y => (fun y : ℤ => if (2 : ℤ) ^ m ∣ 3 * y + 1 then (1 : A) else 0) (y - s) := by
    funext y
    exact if_congr (hs y) rfl rfl
  rw [residueProjection, h]
  exact diagonal_shift_mem S h₁ h₂ _ (diagonal_zeroClass_mem S h₁ h₂ hE m) s

theorem scalar_mul_shiftClass (β : ℕ → A) (e : ℕ) :
    scalar (β e) * diagonal (fun y => if IsShiftClass e y then (1 : A) else 0) =
      translation (-(2 ^ (e + 1))) * dyadicShift β *
        diagonal (fun y => if IsShiftClass e y then (1 : A) else 0) :=
  Operator.ext_single fun y => by
    by_cases h : IsShiftClass e y
    · have hv := twoAdicValuation_of_isShiftClass h
      simp [mul_apply_eq_comp, dyadicShift, h, hv]
    · simp [mul_apply_eq_comp, h]

theorem scalar_mem_of_generators (β : ℕ → A) (hgen : envelopeGenerators β ⊆ S) (e : ℕ) :
    scalar (β e) ∈ S := by
  have h₁ : translation 1 ∈ S := hgen (by simp [envelopeGenerators])
  have h₂ : translation (-1) ∈ S := hgen (by simp [envelopeGenerators])
  have hE : parityProjection ∈ S := hgen (by simp [envelopeGenerators])
  have hZ : dyadicShift β ∈ S := hgen (by simp [envelopeGenerators])
  obtain ⟨x, hx⟩ := exists_residue_of_three_mul (e + 2) (2 ^ e)
  have hsrc : (fun y => if IsShiftClass e y then (1 : A) else 0) =
      fun y => if (2 : ℤ) ^ (e + 2) ∣ y - x then (1 : A) else 0 := by
    funext y
    exact if_congr (hx y) rfl rfl
  have hloc : scalar (β e) * diagonal (fun y => if IsShiftClass e y then (1 : A) else 0) ∈ S := by
    rw [scalar_mul_shiftClass]
    refine S.mul_mem (S.mul_mem (translation_mem S h₁ h₂ _) hZ) ?_
    rw [hsrc]
    exact residueProjection_mem S h₁ h₂ hE (e + 2) x
  have hsum : scalar (β e) = ∑ t ∈ Finset.range (2 ^ (e + 2)), translation (t : ℤ) *
      (scalar (β e) * diagonal (fun y => if IsShiftClass e y then (1 : A) else 0)) *
        translation (-(t : ℤ)) := by
    simp only [← mul_assoc, translation_mul_scalar]
    simp only [mul_assoc, ← Finset.mul_sum]
    rw [hsrc]
    simp only [← mul_assoc]
    rw [diagonal_residue_sum, mul_one]
  rw [hsum]
  exact S.sum_mem fun t _ =>
    S.mul_mem (S.mul_mem (translation_mem S h₁ h₂ _) hloc) (translation_mem S h₁ h₂ _)

end Subring

theorem scalar_mem_envelopeSubring (β : ℕ → A) (hβ : Function.Surjective β) (a : A) :
    scalar a ∈ envelopeSubring β := by
  obtain ⟨e, rfl⟩ := hβ a
  exact scalar_mem_of_generators (envelopeSubring β) β Subring.subset_closure e

theorem scalar_mem_envelopeSubalgebra (k : Type v) [CommRing k] [Algebra k A] (β : ℕ → A)
    (hβ : Submodule.span k (Set.range β) = ⊤) (a : A) :
    scalar a ∈ envelopeSubalgebra k β := by
  have ha : a ∈ Submodule.span k (Set.range β) := hβ ▸ Submodule.mem_top
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨e, rfl⟩ := hx
    exact scalar_mem_of_generators (A := A) (envelopeSubalgebra k β).toSubring β
      (fun _ hy => Algebra.subset_adjoin hy) e
  | zero => rw [map_zero]; exact Subalgebra.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Subalgebra.add_mem _ hx hy
  | smul c x _ hx =>
    rw [← scalarAlgHom_apply (k := k), map_smul, scalarAlgHom_apply]
    exact Subalgebra.smul_mem _ hx c

end

end B0187
