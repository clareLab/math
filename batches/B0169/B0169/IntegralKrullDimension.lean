module

public import Mathlib.RingTheory.Ideal.HasGoingUp
public import Mathlib.RingTheory.Ideal.GoingUp
public import Mathlib.RingTheory.KrullDimension.Basic

@[expose] public section

namespace B0169

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B] [Algebra.IsIntegral A B]

theorem ringKrullDim_le_of_isIntegral : ringKrullDim B ≤ ringKrullDim A := by
  refine Order.krullDim_le_of_strictMono (PrimeSpectrum.comap (algebraMap A B)) ?_
  intro P Q h
  have h' : P.asIdeal < Q.asIdeal := h
  exact Ideal.IsIntegral.under_lt_under (R := A) h'

theorem ringKrullDim_le_of_isIntegral_of_injective (h : Function.Injective (algebraMap A B)) :
    ringKrullDim A ≤ ringKrullDim B := by
  refine iSup_le fun l => ?_
  have hbot : (⊥ : Ideal B).under A ≤ l.head.asIdeal := by
    intro x hx
    rw [Ideal.under, Ideal.mem_comap, Ideal.mem_bot] at hx
    rw [show x = 0 from h (by rw [hx, map_zero])]
    exact Ideal.zero_mem _
  obtain ⟨P, -, hP, hPover⟩ := Ideal.exists_ideal_over_prime_of_isIntegral l.head.asIdeal ⊥ hbot
  have : P.LiesOver l.head.asIdeal := ⟨hPover.symm⟩
  obtain ⟨L, hlen, -, -⟩ := Ideal.exists_ltSeries_of_hasGoingUp l P
  rw [← hlen]
  exact Order.LTSeries.length_le_krullDim L

theorem ringKrullDim_eq_of_isIntegral_of_injective (h : Function.Injective (algebraMap A B)) :
    ringKrullDim B = ringKrullDim A :=
  le_antisymm ringKrullDim_le_of_isIntegral (ringKrullDim_le_of_isIntegral_of_injective h)

end B0169
