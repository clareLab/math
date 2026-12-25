module

public import SelbergOrthogonality.FixedPoint.Local

@[expose] public section

noncomputable section

open Finset PowerSeries
open scoped ComplexConjugate

namespace Selberg.FixedPoint

theorem map_conj_inv {φ : PowerSeries ℂ} (h0 : constantCoeff φ ≠ 0) :
    PowerSeries.map (starRingEnd ℂ) φ⁻¹ = (PowerSeries.map (starRingEnd ℂ) φ)⁻¹ := by
  have h1 : constantCoeff (PowerSeries.map (starRingEnd ℂ) φ) ≠ 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply]
    exact (map_ne_zero _).mpr h0
  rw [eq_inv_iff_mul_eq_one h1, ← map_mul, PowerSeries.inv_mul_cancel φ h0, map_one]

theorem inv_real {φ : PowerSeries ℂ} (h0 : constantCoeff φ ≠ 0) (hr : ∀ n, (coeff n φ).im = 0)
    (n : ℕ) : (coeff n φ⁻¹).im = 0 := by
  have hφ : PowerSeries.map (starRingEnd ℂ) φ = φ := by
    ext m
    rw [coeff_map]
    exact Complex.conj_eq_iff_im.mpr (hr m)
  have h := congrArg (coeff n) (map_conj_inv h0)
  rw [hφ, coeff_map] at h
  exact Complex.conj_eq_iff_im.mp h

theorem eulerCoeff_real {P : ℕ → PowerSeries ℂ} (hP : ∀ p, p.Prime → ∀ k, (coeff k (P p)).im = 0)
    (n : ℕ) : (eulerCoeff P n).im = 0 := by
  by_cases hn : n = 0
  · subst hn
    simp
  rw [Boundary.eulerCoeff_apply_of_ne_zero P hn, Finsupp.prod]
  refine Finset.prod_induction _ (fun z : ℂ => z.im = 0) (fun a b ha hb => ?_) (by simp)
    (fun p hp => hP p (Nat.prime_of_mem_primeFactors (Nat.support_factorization n ▸ hp)) _)
  simp [Complex.mul_im, ha, hb]

theorem localCoeff_real {d : ℕ} {S : LocalData} {C₀ : ℝ} {L₀ L : ℕ} (hS : IsLocalData d S C₀ L₀)
    (hR : RealData S L₀) (hL : L₀ ≤ L) (ε : ℕ → ℤˣ) {c : ℕ → ℂ}
    (hc : ∀ p : ℕ, p.Prime → L ≤ p → Admissible p (c p))
    (hcr : ∀ p : ℕ, p.Prime → L ≤ p → (c p).im = 0) : RealCoeff (localCoeff S L ε c) := by
  intro n
  refine eulerCoeff_real (fun p hp k => ?_) n
  by_cases hpL : p < L
  · rw [ite_eq_left hpL]
    refine inv_real ?_ (fun m => hR.2.1 (ε p) p m hp) k
    rw [constantCoeff_signed, hS.constA p hp]
    exact one_ne_zero
  · rw [ite_eq_right hpL]
    have hpL' : L ≤ p := not_lt.mp hpL
    have hL₀ : L₀ ≤ p := hL.trans hpL'
    refine inv_real ?_ (fun m => ?_) k
    · rw [hS.constQ (ε p) p (c p) hp hL₀ (hc p hp hpL')]
      exact one_ne_zero
    · have h := hR.2.2 (ε p) p (c p) m hp hL₀ (hc p hp hpL')
      rw [Complex.conj_eq_iff_im.mpr (hcr p hp hpL')] at h
      exact Complex.conj_eq_iff_im.mp h.symm

end Selberg.FixedPoint
