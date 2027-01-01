module

public import B0198.RamifiedCharacters.Core.FirstPairsOn
public import B0198.RamifiedCharacters.Core.SupportSums
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

noncomputable section

namespace B0198.Moment

open B0198.Arithmetic B0198.Twists NumberField

theorem cell_eq_of_cellLogLog_eq {F : Type} [Field F] [NumberField F] {X : ℕ}
    (hb : 0 < bOf X) {p q : PrimeIdeal F} (hp : Real.exp (bOf X ^ 8) < primeNorm p)
    (hq : Real.exp (bOf X ^ 8) < primeNorm q) (e : cellLogLog X p = cellLogLog X q) :
    ⌊Real.log (primeNorm p / Real.exp (bOf X ^ 8)) / Real.log (1 + Real.exp (-bOf X))⌋ =
      ⌊Real.log (primeNorm q / Real.exp (bOf X ^ 8)) / Real.log (1 + Real.exp (-bOf X))⌋ := by
  set Z := Real.exp (bOf X ^ 8) with hZdef
  set ρ := 1 + Real.exp (-bOf X) with hρdef
  have hZ1 : 1 < Z := by
    rw [hZdef, ← Real.exp_zero]
    exact Real.exp_lt_exp.2 (pow_pos hb 8)
  have hZ0 : 0 < Z := by linarith
  have hρ1 : 1 < ρ := by
    have := Real.exp_pos (-bOf X)
    linarith
  have hlρ : 0 < Real.log ρ := Real.log_pos hρ1
  have hcell : ∀ x : ℝ, Z < x → 0 ≤ ⌊Real.log (x / Z) / Real.log ρ⌋ := fun x hx =>
    Int.floor_nonneg.2 (div_nonneg (Real.log_nonneg ((one_le_div hZ0).2 hx.le)) hlρ.le)
  have hval : ∀ x : PrimeIdeal F, Z < primeNorm x → cellLogLog X x =
      Real.log (Real.log (Z * ρ ^ ⌊Real.log (primeNorm x / Z) / Real.log ρ⌋)) := by
    intro x hx
    have hx' : ¬ primeNorm x ≤ Z := not_le.2 hx
    simp only [cellLogLog]
    exact ite_eq_right hx'
  have hgt : ∀ x : PrimeIdeal F, Z < primeNorm x →
      1 < Z * ρ ^ ⌊Real.log (primeNorm x / Z) / Real.log ρ⌋ := fun x hx =>
    one_lt_mul_of_lt_of_le hZ1 (one_le_zpow₀ hρ1.le (hcell _ hx))
  rw [hval p hp, hval q hq] at e
  have e1 := Real.log_injOn_pos (Set.mem_Ioi.2 (Real.log_pos (hgt p hp)))
    (Set.mem_Ioi.2 (Real.log_pos (hgt q hq))) e
  have e2 := Real.log_injOn_pos (Set.mem_Ioi.2 (by linarith [hgt p hp]))
    (Set.mem_Ioi.2 (by linarith [hgt q hq])) e1
  exact zpow_right_injective₀ (by linarith) hρ1.ne' (mul_left_cancel₀ hZ0.ne' e2)

variable {D : Datum}

theorem cellLogLog_injOn_regularSupports {X : ℕ} (hb : 0 < bOf X) {U : Finset (PrimeIdeal D.F)}
    (hU : U ∈ regularSupports D X) :
    Set.InjOn (cellLogLog X) {p | p ∈ U ∧ p ∈ largePrimes D X (supportTwist D U)} := by
  intro p hp q hq e
  rw [Set.mem_ofPred_eq, largePrimes_supportTwist hU.1] at hp hq
  obtain ⟨ξ, hreg⟩ := hU.2
  by_contra hne
  exact hreg.2.2.2.1 p ⟨hp.1, hp.2.2⟩ q ⟨hq.1, hq.2.2⟩ hne
    (cell_eq_of_cellLogLog_eq hb hp.2.2 hq.2.2 e)

open scoped Classical in
theorem offMatching_supportTwist_eq_sum (d : LowDatum D) {X : ℕ} (hb : 0 < bOf X)
    {U : Finset (PrimeIdeal D.F)} (hU : U ∈ regularSupports D X) {Dstar : ℝ} (hD : 0 < Dstar)
    (zS : Gal(D.L/D.F) → Residue D d.lattice 1 × ZMod 2) :
    offMatching d X (supportTwist D U) Dstar zS =
      ∑ p ∈ U, ∑ q ∈ U.erase p,
        firstPairTerm d X U (largePrimes D X (supportTwist D U)) Dstar zS p q := by
  rw [offMatching_eq_offMatchingOn, oddSupportFinset_supportTwist hU.1]
  exact offMatchingOn_eq_sum_firstPairTerm d X U _ hD zS (cellLogLog_injOn_regularSupports hb hU)

end B0198.Moment
