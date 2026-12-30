module

public import B0193.Statements.Main

public section

namespace B0193

theorem scalar_action_power {p d : ℕ} [Fact p.Prime] {M R : Type} [AddCommGroup M]
    [Module (PadicInt p) M] [CommRing R] [Module R M]
    (ρ : Multiplicative (Fin d → PadicInt p) →* Module.End (PadicInt p) M)
    (v : Fin d → PadicInt p) (r : R) (h : ∀ x : M, ρ (.ofAdd v) x = r • x)
    (n : ℕ) (x : M) : ρ (.ofAdd (n • v)) x = r ^ n • x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [succ_nsmul', ofAdd_add, map_mul, mul_apply_eq_comp, h, ih, pow_succ', mul_smul]

theorem integral_action : Statements.IntegralAction := by
  intro p d hp M _ _ _ ρ h i a
  constructor
  · funext j
    by_cases hij : i = j
    · subst j
      simp [integralExponent, exponentVector]
    · simp [integralExponent, exponentVector, hij, Ne.symm hij]
  let e : Fin d → Fin d → PadicInt p := fun l => Pi.single l 1
  let t : Fin d → Series p d := fun l => 1 + MvPowerSeries.X l
  have he : integralExponent p i a = e i + ∑ l, (p * a l) • e l := by
    funext j
    simp [integralExponent, e, Finset.sum_apply, Pi.single_apply, nsmul_eq_mul, eq_comm]
  have hs (s : Finset (Fin d)) (x : M) :
      ρ (.ofAdd (∑ l ∈ s, (p * a l) • e l)) x = (∏ l ∈ s, t l ^ (p * a l)) • x := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert l s hl ih =>
      rw [Finset.sum_insert hl, ofAdd_add, map_mul, mul_apply_eq_comp,
        scalar_action_power ρ (e l) (t l) (h l), ih, Finset.prod_insert hl, mul_smul]
  intro x
  rw [he, ofAdd_add, map_mul, mul_apply_eq_comp, hs, generatorProduct, mul_smul]
  exact h i _

end B0193
