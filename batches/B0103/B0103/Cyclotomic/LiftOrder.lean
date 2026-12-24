module

public import B0103.Cyclotomic.LiftDivisibility

@[expose] public section

namespace B0103

open Polynomial Finset

variable {p : ℕ}

noncomputable def liftFactor (p ℓ s m : ℕ) : ℤ[X] :=
  lowerFactor p ℓ * shiftedCyclotomic p (ℓ + s + 1) -
    upperFactor p ℓ s * shiftedCyclotomic p (ℓ + 1) * liftResidue p ℓ m

theorem liftMap_X_pow_of_le (hp : p.Prime) (ℓ s : ℕ) {m : ℕ} (hm : liftWeight p ℓ ≤ m) :
    liftMap p ℓ s (X ^ m) = X ^ (m - liftWeight p ℓ) * liftFactor p ℓ s m := by
  apply liftMap_eq_of_X_pow_mul hp
  rw [liftNumerator, liftReduction_X_pow, liftFactor, ← mul_assoc, ← pow_add,
    Nat.add_sub_cancel' hm]
  ring

theorem X_pow_dvd_liftMap_X_pow_of_lt (hp : p.Prime) (ℓ s : ℕ) {m : ℕ}
    (hm : m < liftWeight p ℓ) : X ^ m ∣ liftMap p ℓ s (X ^ m) := by
  obtain ⟨K, hK⟩ := X_pow_dvd_factor_difference hp ℓ s
  refine ⟨K, ?_⟩
  apply liftMap_eq_of_X_pow_mul hp
  rw [liftNumerator, liftReduction_X_pow, liftResidue_of_lt hp ℓ hm]
  linear_combination -(X ^ m) * hK

theorem eval_zero_liftFactor (hp : p.Prime) (ℓ s m : ℕ) :
    eval 0 (liftFactor p ℓ s m) = p * (1 - eval 0 (liftResidue p ℓ m)) := by
  rw [liftFactor, eval_sub, eval_mul, eval_mul, eval_mul, eval_zero_lowerFactor hp,
    eval_zero_upperFactor hp, eval_zero_shiftedCyclotomic hp (Nat.succ_pos _),
    eval_zero_shiftedCyclotomic hp (Nat.succ_pos _)]
  ring

theorem ringHom_eval_one {S : Type*} [CommRing S] (ψ : ℤ[X] →+* S) (Q : Polynomial ℤ[X]) :
    ψ (Q.eval 1) = (Q.map ψ).eval 1 := by
  rw [eval_map, ← map_one ψ, eval₂_hom]

theorem dvd_eval_zero_liftResidue (hp : p.Prime) (ℓ : ℕ) {m : ℕ} (hm : liftWeight p ℓ ≤ m) :
    (p : ℤ) ∣ eval 0 (liftResidue p ℓ m) := by
  set φ : ℤ[X] →+* ZMod p := (Int.castRingHom (ZMod p)).comp (evalRingHom 0) with hφ
  have hmap : (liftNodePolynomial p ℓ).map φ = X ^ liftWeight p ℓ := by
    rw [liftNodePolynomial, Polynomial.map_prod]
    have : ∀ u ∈ liftUnits p ℓ, (X - C (binomialQuotient (p * u))).map φ = X := by
      intro u _
      simp [hφ, eval_zero_binomialQuotient]
    rw [Finset.prod_congr rfl this, Finset.prod_const, card_liftUnits hp, liftWeight]
  have hzero : ((X ^ m : Polynomial ℤ[X]) %ₘ liftNodePolynomial p ℓ).map φ = 0 := by
    rw [map_modByMonic φ (liftNodePolynomial_monic ℓ), hmap, Polynomial.map_pow, map_X,
      (modByMonic_eq_zero_iff_dvd (monic_X_pow _)).2 (pow_dvd_pow X hm)]
  have h1 : φ (liftResidue p ℓ m) = 0 := by
    rw [liftResidue, ringHom_eval_one, hzero, eval_zero]
  have : NeZero p := ⟨hp.ne_zero⟩
  rw [hφ, RingHom.comp_apply, coe_evalRingHom, eq_intCast] at h1
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h1

theorem X_pow_dvd_of_monomials (T : ℤ[X] →+ ℤ[X]) (w : ℕ)
    (hT : ∀ μ, X ^ (μ - w) ∣ T (X ^ μ)) {lam : ℕ} {V : ℤ[X]} (hV : X ^ lam ∣ V) :
    X ^ (lam - w) ∣ T V := by
  rw [V.as_sum_support, map_sum]
  refine Finset.dvd_sum fun μ hμ => ?_
  have hle : lam ≤ μ := by
    by_contra h
    exact (mem_support_iff.1 hμ) ((X_pow_dvd_iff.1 hV) μ (by omega))
  rw [← smul_X_eq_monomial, map_zsmul, zsmul_eq_mul]
  exact dvd_mul_of_dvd_right ((pow_dvd_pow X (by omega)).trans (hT μ)) _

theorem coeff_of_monomials (T : ℤ[X] →+ ℤ[X]) (w : ℕ)
    (hT : ∀ μ, X ^ (μ - w) ∣ T (X ^ μ)) {lam : ℕ} (hw : w ≤ lam) {V : ℤ[X]}
    (hV : X ^ lam ∣ V) : (T V).coeff (lam - w) = V.coeff lam * (T (X ^ lam)).coeff (lam - w) := by
  conv_lhs => rw [V.as_sum_support, map_sum, finsetSum_coeff]
  have hterm : ∀ μ ∈ V.support, (T (monomial μ (V.coeff μ))).coeff (lam - w) =
      if μ = lam then V.coeff lam * (T (X ^ lam)).coeff (lam - w) else 0 := by
    intro μ hμ
    have hle : lam ≤ μ := by
      by_contra h
      exact (mem_support_iff.1 hμ) ((X_pow_dvd_iff.1 hV) μ (by omega))
    rw [← smul_X_eq_monomial, map_zsmul, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]
    split_ifs with h
    · subst h
      rfl
    · have hlt : lam - w < μ - w := by omega
      rw [(X_pow_dvd_iff.1 (hT μ)) _ hlt, mul_zero]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.1 h, zero_mul]

theorem X_pow_sub_liftWeight_dvd_liftMap_X_pow (hp : p.Prime) (ℓ s μ : ℕ) :
    X ^ (μ - liftWeight p ℓ) ∣ liftMapHom hp ℓ s (X ^ μ) := by
  rcases Nat.lt_or_ge μ (liftWeight p ℓ) with h | h
  · rw [Nat.sub_eq_zero_of_le h.le, pow_zero]
    exact one_dvd _
  · show _ ∣ liftMap p ℓ s (X ^ μ)
    rw [liftMap_X_pow_of_le hp ℓ s h]
    exact dvd_mul_right _ _

theorem X_pow_dvd_liftMap (hp : p.Prime) (ℓ s : ℕ) {lam : ℕ} {V : ℤ[X]} (hV : X ^ lam ∣ V) :
    X ^ (lam - liftWeight p ℓ) ∣ liftMap p ℓ s V :=
  X_pow_dvd_of_monomials (liftMapHom hp ℓ s) _ (X_pow_sub_liftWeight_dvd_liftMap_X_pow hp ℓ s) hV

theorem coeff_liftMap (hp : p.Prime) (ℓ s : ℕ) {lam : ℕ} (hw : liftWeight p ℓ ≤ lam) {V : ℤ[X]}
    (hV : X ^ lam ∣ V) :
    (liftMap p ℓ s V).coeff (lam - liftWeight p ℓ) =
      V.coeff lam * eval 0 (liftFactor p ℓ s lam) := by
  have h := coeff_of_monomials (liftMapHom hp ℓ s) _
    (X_pow_sub_liftWeight_dvd_liftMap_X_pow hp ℓ s) hw hV
  show (liftMapHom hp ℓ s V).coeff _ = _
  rw [h]
  congr 1
  show (liftMap p ℓ s (X ^ lam)).coeff _ = _
  rw [liftMap_X_pow_of_le hp ℓ s hw, coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self,
    coeff_zero_eq_eval_zero]

end B0103
