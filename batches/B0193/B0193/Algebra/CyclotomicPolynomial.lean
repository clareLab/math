module

public import B0193.Statements.Main
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.RingTheory.Polynomial.Eisenstein.IsIntegral
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval

@[expose] public section

namespace B0193

open Polynomial IsLocalRing

noncomputable def translatedCyclotomic (p n : ℕ) [Fact p.Prime] : Polynomial (PadicInt p) :=
  (cyclotomic (p ^ (n + 1)) (PadicInt p)).comp (X + 1)

theorem translated_monic (p n : ℕ) [Fact p.Prime] : (translatedCyclotomic p n).Monic := by
  unfold translatedCyclotomic
  rw [show (X + 1 : Polynomial (PadicInt p)) = X + C 1 by simp]
  exact (cyclotomic.monic _ _).comp (monic_X_add_C 1) (by simp)

theorem translated_degree (p n : ℕ) [hp : Fact p.Prime] :
    (translatedCyclotomic p n).natDegree = p ^ n * (p - 1) := by
  rw [translatedCyclotomic, natDegree_comp, natDegree_cyclotomic,
    Nat.totient_prime_pow hp.out (Nat.succ_pos n)]
  simp

theorem translated_irreducible (p n : ℕ) [hp : Fact p.Prime] :
    Irreducible (translatedCyclotomic p n) := by
  let R := PadicInt p
  let f := translatedCyclotomic p n
  have hm := translated_monic p n
  have he : f.IsEisensteinAt (maximalIdeal R) := by
    refine ⟨?_, ?_, ?_⟩
    · change (translatedCyclotomic p n).leadingCoeff ∉ _
      rw [hm.leadingCoeff]
      exact Ideal.one_notMem _
    · intro k hk
      let g := (cyclotomic (p ^ (n + 1)) ℤ).comp (X + 1)
      let φ := Int.castRingHom R
      have heq : f = g.map φ := by
        simp [g, f, translatedCyclotomic, Polynomial.map_comp, map_cyclotomic, R]
      rw [heq] at hk ⊢
      rw [coeff_map]
      have h := (cyclotomic_prime_pow_comp_X_add_one_isEisensteinAt p n).mem
        (lt_of_lt_of_le hk natDegree_map_le)
      have hh := Ideal.mem_map_of_mem φ (show g.coeff k ∈ Ideal.span {(p : ℤ)} from h)
      rw [Ideal.map_span, Set.image_singleton, map_natCast] at hh
      rw [PadicInt.maximalIdeal_eq_span_p]
      exact hh
    · unfold f translatedCyclotomic R
      rw [coeff_zero_eq_eval_zero, eval_comp, eval_add, eval_X, eval_one, zero_add,
        eval_one_cyclotomic_prime_pow, PadicInt.maximalIdeal_eq_span_p,
        Ideal.span_singleton_pow, Ideal.mem_span_singleton, sq]
      intro h
      have hp0 : (p : PadicInt p) ≠ 0 := PadicInt.prime_p.ne_zero
      have h1 : (p : PadicInt p) ∣ 1 := (mul_dvd_mul_iff_left hp0).mp (by rwa [mul_one])
      exact PadicInt.p_nonunit (isUnit_iff_dvd_one.mpr h1)
  apply he.irreducible (by infer_instance) hm.isPrimitive
  rw [translated_degree]
  exact Nat.mul_pos (pow_pos hp.out.pos _) (Nat.sub_pos_of_lt hp.out.one_lt)

theorem eval_translated (p n : ℕ) [hp : Fact p.Prime] {R : Type} [CommRing R]
    [Algebra (PadicInt p) R] (x : R) :
    aeval (x - 1) (translatedCyclotomic p n) = cyclotomicValue p n x := by
  rw [translatedCyclotomic, aeval_comp, map_add, aeval_X, map_one, sub_add_cancel,
    cyclotomic_prime_pow_eq_geom_sum hp.out]
  simp only [map_sum, map_pow, aeval_X, cyclotomicValue, pow_mul]

end B0193
