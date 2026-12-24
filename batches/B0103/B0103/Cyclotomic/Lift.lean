module

public import B0103.Cyclotomic.RemainderDivisibility
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.RingTheory.Polynomial.Eisenstein.IsIntegral

@[expose] public section

namespace B0103

open Polynomial Finset

variable {p : ℕ}

def liftUnits (p ℓ : ℕ) : Finset ℕ :=
  (Icc 1 (p ^ (ℓ + 1))).filter fun u => ¬ p ∣ u

noncomputable def liftNodePolynomial (p ℓ : ℕ) : Polynomial ℤ[X] :=
  ∏ u ∈ liftUnits p ℓ, (X - C (binomialQuotient (p * u)))

noncomputable def liftResidue (p ℓ m : ℕ) : ℤ[X] :=
  ((X ^ m : Polynomial ℤ[X]) %ₘ liftNodePolynomial p ℓ).eval 1

noncomputable def liftReduction (p ℓ : ℕ) : ℤ[X] →+ ℤ[X] where
  toFun B := B.sum fun m c => C c * (X ^ m * liftResidue p ℓ m)
  map_zero' := Polynomial.sum_zero_index _
  map_add' B D := Polynomial.sum_add_index _ _ _ (fun _ => by simp)
    (fun _ _ _ => by rw [C_add, add_mul])

theorem card_liftUnits (hp : p.Prime) (ℓ : ℕ) : (liftUnits p ℓ).card = (p - 1) * p ^ ℓ := by
  have h1 := Finset.card_filter_add_card_filter_not (s := Icc 1 (p ^ (ℓ + 1)))
    (fun u => p ∣ u)
  have h2 : ((Icc 1 (p ^ (ℓ + 1))).filter fun u => p ∣ u).card = p ^ ℓ := by
    have hIcc : Icc 1 (p ^ (ℓ + 1)) = Ioc 0 (p ^ (ℓ + 1)) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_Ioc]
      omega
    rw [hIcc,
      Nat.Ioc_filter_dvd_card_eq_div, pow_succ, Nat.mul_div_cancel _ hp.pos]
  have h3 : p ^ (ℓ + 1) = (p - 1) * p ^ ℓ + p ^ ℓ := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hp.one_le, pow_succ']
  rw [h2, Nat.card_Icc] at h1
  unfold liftUnits
  omega

theorem liftNodePolynomial_monic (ℓ : ℕ) : (liftNodePolynomial p ℓ).Monic :=
  monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _

theorem natDegree_liftNodePolynomial (hp : p.Prime) (ℓ : ℕ) :
    (liftNodePolynomial p ℓ).natDegree = (p - 1) * p ^ ℓ := by
  rw [liftNodePolynomial, natDegree_prod_of_monic _ _ fun _ _ => monic_X_sub_C _]
  simp [card_liftUnits hp]

theorem liftReduction_monomial (ℓ m : ℕ) (c : ℤ) :
    liftReduction p ℓ (monomial m c) = C c * (X ^ m * liftResidue p ℓ m) := by
  show (monomial m c).sum (fun m c => C c * (X ^ m * liftResidue p ℓ m)) = _
  rw [sum_monomial_index]
  simp

theorem liftReduction_X_pow (ℓ m : ℕ) : liftReduction p ℓ (X ^ m) = X ^ m * liftResidue p ℓ m := by
  have h := liftReduction_monomial (p := p) ℓ m 1
  rwa [C_1, one_mul, ← X_pow_eq_monomial] at h

theorem liftResidue_of_lt (hp : p.Prime) (ℓ : ℕ) {m : ℕ} (hm : m < (p - 1) * p ^ ℓ) :
    liftResidue p ℓ m = 1 := by
  rw [liftResidue, (modByMonic_eq_self_iff (liftNodePolynomial_monic ℓ)).2, eval_pow, eval_X,
    one_pow]
  rw [degree_eq_natDegree (liftNodePolynomial_monic (p := p) ℓ).ne_zero,
    natDegree_liftNodePolynomial hp, degree_X_pow]
  exact_mod_cast hm

theorem liftReduction_eq (ℓ : ℕ) (B : ℤ[X]) :
    liftReduction p ℓ B =
      ((aeval (C X * X : Polynomial ℤ[X]) B) %ₘ liftNodePolynomial p ℓ).eval 1 := by
  induction B using Polynomial.induction_on' with
  | add f g hf hg => rw [map_add, hf, hg, map_add, add_modByMonic, eval_add]
  | monomial m c =>
    rw [← smul_X_eq_monomial, map_zsmul, map_zsmul (aeval (R := ℤ) (C X * X : Polynomial ℤ[X])),
      ← modByMonicHom_apply, map_zsmul, modByMonicHom_apply, eval_smul]
    congr 1
    rw [liftReduction_X_pow, map_pow, aeval_X, mul_pow, ← C_pow, ← smul_eq_C_mul, smul_modByMonic,
      eval_smul, smul_eq_mul, liftResidue]

theorem X_pow_dvd_sub_liftReduction (hp : p.Prime) (ℓ : ℕ) (B : ℤ[X]) :
    X ^ ((p - 1) * p ^ ℓ) ∣ B - liftReduction p ℓ B := by
  induction B using Polynomial.induction_on' with
  | add f g hf hg =>
    rw [map_add, add_sub_add_comm]
    exact dvd_add hf hg
  | monomial m c =>
    rw [liftReduction_monomial, ← C_mul_X_pow_eq_monomial, ← mul_sub, ← mul_one (X ^ m),
      mul_assoc, ← mul_sub, one_mul]
    rcases Nat.lt_or_ge m ((p - 1) * p ^ ℓ) with h | h
    · rw [liftResidue_of_lt hp ℓ h, sub_self, mul_zero, mul_zero]
      exact dvd_zero _
    · exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (pow_dvd_pow X h) _) _

end B0103
