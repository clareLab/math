module

public import SelbergDefinitions.Artin.Conductor
public import SelbergOrthogonality.Artin.Coeff
public import SelbergOrthogonality.Artin.Witness
public import Mathlib.NumberTheory.DirichletCharacter.Bounds

@[expose] public section

noncomputable section

open NumberField

namespace Selberg.Artin

def fc (q : ℕ) : O := lam ^ aexp q * (qc q : O)

def cc {q : ℕ} (χ : DirichletCharacter ℂ q) (x : O) : ℂ := ψ x * χ (nf x : ZMod q)

lemma q_eq (q : ℕ) : 3 ^ e3 q * qc q = q := Nat.ordProj_mul_ordCompl_eq_self q 3

lemma not_three_dvd_qc {q : ℕ} (hq : q ≠ 0) : ¬ 3 ∣ qc q := by
  have := Nat.coprime_ordCompl Nat.prime_three hq
  intro h
  have h1 := Nat.Coprime.coprime_dvd_right h this
  simp at h1

lemma qc_pos {q : ℕ} (hq : q ≠ 0) : 0 < qc q := by
  rcases Nat.eq_zero_or_pos (qc q) with h | h
  · have := q_eq q; rw [h, mul_zero] at this; omega
  · exact h

lemma four_le_aexp (q : ℕ) : 4 ≤ aexp q := by
  unfold aexp; split_ifs with h <;> omega

lemma e3_le_aexp (q : ℕ) : e3 q ≤ aexp q := by
  unfold aexp; split_ifs with h <;> omega

lemma tr_lam_four (w : O) : (9 : ℤ) ∣ tr (lam ^ 4 * w) := by
  rw [lam_pow_four, show (9 : O) * η ^ 2 * w = ((9 : ℤ) : O) * (η ^ 2 * w) by push_cast; ring,
    tr_intCast_mul]
  exact dvd_mul_right _ _

lemma three_pow_dvd_tr (q : ℕ) (w : O) : (3 : ℤ) ^ e3 q ∣ tr (lam ^ aexp q * w) := by
  unfold aexp
  split_ifs with h
  · exact (pow_dvd_pow 3 h).trans (by simpa using tr_lam_four w)
  · have h1 := (lam_pow_dvd_tr (e3 q - 1) w).1
    rwa [show 2 * (e3 q - 1) + 1 = 2 * e3 q - 1 by omega,
      show (2 * e3 q - 1 + 1) / 2 = e3 q by omega] at h1

lemma nine_dvd_lam_pow (q : ℕ) : (9 : O) ∣ lam ^ aexp q := by
  have h4 := four_le_aexp q
  refine ⟨η ^ 2 * lam ^ (aexp q - 4), ?_⟩
  rw [show aexp q = 4 + (aexp q - 4) by omega, pow_add, lam_pow_four,
    show 4 + (aexp q - 4) - 4 = aexp q - 4 by omega]
  ring

lemma σ_lam_pow (n : ℕ) : σ (lam ^ n) = lam ^ n * (-η ^ 2) ^ n := by
  rw [map_pow, σ_lam, mul_pow]

lemma σ_natCast (n : ℕ) : σ (n : O) = n := by
  rw [show (n : O) = ((n : ℤ) : O) by simp, σ_intCast]

lemma q_dvd_nf_sub (q : ℕ) (x y : O) :
    (q : ℤ) ∣ nf (x + fc q * y) - nf x := by
  rw [nf_add, show nf x + tr (x * σ (fc q * y)) + nf (fc q * y) - nf x =
    tr (x * σ (fc q * y)) + nf (fc q * y) by ring]
  have hq : (q : ℤ) = 3 ^ e3 q * qc q := by exact_mod_cast (q_eq q).symm
  rw [hq]
  apply dvd_add
  · have : x * σ (fc q * y) = ((qc q : ℤ) : O) * (lam ^ aexp q * ((-η ^ 2) ^ aexp q * x * σ y)) := by
      simp only [fc, map_mul, σ_lam_pow, σ_natCast]; push_cast; ring
    rw [this, tr_intCast_mul, mul_comm ((3 : ℤ) ^ e3 q)]
    exact mul_dvd_mul_left _ (three_pow_dvd_tr q _)
  · rw [fc, nf_mul, nf_mul, nf_pow, nf_lam, show ((qc q : ℕ) : O) = (((qc q : ℕ) : ℤ) : O) by simp,
      nf_intCast]
    exact ⟨3 ^ (aexp q - e3 q) * qc q * nf y, by
      rw [show aexp q = e3 q + (aexp q - e3 q) by have := e3_le_aexp q; omega, pow_add]
      simp only [Nat.add_sub_cancel_left]; ring⟩

lemma cc_periodic {q : ℕ} (χ : DirichletCharacter ℂ q) (x y : O) :
    cc χ (x + fc q * y) = cc χ x := by
  unfold cc
  congr 1
  · exact ψ_eq_of_sub_dvd (by
      rw [add_sub_cancel_left, fc, mul_assoc]; exact dvd_mul_of_dvd_left (nine_dvd_lam_pow q) _)
  · congr 1
    exact ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mpr (q_dvd_nf_sub q x y)).symm

lemma cc_mul {q : ℕ} (χ : DirichletCharacter ℂ q) (x y : O) : cc χ (x * y) = cc χ x * cc χ y := by
  simp only [cc, ψ_mul, nf_mul, Int.cast_mul, map_mul]; ring

lemma nf_one : nf (1 : O) = 1 := by simp [nf, cx_one, cy_one]

lemma cc_one {q : ℕ} (χ : DirichletCharacter ℂ q) : cc χ 1 = 1 := by
  simp [cc, ψ_one, nf_one]

lemma norm_cc_le {q : ℕ} (χ : DirichletCharacter ℂ q) (x : O) : ‖cc χ x‖ ≤ 1 := by
  rw [cc, norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (norm_ψ_le x)).trans (χ.norm_le_one _)

end Selberg.Artin
