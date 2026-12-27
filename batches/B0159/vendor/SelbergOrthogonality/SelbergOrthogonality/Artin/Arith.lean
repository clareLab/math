module

public import SelbergOrthogonality.Artin.Psi

@[expose] public section

noncomputable section

open NumberField

namespace Selberg.Artin

instance : IsPrincipalIdealRing O := IsCyclotomicExtension.Rat.three_pid Eis

lemma intCast_injective : Function.Injective (Int.cast : ℤ → O) := Int.cast_injective

def tr (x : O) : ℤ := 2 * cx x - cy x

lemma add_σ (x : O) : x + σ x = (tr x : O) := by
  apply ext_coord
  · rw [cx_add, cx_σ, cx_intCast, tr]; ring
  · rw [cy_add, cy_σ, cy_intCast]; ring

lemma tr_intCast_mul (n : ℤ) (x : O) : tr (n * x) = n * tr x := by
  simp only [tr, cx_intCast_mul, cy_intCast_mul]; ring

lemma nf_one_add (D y : O) : nf (1 + D * y) = 1 + tr (D * y) + nf D * nf y := by
  apply intCast_injective
  rw [← mul_σ]
  push_cast
  rw [← add_σ, ← mul_σ, ← mul_σ]
  simp only [map_add, map_one, map_mul]
  ring

lemma nf_add (x y : O) : nf (x + y) = nf x + tr (x * σ y) + nf y := by
  apply intCast_injective
  rw [← mul_σ]
  push_cast
  rw [← add_σ, ← mul_σ, ← mul_σ]
  simp only [map_add, map_mul, σ_σ]
  ring

lemma cx_lam : cx lam = -1 := by
  rw [lam, cx_sub, cx_η, cx_one]; ring

lemma nf_lam : nf lam = 3 := by
  simp [nf, cx_lam, cy_lam]

lemma three_eq : (3 : O) = -(lam ^ 2 * η ^ 2) := by
  have h := lam_sq
  have e := η_cube
  linear_combination (η ^ 2) * h - 3 * e

lemma lam_dvd_three : lam ∣ (3 : O) := ⟨-(lam * η ^ 2), by rw [three_eq]; ring⟩

lemma lam_dvd_iff_three_dvd_nf (x : O) : lam ∣ x ↔ (3 : ℤ) ∣ nf x := by
  constructor
  · rintro ⟨y, rfl⟩
    rw [nf_mul, nf_lam]; exact dvd_mul_right 3 _
  · rintro ⟨k, hk⟩
    have h1 : lam ∣ x * σ x := by
      rw [mul_σ, hk]; push_cast; exact lam_dvd_three.mul_right _
    rcases lam_prime.dvd_or_dvd h1 with h | h
    · exact h
    · exact lam_dvd_σ_iff.mp h

lemma isCoprime_intCast_iff (m n : ℤ) : IsCoprime (m : O) (n : O) ↔ IsCoprime m n := by
  constructor
  · intro h
    rw [Int.isCoprime_iff_gcd_eq_one]
    by_contra hg
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hg
    have hpg : (p : ℤ) ∣ (m.gcd n : ℤ) := Int.natCast_dvd_natCast.mpr hpd
    obtain ⟨a, ha⟩ := hpg.trans (Int.gcd_dvd_left m n)
    obtain ⟨b, hb⟩ := hpg.trans (Int.gcd_dvd_right m n)
    obtain ⟨u, v, huv⟩ := h
    have hw : ((p : ℤ) : O) * (u * a + v * b) = 1 := by
      rw [← huv, ha, hb]; push_cast; ring
    have := congrArg nf hw
    rw [nf_mul, nf_intCast, show (1 : O) = ((1 : ℤ) : O) by simp, nf_intCast] at this
    have h1 : (p : ℤ) ^ 2 * nf (u * a + v * b) = 1 := by simpa using this
    have hp2 : (2 : ℤ) ≤ p := by exact_mod_cast hp.two_le
    have hw0 : 0 ≤ nf (u * a + v * b) := nf_nonneg _
    rcases hw0.lt_or_eq with hw1 | hw1
    · have : 1 ≤ nf (u * a + v * b) := by omega
      nlinarith [mul_nonneg (sub_nonneg.mpr this) (sq_nonneg (p : ℤ))]
    · rw [← hw1] at h1; simp at h1
  · intro h; exact h.intCast

lemma isCoprime_σ {x y : O} (h : IsCoprime x y) : IsCoprime (σ x) (σ y) := by
  obtain ⟨u, v, huv⟩ := h
  exact ⟨σ u, σ v, by rw [← map_mul, ← map_mul, ← map_add, huv, map_one]⟩

lemma isCoprime_iff_nf (x : O) (n : ℤ) : IsCoprime x (n : O) ↔ IsCoprime (nf x) n := by
  constructor
  · intro h
    have h2 : IsCoprime (σ x) (n : O) := by simpa [σ_intCast] using isCoprime_σ h
    have h3 : IsCoprime (x * σ x) (n : O) := h.mul_left h2
    rw [mul_σ] at h3
    exact (isCoprime_intCast_iff _ _).mp h3
  · intro h
    have h3 : IsCoprime (x * σ x) (n : O) := by
      rw [mul_σ]; exact (isCoprime_intCast_iff _ _).mpr h
    exact h3.of_mul_left_left

lemma isCoprime_lam_iff (x : O) : IsCoprime x lam ↔ ¬ lam ∣ x := by
  rw [isCoprime_comm]
  exact (Irreducible.coprime_iff_not_dvd lam_prime.irreducible)

lemma lam_pow_dvd_tr (b : ℕ) (z : O) : (3 : ℤ) ^ ((2 * b + 1 + 1) / 2) ∣ tr (lam ^ (2 * b + 1) * z) ∧
    (3 : ℤ) ^ b ∣ tr (lam ^ (2 * b) * z) := by
  have hpow : lam ^ (2 * b) = (((-3) ^ b : ℤ) : O) * η ^ b := by
    rw [pow_mul, lam_sq]; push_cast; ring
  have htrlam : ∀ w : O, (3 : ℤ) ∣ tr (lam * w) := by
    intro w
    refine ⟨-cx w, ?_⟩
    simp only [tr, cx_mul, cy_mul, cx_lam, cy_lam]; ring
  constructor
  · rw [show (2 * b + 1 + 1) / 2 = b + 1 by omega, pow_succ, show lam ^ (2 * b + 1) * z =
      (((-3) ^ b : ℤ) : O) * (lam * (η ^ b * z)) by rw [pow_succ, hpow]; ring, tr_intCast_mul]
    obtain ⟨k, hk⟩ := htrlam (η ^ b * z)
    rw [hk]
    exact ⟨(-1) ^ b * k, by rw [neg_pow]; ring⟩
  · rw [hpow, mul_assoc, tr_intCast_mul]
    exact ⟨(-1) ^ b * tr (η ^ b * z), by rw [neg_pow]; ring⟩

end Selberg.Artin
