module

public import SelbergDefinitions.Artin.Psi
public import SelbergOrthogonality.Artin.Eisenstein
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal

@[expose] public section

noncomputable section

open NumberField

open scoped Classical

namespace Selberg.Artin

lemma lam_sq : lam ^ 2 = -3 * η := by
  unfold lam; linear_combination η_sq

lemma lam_pow_four : lam ^ 4 = 9 * η ^ 2 := by
  rw [show lam ^ 4 = (lam ^ 2) ^ 2 by ring, lam_sq]; ring

lemma lam_prime : Prime lam := by
  have := hζ.zeta_sub_one_prime'
  simpa [lam, η] using this

lemma nine_dvd_pow_six_sub_one {a : O} (h : ¬ lam ∣ a) : (9 : O) ∣ a ^ 6 - 1 := by
  have h' : ¬ hζ.toInteger - 1 ∣ a := by simpa [lam, η] using h
  have key := IsCyclotomicExtension.Rat.Three.lambda_pow_four_dvd_cube_sub_one_or_add_one_of_lambda_not_dvd hζ h'
  have e : (hζ.toInteger - 1) ^ 4 = 9 * η ^ 2 := by simpa [lam, η] using lam_pow_four
  rw [e] at key
  have h6 : a ^ 6 - 1 = (a ^ 3 - 1) * (a ^ 3 + 1) := by ring
  rcases key with k | k
  · rw [h6]; exact (dvd_trans (dvd_mul_right 9 _) k).mul_right _
  · rw [h6]; exact (dvd_trans (dvd_mul_right 9 _) k).mul_left _

lemma U_spec {a : O} (h : ¬ lam ∣ a) : a ^ 6 - 1 = 9 * U a := by
  have h9 := nine_dvd_pow_six_sub_one h
  rw [U, dite_eq_left h9]; exact h9.choose_spec

lemma nine_ne_zero : (9 : O) ≠ 0 := by
  intro h
  have : ((9 : ℤ) : O) = 0 := by exact_mod_cast h
  have := (Int.cast_eq_zero (α := O)).mp this
  norm_num at this

lemma U_unique {a V : O} (h : ¬ lam ∣ a) (hV : a ^ 6 - 1 = 9 * V) : U a = V := by
  have := (U_spec h).symm.trans hV
  exact mul_left_cancel₀ nine_ne_zero this

lemma lam_dvd_mul {a b : O} : lam ∣ a * b ↔ lam ∣ a ∨ lam ∣ b :=
  ⟨lam_prime.dvd_or_dvd, fun h => h.elim (fun h => h.mul_right _) (fun h => h.mul_left _)⟩

lemma T_mul {a b : O} (ha : ¬ lam ∣ a) (hb : ¬ lam ∣ b) : T (a * b) = T a + T b := by
  have hab : ¬ lam ∣ a * b := by rw [lam_dvd_mul]; tauto
  have e : U (a * b) = U a + U b + 9 * (U a * U b) := by
    apply U_unique hab
    have h1 := U_spec ha
    have h2 := U_spec hb
    have : a ^ 6 = 1 + 9 * U a := by linear_combination h1
    have : b ^ 6 = 1 + 9 * U b := by linear_combination h2
    calc (a * b) ^ 6 - 1 = a ^ 6 * b ^ 6 - 1 := by ring
      _ = (1 + 9 * U a) * (1 + 9 * U b) - 1 := by rw [‹a ^ 6 = _›, ‹b ^ 6 = _›]
      _ = 9 * (U a + U b + 9 * (U a * U b)) := by ring
  unfold T
  rw [e, cy_add, cy_add, show (9 : O) = ((9 : ℤ) : O) by norm_num, cy_intCast_mul]
  push_cast
  rw [show (9 : ZMod 3) = 0 by decide]
  ring

lemma ψ_mul (a b : O) : ψ (a * b) = ψ a * ψ b := by
  by_cases ha : lam ∣ a
  · simp [ψ, ha, ha.mul_right b]
  by_cases hb : lam ∣ b
  · simp [ψ, hb, hb.mul_left a]
  have hab : ¬ lam ∣ a * b := by rw [lam_dvd_mul]; tauto
  simp only [ψ, ite_eq_right ha, ite_eq_right hb, ite_eq_right hab, T_mul ha hb, neg_add, AddChar.map_add_eq_mul]

lemma ψ_eq_zero {a : O} : ψ a = 0 ↔ lam ∣ a := by
  unfold ψ
  split_ifs with h
  · simp [h]
  · simp only [h, iff_false]
    intro h0
    have h1 : ‖ZMod.stdAddChar (N := 3) (-T a)‖ = 1 := by simp [ZMod.stdAddChar_apply]
    rw [h0, norm_zero] at h1
    exact zero_ne_one h1

lemma norm_ψ_of_not_dvd {a : O} (h : ¬ lam ∣ a) : ‖ψ a‖ = 1 := by
  simp [ψ, h, ZMod.stdAddChar_apply]

lemma norm_ψ_le (a : O) : ‖ψ a‖ ≤ 1 := by
  by_cases h : lam ∣ a
  · simp [ψ, h]
  · rw [norm_ψ_of_not_dvd h]

lemma ψ_one : ψ 1 = 1 := by
  have h1 : ¬ lam ∣ 1 := lam_prime.not_dvd_one
  have : U 1 = 0 := U_unique h1 (by ring)
  simp [ψ, h1, T, this, (coord_of 0 0 (by simp) : cx (0 : O) = 0 ∧ cy (0 : O) = 0).2]

lemma T_of_pow_six {a : O} (ha : ¬ lam ∣ a) (h : a ^ 6 = 1) : T a = 0 := by
  have : U a = 0 := U_unique ha (by rw [h]; ring)
  simp [T, this, (coord_of 0 0 (by simp) : cx (0 : O) = 0 ∧ cy (0 : O) = 0).2]

lemma unit_pow_six (u : Oˣ) : (u : O) ^ 6 = 1 := by
  have hmem := IsCyclotomicExtension.Rat.Three.Units.mem hζ u
  have e : ((IsPrimitiveRoot.isUnit (hζ.toInteger_isPrimitiveRoot) (by decide)).unit : O) = η := rfl
  have e3 := η_cube
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with h | h | h | h | h | h <;> rw [h] <;> push_cast [e] <;>
    first | ring1 | linear_combination (η ^ 3 + 1) * e3 |
      linear_combination (η ^ 9 + η ^ 6 + η ^ 3 + 1) * e3

lemma ψ_unit_mul (u : Oˣ) (a : O) : ψ (u * a) = ψ a := by
  rw [ψ_mul]
  have hu : ¬ lam ∣ (u : O) := fun h => lam_prime.not_isUnit (isUnit_of_dvd_unit h u.isUnit)
  have h1 : ψ (u : O) = 1 := by
    simp only [ψ, ite_eq_right hu, T_of_pow_six hu (unit_pow_six u), neg_zero, AddChar.map_zero_eq_one]
  rw [h1, one_mul]

lemma T_eq_of_U {a V : O} (ha : ¬ lam ∣ a) (hV : a ^ 6 - 1 = 9 * V) : T a = (cy V : ZMod 3) := by
  rw [T, U_unique ha hV]

lemma cy_three_mul_cast (x : O) : ((cy (3 * x) : ℤ) : ZMod 3) = 0 := by
  rw [show (3 : O) = ((3 : ℤ) : O) by norm_num, cy_intCast_mul]
  push_cast
  rw [show (3 : ZMod 3) = 0 by decide, zero_mul]

lemma lam_dvd_nine : lam ∣ (9 : O) :=
  ⟨lam ^ 3 * η, by linear_combination (-η) * lam_pow_four - 9 * η_cube⟩

lemma ψ_add_nine_mul (a t : O) : ψ (a + 9 * t) = ψ a := by
  by_cases ha : lam ∣ a
  · have : lam ∣ a + 9 * t := ha.add (lam_dvd_nine.mul_right t)
    simp [ψ, ha, this]
  have hb : ¬ lam ∣ a + 9 * t := fun h => ha (by
    have := h.sub (lam_dvd_nine.mul_right t); simpa using this)
  have hU := U_spec ha
  set R : O := 15 * a ^ 4 * t ^ 2 + 180 * a ^ 3 * t ^ 3 + 1215 * a ^ 2 * t ^ 4 +
    4374 * a * t ^ 5 + 6561 * t ^ 6
  have hV : (a + 9 * t) ^ 6 - 1 = 9 * (U a + 3 * (2 * a ^ 5 * t) + 3 * (3 * R)) := by
    simp only [R]; linear_combination hU
  simp only [ψ, ite_eq_right ha, ite_eq_right hb, T_eq_of_U hb hV, cy_add]
  push_cast
  rw [cy_three_mul_cast, cy_three_mul_cast, add_zero, add_zero, T]

lemma ψ_eq_of_sub_dvd {a b : O} (h : (9 : O) ∣ a - b) : ψ a = ψ b := by
  obtain ⟨t, ht⟩ := h
  rw [show a = b + 9 * t by linear_combination ht, ψ_add_nine_mul]

lemma lam_dvd_intCast_iff (n : ℤ) : lam ∣ (n : O) ↔ (3 : ℤ) ∣ n := by
  have := IsCyclotomicExtension.Rat.zeta_sub_one_dvd_intCast_iff' 3 hζ (n := n)
  simpa [lam, η] using this

lemma ψ_intCast {n : ℤ} (hn : ¬ (3 : ℤ) ∣ n) : ψ (n : O) = 1 := by
  have hl : ¬ lam ∣ (n : O) := by rwa [lam_dvd_intCast_iff]
  have h9 : (9 : ℤ) ∣ n ^ 6 - 1 := by
    have hr : n ≡ n % 9 [ZMOD 9] := (Int.mod_modEq n 9).symm
    have h3 : n % 3 ≠ 0 := fun h => hn (Int.dvd_of_emod_eq_zero h)
    have h6 : (n % 9) ^ 6 ≡ 1 [ZMOD 9] := by
      have : n % 9 = 1 ∨ n % 9 = 2 ∨ n % 9 = 4 ∨ n % 9 = 5 ∨ n % 9 = 7 ∨ n % 9 = 8 := by omega
      rcases this with h | h | h | h | h | h <;> rw [h] <;> decide
    exact ((hr.pow 6).trans h6).symm.dvd
  obtain ⟨k, hk⟩ := h9
  have hV : (n : O) ^ 6 - 1 = 9 * (k : O) := by
    have : ((n ^ 6 - 1 : ℤ) : O) = ((9 * k : ℤ) : O) := by rw [hk]
    push_cast at this; exact this
  simp [ψ, hl, T_eq_of_U hl hV, cy_intCast]

lemma cy_lam : cy lam = 1 := by
  rw [lam, cy_sub, cy_η, show (1 : O) = ((1 : ℤ) : O) by simp, cy_intCast]; ring

lemma ψ_one_add_three_lam_mul (m : ℤ) : ψ (1 + 3 * lam * m) = ZMod.stdAddChar (m : ZMod 3) := by
  have hl : ¬ lam ∣ 1 + 3 * lam * m := by
    intro h
    have h3 : lam ∣ 3 * lam * m := ((dvd_mul_left lam 3).mul_right _)
    exact lam_prime.not_dvd_one (by simpa using h.sub h3)
  have hs := lam_sq
  set W : O := 15 * lam ^ 2 * m ^ 2 + 60 * lam ^ 3 * m ^ 3 + 135 * lam ^ 4 * m ^ 4 +
    162 * lam ^ 5 * m ^ 5 + 81 * lam ^ 6 * m ^ 6
  have hV : (1 + 3 * lam * m) ^ 6 - 1 = 9 * (((2 * m : ℤ) : O) * lam + W) := by
    simp only [W]; push_cast; ring
  have hW : W = 3 * (-(15 * η * m ^ 2) + 20 * lam ^ 3 * m ^ 3 + 45 * lam ^ 4 * m ^ 4 +
      54 * lam ^ 5 * m ^ 5 + 27 * lam ^ 6 * m ^ 6) := by
    simp only [W]; linear_combination (15 * (m : O) ^ 2) * hs
  simp only [ψ, ite_eq_right hl, T_eq_of_U hl hV, cy_add, cy_intCast_mul, cy_lam, hW]
  push_cast
  rw [cy_three_mul_cast, add_zero, mul_one]
  congr 1
  have : (-(2 * (m : ZMod 3))) = (m : ZMod 3) := by
    have : (3 : ZMod 3) = 0 := by decide
    linear_combination (-(m : ZMod 3)) * this
  exact this

lemma σ_lam : σ lam = lam * (-η ^ 2) := by
  rw [lam, map_sub, σ_η, map_one]; linear_combination η_cube - η_sq

lemma lam_dvd_σ_iff {a : O} : lam ∣ σ a ↔ lam ∣ a := by
  have key : ∀ b : O, lam ∣ b → lam ∣ σ b := by
    rintro b ⟨c, rfl⟩
    rw [map_mul, σ_lam]
    exact ⟨-η ^ 2 * σ c, by ring⟩
  exact ⟨fun h => by simpa [σ_σ] using key _ h, key a⟩

lemma T_σ {a : O} (ha : ¬ lam ∣ a) : T (σ a) = -T a := by
  have hσ : ¬ lam ∣ σ a := by rwa [lam_dvd_σ_iff]
  have hV : (σ a) ^ 6 - 1 = 9 * σ (U a) := by
    have := congrArg σ (U_spec ha)
    simp only [map_sub, map_pow, map_one, map_mul] at this
    rw [this, show σ 9 = 9 by
      rw [show (9 : O) = ((9 : ℤ) : O) by norm_num, σ_intCast]]
  rw [T_eq_of_U hσ hV, cy_σ, T]; push_cast; ring

lemma ψ_σ (a : O) : ψ (σ a) = (starRingEnd ℂ) (ψ a) := by
  by_cases ha : lam ∣ a
  · have : lam ∣ σ a := lam_dvd_σ_iff.mpr ha
    simp [ψ, ha, this]
  · have hσ : ¬ lam ∣ σ a := by rwa [lam_dvd_σ_iff]
    simp only [ψ, ite_eq_right ha, ite_eq_right hσ, T_σ ha, neg_neg]
    rw [AddChar.map_neg_eq_conj, starRingEnd_self_apply]

end Selberg.Artin
