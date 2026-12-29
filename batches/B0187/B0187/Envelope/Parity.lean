module

public import B0187.Envelope.Columns

@[expose] public section

namespace B0187

noncomputable section

def evenAtMultiple (q : ℕ) (r x : ℤ) : Prop :=
  ∃ d : ℤ, |d| ≤ r ∧ q ≤ twoAdicValuation (x + d) ∧ Even (twoAdicValuation (x + d))

def parityClass (q : ℕ) (r x : ℤ) : Fin (2 ^ q) × Bool := by
  classical
  exact (⟨(x % 2 ^ q).toNat, by
    have h := Int.emod_lt_of_pos x (show (0 : ℤ) < 2 ^ q by positivity)
    have h' : (0 : ℤ) ≤ x % 2 ^ q := Int.emod_nonneg _ (by positivity)
    exact_mod_cast (show ((x % 2 ^ q).toNat : ℤ) < 2 ^ q by omega)⟩,
    decide (evenAtMultiple q r x))

theorem eq_zero_of_dvd_of_abs_lt {d : ℤ} {q : ℕ} (h : (2 : ℤ) ^ q ∣ d) (hd : |d| < 2 ^ q) :
    d = 0 := by
  by_contra hn
  exact (not_le_of_gt hd) (Int.le_of_dvd (abs_pos.mpr hn) (by
    rcases abs_choice d with he | he <;> rw [he] <;> simp [h]))

theorem even_of_evenAtMultiple {q : ℕ} {r x d : ℤ} (hr : 2 * r < 2 ^ q) (hd : |d| ≤ r)
    (hx : q ≤ twoAdicValuation (x + d)) :
    evenAtMultiple q r x ↔ Even (twoAdicValuation (x + d)) := by
  refine ⟨?_, fun he => ⟨d, hd, hx, he⟩⟩
  rintro ⟨e, he, hy, hp⟩
  have hv := dvd_sub ((pow_dvd_iff_le_twoAdicValuation _ _).mpr hy)
    ((pow_dvd_iff_le_twoAdicValuation _ _).mpr hx)
  rw [show 3 * (x + e) + 1 - (3 * (x + d) + 1) = 3 * (e - d) by ring] at hv
  have h := (isCoprime_three_two_pow q).symm.dvd_of_dvd_mul_left hv
  have : e - d = 0 := eq_zero_of_dvd_of_abs_lt h
    ((abs_sub _ _).trans_lt (by omega))
  rwa [sub_eq_zero.mp this] at hp

theorem sameParity_of_eq {q : ℕ} {r x y : ℤ} (hr : 2 * r < 2 ^ q)
    (h : parityClass q r x = parityClass q r y) :
    (2 : ℤ) ^ q ∣ y - x ∧ SameParity r x y := by
  classical
  have hmod : (x % 2 ^ q).toNat = (y % 2 ^ q).toNat := congrArg (fun p => p.1.val) h
  have hv : (2 : ℤ) ^ q ∣ y - x := by
    rw [Int.dvd_iff_emod_eq_zero, ← Int.emod_eq_emod_iff_emod_sub_eq_zero]
    have := Int.emod_nonneg x (show (2 : ℤ) ^ q ≠ 0 by positivity)
    have := Int.emod_nonneg y (show (2 : ℤ) ^ q ≠ 0 by positivity)
    omega
  have he : evenAtMultiple q r x ↔ evenAtMultiple q r y := by
    simpa [parityClass] using congrArg Prod.snd h
  refine ⟨hv, fun d hd => ?_⟩
  have hv' : (2 : ℤ) ^ q ∣ (y + d) - (x + d) := by simpa using hv
  by_cases hx : q ≤ twoAdicValuation (x + d)
  · have hy : q ≤ twoAdicValuation (y + d) := by
      rw [← pow_dvd_iff_le_twoAdicValuation] at hx ⊢
      rw [show 3 * (y + d) + 1 = 3 * (x + d) + 1 + 3 * (y + d - (x + d)) by ring]
      exact dvd_add hx (dvd_mul_of_dvd_right hv' _)
    rwa [even_of_evenAtMultiple hr hd hx, even_of_evenAtMultiple hr hd hy] at he
  · rw [twoAdicValuation_eq_of_dvd ((pow_dvd_pow (2 : ℤ)
      (show twoAdicValuation (x + d) + 1 ≤ q by omega)).trans hv')]

end

end B0187
