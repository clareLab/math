module

public import B0184.Bound.Average
public import B0184.Alphabet.Main
public import B0184.Lists.Main

@[expose] public section

noncomputable section

namespace B0184

open Finset Real Classical

namespace Length

variable {ε : ℝ} {m : ℕ}

open Alphabet

theorem H_power {A B : Type} [Fintype A] [Fintype B] {P : Table A B} (hP : IsLaw P) (n : ℕ) :
    H (power P n) = n * H P := by
  induction n with
  | zero =>
    rw [H_id, entropy_subsingleton (isLaw_power hP 0), Nat.cast_zero, zero_mul]
  | succ n ih =>
    let e := ((consEquiv n A).prodCongr (consEquiv n B)).trans
      (tensorEquiv A B (Fin n → A) (Fin n → B))
    have he : power P (n + 1) = fun z => prodWeight P (power P n) (e z) :=
      funext (power_succ P n)
    have hw := isLaw_prodWeight hP (isLaw_power hP n)
    rw [he, H_id, entropy_equiv hw.1 e]
    change entropy (prodWeight P (power P n)) (fun w => e.symm (id w)) = _
    rw [entropy_comp_injective hw.1 id e.symm.injective]
    have hh : entropy (prodWeight P (power P n)) id =
        entropy P id + entropy (power P n) id := entropy_prodWeight_pair hP (isLaw_power hP n) id id
    rw [hh, ← H_id, ← H_id, ih, Nat.cast_succ]
    ring

theorem relativeSum_eq {A : Type} [Fintype A] {P : Table A A} (hP : IsLaw P)
    {d : ℝ} (hd : 0 < d) (hdiag : ∀ i, P (i, i) = d) : relativeSum P d = log d + H P := by
  have e : ∑ z, P z * log (d / P z) = ∑ z, (P z * log d + negMulLog (P z)) := by
    refine sum_congr rfl fun z _ => ?_
    rcases (hP.1 z).eq_or_lt with h | h
    · simp [← h]
    rw [Real.log_div hd.ne' h.ne', negMulLog]
    ring
  rw [sum_diag_offDiagonal hP.1 (fun z => P z * log (d / P z)) (fun z h => by simp [h]),
    sum_add_distrib, ← sum_mul, hP.2, one_mul] at e
  simpa [relativeSum, H, hdiag, div_self hd.ne'] using e

theorem isLaw_flipped (he : 0 < ε) (h1 : ε < 1) : IsLaw (flippedErasure ε) :=
  isLaw_congr (Equiv.refl Bool) Equiv.boolNot (fun _ => rfl) (isLaw_erasure he.le h1.le)

theorem power_diagonal (ε : ℝ) (i : Bits m) :
    power (flippedErasure ε) m (i, i) = ((1 - ε) / 2) ^ m := by
  have e : ∀ b, flippedErasure ε (b, b) = (1 - ε) / 2 := by intro b; cases b <;> rfl
  simp [power, e, div_pow]

theorem power_relative (he : 0 < ε) (h1 : ε < 1) (m : ℕ) :
    relativeSum (power (flippedErasure ε) m) (((1 - ε) / 2) ^ m) =
      m * ε * log (odds ε) := by
  have hd : 0 < (1 - ε) / 2 := by linarith
  have hf := isLaw_flipped he h1
  have e := relativeSum_eq hf hd (by intro i; cases i <;> rfl)
  rw [relativeSum, offDiagonal_flippedErasure he, sum_singleton, flippedErasure_ft,
    div_div] at e
  rw [relativeSum_eq (isLaw_power hf m) (by positivity) (power_diagonal ε), H_power hf,
    Real.log_pow, mul_assoc, odds, e]
  ring

theorem off_mass (he : 0 < ε) (h1 : ε < 1) (m : ℕ) :
    ∑ e ∈ offDiagonal (power (flippedErasure ε) m), power (flippedErasure ε) m e =
      1 - (1 - ε) ^ m := by
  have hp := isLaw_power (isLaw_flipped he h1) m
  have h := sum_diag_offDiagonal hp.1 _ (fun _ h => h)
  rw [hp.2, sum_congr rfl (fun i _ => power_diagonal ε i), sum_const, card_univ,
    card_bits, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, ← mul_pow,
    show (2 : ℝ) * ((1 - ε) / 2) = 1 - ε by ring] at h
  linarith

theorem power_sum_le {A : Type} [Fintype A] {P : Table A A} (hP : IsLaw P) {b : ℝ}
    (hb : 0 ≤ b) (hrow : ∀ i, ∑ j, P (i, j) ≤ b) (x : Fin m → A) :
    ∑ y, power P m (x, y) ≤ b ^ m := by
  induction m with
  | zero => simp [power]
  | succ n ih =>
    rw [← Equiv.sum_comp (consEquiv n A).symm, Fintype.sum_prod_type, pow_succ']
    simp only [power_succ, Equiv.symm_symm, Equiv.apply_symm_apply, tensor, ← mul_sum, ← sum_mul]
    exact mul_le_mul (hrow _) (ih _) (sum_nonneg fun _ _ => (isLaw_power hP n).1 _) hb

end Length

end B0184
