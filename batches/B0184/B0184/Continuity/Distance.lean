module

public import B0184.Continuity.Logarithm
public import B0184.Bound.Identity

@[expose] public section

noncomputable section

namespace B0184

open Finset Real Classical

variable {Ω A B U : Type} [Fintype Ω] [Fintype A] {μ : Ω → ℝ}

def divergence (P Q : A → ℝ) := ∑ i, P i * log (P i / Q i)

theorem tv_le {P Q : A → ℝ} (hp : IsLaw P) (hq : IsLaw Q)
    (h : ∀ i, 0 < P i → 0 < Q i) : 2 * tv P Q ^ 2 ≤ divergence P Q := by
  let w := fun i => P i + 2 * Q i
  have hw : ∀ i, 0 ≤ w i := fun i => add_nonneg (hp.1 _) (mul_nonneg (by norm_num) (hq.1 _))
  have hs : ∑ i, w i = 3 := by
    unfold w
    rw [sum_add_distrib, ← mul_sum, hp.2, hq.2]; norm_num
  have hc := sum_mul_sq_le_sq_mul_sq (s := univ) (fun i => √(w i))
    (fun i => |P i - Q i| / √(w i))
  have he : ∀ i, √(w i) * (|P i - Q i| / √(w i)) = |P i - Q i| := by
    intro i
    rcases (hw i).eq_or_lt with hz | hz
    · unfold w at hz
      have hp0 : P i = 0 := by linarith [hp.1 i, hq.1 i]
      have hq0 : Q i = 0 := by linarith [hp.1 i, hq.1 i]
      simp [hp0, hq0]
    · rw [mul_div_cancel₀ _ (Real.sqrt_pos.mpr hz).ne']
  simp only [he, div_pow, sq_abs, Real.sq_sqrt (hw _), hs] at hc
  have hh := sum_le_sum (s := univ) fun i _ => Divergence.scalar (hp.1 i) (hq.1 i) (h i)
  simp only [mul_div_assoc (3 / 2 : ℝ), ← mul_sum, sum_add_distrib, sum_sub_distrib,
    hp.2, hq.2] at hh
  unfold divergence tv
  unfold w at hc
  linarith

theorem divergence_identity {P Q : A → ℝ} (hp : IsLaw P)
    (h : ∀ i, 0 < P i → 0 < Q i) :
    divergence P Q = -entropy P id - ∑ i, P i * log (Q i) := by
  have he : ∀ i, P i * log (P i / Q i) = P i * log (P i) - P i * log (Q i) := by
    intro i
    rcases (hp.1 i).eq_or_lt with hx | hx
    · simp [← hx]
    · rw [Real.log_div hx.ne' (h i hx).ne', mul_sub]
  have hid : law P id = P := by ext; simp [law_def, sum_filter]
  rw [divergence, sum_congr rfl fun i _ => he i, sum_sub_distrib]
  exact congrArg (fun x => x - ∑ i, P i * log (Q i))
    (by simpa only [hid, id_eq] using sum_mul_log_law hp.1 id)

variable [Fintype B]

theorem divergence_product {P : Table A B} (hp : IsLaw P) :
    divergence P (prodWeight (law P Prod.fst) (law P Prod.snd)) = M P := by
  have h : ∀ i, 0 < P i → 0 < prodWeight (law P Prod.fst) (law P Prod.snd) i :=
    fun i hi => mul_pos (law_pos hp.1 Prod.fst hi) (law_pos hp.1 Prod.snd hi)
  have he : ∀ i, P i * log (prodWeight (law P Prod.fst) (law P Prod.snd) i) =
      P i * log (law P Prod.fst i.1) + P i * log (law P Prod.snd i.2) := by
    intro i
    rcases (hp.1 i).eq_or_lt with hx | hx
    · simp [← hx]
    · rw [prodWeight, Real.log_mul (law_pos hp.1 Prod.fst hx).ne'
        (law_pos hp.1 Prod.snd hx).ne', mul_add]
  rw [divergence_identity hp h, sum_congr rfl fun i _ => he i, sum_add_distrib,
    sum_mul_log_law hp.1 Prod.fst, sum_mul_log_law hp.1 Prod.snd]
  change _ = entropy P Prod.fst + entropy P Prod.snd - entropy P id
  ring

theorem tv_le_product {P : Table A B} (hp : IsLaw P) :
    2 * tv P (prodWeight (law P Prod.fst) (law P Prod.snd)) ^ 2 ≤ M P := by
  rw [← divergence_product hp]
  exact tv_le hp (isLaw_prodWeight (isLaw_law hp _) (isLaw_law hp _)) (fun _ hi =>
    mul_pos (law_pos hp.1 Prod.fst hi) (law_pos hp.1 Prod.snd hi))

end B0184
