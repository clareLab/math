module

public import B0184.Ratios.Addition

@[expose] public section

noncomputable section

namespace B0184

open Finset Real Classical

variable {A B : Type} [Fintype A] [Fintype B] {P : Table A B}

namespace Ratios

open Posterior

def tilt (q : A → ℝ) (x : A) := ((Fintype.card A : ℝ) * q x) ^ (2 / 3 : ℝ)

theorem sum_tilt {q : A → ℝ} (hq : IsLaw q) :
    ∑ i, tilt q i ^ (3 / 2 : ℝ) = (Fintype.card A : ℝ) := by
  have e : ∀ i, tilt q i ^ (3 / 2 : ℝ) = (Fintype.card A : ℝ) * q i := by
    intro i
    have := hq.1 i
    rw [tilt, ← Real.rpow_mul (by positivity)]
    norm_num
  simp only [e, ← mul_sum, hq.2, mul_one]

theorem sum_log_mass {Ω : Type} [Fintype Ω] {q : Ω → ℝ} (hq : IsLaw q) :
    ∑ i, q i * log (q i) = -entropy q id := by
  have e := sum_mul_log_law hq.1 id
  rwa [show law q id = q by ext; simp [law_def, sum_filter]] at e

theorem objective_ge (hp : IsLaw P) (hh : Hypercontractive P)
    {Q : Table A B} (hq : Q ∈ face P) :
    2 * hX P + 2 * hY P + 3 * (∑ z, Q z * log (P z)) ≤ objective Q := by
  obtain ⟨z, _⟩ := exists_pos_of_isLaw hp
  have hA : Nonempty A := ⟨z.1⟩
  have hB : Nonempty B := ⟨z.2⟩
  have ha : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  have hb : (0 : ℝ) < Fintype.card B := by exact_mod_cast Fintype.card_pos
  let f := tilt (law Q Prod.fst)
  let g := tilt (law Q Prod.snd)
  let R := fun z => P z * (f z.1 * g z.2)
  have hf : ∀ i, 0 ≤ f i := fun i =>
    Real.rpow_nonneg (mul_nonneg ha.le (law_nonneg hq.1.1 _ _)) _
  have hg : ∀ j, 0 ≤ g j := fun j =>
    Real.rpow_nonneg (mul_nonneg hb.le (law_nonneg hq.1.1 _ _)) _
  have hs : ∑ z, R z ≤ 1 :=
    hh f g hf hg (sum_tilt (isLaw_law hq.1 _)) (sum_tilt (isLaw_law hq.1 _))
  have hs' : ∑ z, Q z * (R z / Q z) ≤ 1 := by
    refine le_trans (sum_le_sum fun z _ => ?_) hs
    rcases (hq.1.1 z).eq_or_lt with h | h
    · rw [← h, zero_mul]
      exact mul_nonneg (hp.1 _) (mul_nonneg (hf _) (hg _))
    · rw [mul_div_cancel₀ _ h.ne']
  have hpq : ∀ z, 0 < Q z → 0 < P z := by
    intro z hz
    by_contra h
    have hn : z ∉ cells P := fun e => h (mem_filter.mp e).2
    exact hz.ne' (hq.2 z hn)
  have hR : ∀ z, 0 < Q z → 0 < R z := by
    intro z hz
    exact mul_pos (hpq _ hz) (mul_pos
      (Real.rpow_pos_of_pos (mul_pos ha (law_pos hq.1.1 Prod.fst hz)) _)
      (Real.rpow_pos_of_pos (mul_pos hb (law_pos hq.1.1 Prod.snd hz)) _))
  have hd := sum_mul_log_div_nonneg hq.1 Q R (fun _ h => h) hR hs'
  have e : ∀ z, Q z * log (Q z / R z) =
      Q z * log (Q z) - Q z * log (P z) -
      2 / 3 * (Q z * log (law Q Prod.fst z.1) + Q z * log (law Q Prod.snd z.2) +
        Q z * (log (Fintype.card A) + log (Fintype.card B))) := by
    intro z
    rcases (hq.1.1 z).eq_or_lt with h | h
    · rw [← h]
      ring
    have hx := law_pos hq.1.1 Prod.fst h
    have hy := law_pos hq.1.1 Prod.snd h
    have fx : 0 < f z.1 := Real.rpow_pos_of_pos (mul_pos ha hx) _
    have gy : 0 < g z.2 := Real.rpow_pos_of_pos (mul_pos hb hy) _
    rw [Real.log_div h.ne' (hR z h).ne']
    unfold R
    rw [Real.log_mul (hpq _ h).ne' (mul_pos fx gy).ne', Real.log_mul fx.ne' gy.ne']
    unfold f g tilt
    rw [Real.log_rpow (mul_pos ha hx), Real.log_rpow (mul_pos hb hy),
      Real.log_mul ha.ne' hx.ne', Real.log_mul hb.ne' hy.ne']
    ring
  rw [sum_congr rfl fun z _ => e z, sum_sub_distrib, sum_sub_distrib, ← mul_sum,
    sum_add_distrib, sum_add_distrib, ← sum_mul, hq.1.2, sum_log_mass hq.1,
    sum_mul_log_law hq.1.1 Prod.fst, sum_mul_log_law hq.1.1 Prod.snd] at hd
  unfold objective hX hY
  linarith [entropy_le_log_fintype hp Prod.fst, entropy_le_log_fintype hp Prod.snd]

theorem E_eq_of_hypercontractive (hp : IsLaw P) (hh : Hypercontractive P) : E P = M P := by
  refine le_antisymm (E_le_M hp) ?_
  have := nonempty_extension hp
  apply le_E
  intro r
  obtain ⟨I, f, w, z, hi, hw, hz, he⟩ := convex_representation (line_mem hp r)
  change ∀ i, ∃ Q ∈ face P, point P Q = z i at hz
  choose Q hq hQ using hz
  simp_rw [← hQ] at he
  obtain ⟨hb, ho⟩ := recover_mean hp hw hq he
  have hs := sum_le_sum (s := univ) (fun i _ =>
    mul_le_mul_of_nonneg_left (objective_ge hp hh (hq i)) (hw.1 i))
  have heq : ∑ i, w i * (∑ z, Q i z * log (P z)) = -entropy P id := by
    simp only [mul_sum]
    rw [sum_comm]
    simp only [← mul_assoc, ← sum_mul, hb, sum_log_mass hp]
  rw [sum_congr rfl (fun i _ => mul_add (w i) _ _), sum_add_distrib, ← sum_mul,
    hw.2, ho] at hs
  have h3 : ∀ i, w i * (3 * (∑ z, Q i z * log (P z))) =
      3 * (w i * (∑ z, Q i z * log (P z))) := fun _ => by ring
  simp only [h3, ← mul_sum, heq] at hs
  change hX P + hY P - entropy P id ≤ _
  linarith

end Ratios

end B0184
