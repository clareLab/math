module

public import B0184.Continuity.Modulus

@[expose] public section

noncomputable section

namespace B0184

open Finset Real Classical

variable {Ω A B U : Type} [Fintype Ω] [Fintype A] {μ : Ω → ℝ}

def errorProbability (μ : Ω → ℝ) (X Y : Ω → A) := prob μ (fun i => X i ≠ Y i)

def prediction (d : ℕ) (u : ℝ) (x y : A) :=
  if x = y then 1 - u else u / ((d : ℝ) - 1)

theorem prediction_bound {d : ℕ} (hd : 1 < d) (hc : Fintype.card A ≤ d)
    {u : ℝ} (hu : 0 < u) (y : A) :
    ∑ x, prediction d u x y ≤ 1 := by
  have hh : (1 : ℝ) < d := by exact_mod_cast hd
  have he : 0 < (d : ℝ) - 1 := by linarith
  rw [← add_sum_erase _ _ (mem_univ y)]
  have hs : ((univ.erase y).card : ℝ) ≤ d - 1 := by
    rw [card_erase_of_mem (mem_univ _), card_univ,
      Nat.cast_sub (Fintype.card_pos_iff.mpr ⟨y⟩), Nat.cast_one]
    exact sub_le_sub_right (by exact_mod_cast hc) _
  rw [sum_congr rfl (fun x hx => show prediction d u x y = u / (d - 1 : ℝ) by
    simp [prediction, ne_of_mem_erase hx]), sum_const, nsmul_eq_mul, prediction,
    ite_eq_left rfl]
  have hb := mul_le_mul_of_nonneg_right hs (show 0 ≤ u / (d - 1 : ℝ) by positivity)
  rw [mul_div_cancel₀ _ he.ne'] at hb
  linarith

theorem prediction_entropy (hμ : IsLaw μ) (X Y : Ω → A) {d : ℕ} (hd : 1 < d)
    (hc : Fintype.card A ≤ d) {u : ℝ} (hu : 0 < u) (h1 : u < 1) :
    entropy μ (fun i => (X i, Y i)) - entropy μ Y ≤
      -log (1 - u) + errorProbability μ X Y * slope d u := by
  let Z := fun i => (X i, Y i)
  let G := fun z : A × A => prediction d u z.1 z.2 * law μ Y z.2
  have hd' : (1 : ℝ) < d := by exact_mod_cast hd
  have hdu : 0 < (d : ℝ) - 1 := by linarith
  have hpu : 0 < 1 - u := by linarith
  have hpr : ∀ x y : A, 0 < prediction d u x y := by
    intro x y
    unfold prediction
    split <;> positivity
  have hg : ∀ z, 0 ≤ G z := fun z => mul_nonneg (hpr _ _).le (law_nonneg hμ.1 _ _)
  have hs : ∑ z ∈ supportImage μ Z, G z ≤ 1 := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun z _ _ => hg z)) ?_
    rw [Fintype.sum_prod_type, sum_comm, ← (isLaw_law hμ Y).2]
    refine sum_le_sum fun y _ => ?_
    unfold G
    simp only [← sum_mul]
    exact mul_le_of_le_one_left (law_nonneg hμ.1 Y _) (prediction_bound hd hc hu y)
  have h := sum_mul_log_div_nonneg hμ (fun i => law μ Z (Z i)) (fun i => G (Z i))
    (fun _ hi => law_pos hμ.1 Z hi)
    (fun _ hi => mul_pos (hpr _ _) (law_pos hμ.1 Y hi))
    ((sum_mul_div_law hμ.1 Z G).trans_le hs)
  have e : ∀ i, μ i * log (law μ Z (Z i) / G (Z i)) =
      μ i * log (law μ Z (Z i)) - μ i * log (law μ Y (Y i)) - μ i * log (1 - u) +
        (if X i ≠ Y i then μ i else 0) * slope d u := by
    intro i
    rcases (hμ.1 i).eq_or_lt with hi | hi
    · simp [← hi]
    have hl := law_pos hμ.1 Y hi
    change μ i * log (law μ Z (Z i) / (prediction d u (X i) (Y i) * law μ Y (Y i))) = _
    rw [Real.log_div (law_pos hμ.1 Z hi).ne' (mul_pos (hpr _ _) hl).ne',
      Real.log_mul (hpr _ _).ne' hl.ne']
    by_cases hx : X i = Y i
    · simp [prediction, hx]; ring
    · simp only [prediction, hx, ite_false, ne_eq, not_false_eq_true, ite_true,
        Real.log_div hu.ne' hdu.ne', slope]
      ring
  rw [sum_congr rfl fun i _ => e i, sum_add_distrib, sum_sub_distrib, sum_sub_distrib,
    sum_mul_log_law hμ.1 Z, sum_mul_log_law hμ.1 Y, ← sum_mul, ← sum_mul, hμ.2,
    ← sum_filter] at h
  have he : (∑ i ∈ univ.filter (fun i => X i ≠ Y i), μ i) = errorProbability μ X Y := by
    unfold errorProbability prob
    congr 1
    ext i
    simp
  rw [he] at h
  change entropy μ Z - _ ≤ _
  linarith

end B0184
