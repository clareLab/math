module

public import B0035.BandCol
public import B0035.Diagonal

@[expose] public section

open Finset

namespace B0035
open Statements

noncomputable section

def gRow (n a : ℕ) [NeZero n] (Q : Matrix (ZMod n) (ZMod n) ℝ) : ℝ :=
  ∑ i, ∑ u, ∑ v, if u = v then 0 else
    Q i u * Q i v * ((fV n a (2 * i + 1) : ℝ) * (2 * fV n a (u + v) - 1))

def gCol (n a : ℕ) [NeZero n] (Q : Matrix (ZMod n) (ZMod n) ℝ) : ℝ :=
  ∑ i, ∑ j, if i = j then 0 else
    ∑ u, Q i u * Q j u * ((fV n a (2 * u) : ℝ) * (2 * fV n a (i + j + 1) - 1))

def gDiag (n a : ℕ) [NeZero n] (Q : Matrix (ZMod n) (ZMod n) ℝ) : ℝ :=
  ∑ i, ∑ u, Q i u * Q i u * |(fV n a (2 * i + 1) : ℝ) - fV n a (2 * u)|

end

variable {n a L : ℕ} [NeZero n] {Q : Matrix (ZMod n) (ZMod n) ℝ}

theorem fV_real_cases (P : Params n a) (x : ZMod n) : (fV n a x : ℝ) = 0 ∨ (fV n a x : ℝ) = 1 := by
  have h0 := fV_nonneg P x
  have h1 := fV_le_one P x
  rcases (show fV n a x = 0 ∨ fV n a x = 1 by omega) with h | h <;> simp [h]

theorem abs_adj_eq (P : Params n a) (i j u v : ZMod n) :
    |(aadj n a i j : ℝ) - badj n a u v| = |(abar n a i j : ℝ) - bbar n a u v|
      + (if i = j then (if u = v then -|(fV n a (2 * i + 1) : ℝ) - fV n a (2 * u)|
          else (fV n a (2 * i + 1) : ℝ) * (2 * fV n a (u + v) - 1))
        else (if u = v then (fV n a (2 * u) : ℝ) * (2 * fV n a (i + j + 1) - 1) else 0)) := by
  unfold aadj badj abar bbar
  rw [two_mul i, two_mul u]
  by_cases hij : i = j <;> by_cases huv : u = v
  · subst hij; subst huv; simp
  · subst hij
    rcases fV_real_cases P (i + i + 1) with h1 | h1 <;>
      rcases fV_real_cases P (u + v) with h2 | h2 <;> norm_num [huv, h1, h2]
  · subst huv
    rcases fV_real_cases P (i + j + 1) with h1 | h1 <;>
      rcases fV_real_cases P (u + u) with h2 | h2 <;> norm_num [hij, h1, h2]
  · simp [hij, huv]

omit [NeZero n] in
theorem sum_sum_ite_diag [Fintype (ZMod n)] (F : ZMod n → ℝ) (G : ZMod n → ZMod n → ℝ) :
    ∑ u, ∑ v, (if u = v then F u else G u v)
      = ∑ u, F u + ∑ u, ∑ v, (if u = v then 0 else G u v) := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  have e : ∀ v, (if u = v then F u else G u v)
      = (if u = v then F u else 0) + (if u = v then 0 else G u v) := fun v => by
    split_ifs <;> simp
  rw [Finset.sum_congr rfl fun v _ => e v, Finset.sum_add_distrib, Finset.sum_ite_eq,
    ite_eq_left (Finset.mem_univ _)]

theorem cost_decomp (P : Params n a) (Q : Matrix (ZMod n) (ZMod n) ℝ) :
    cost n a Q = costBar n a Q + gRow n a Q + gCol n a Q - gDiag n a Q := by
  have hpt : ∀ i j u v, Q i u * Q j v * |(aadj n a i j : ℝ) - badj n a u v|
      = Q i u * Q j v * |(abar n a i j : ℝ) - bbar n a u v|
        + (if i = j then (if u = v then
              -(Q i u * Q i u * |(fV n a (2 * i + 1) : ℝ) - fV n a (2 * u)|)
            else Q i u * Q i v * ((fV n a (2 * i + 1) : ℝ) * (2 * fV n a (u + v) - 1)))
          else (if u = v then
              Q i u * Q j u * ((fV n a (2 * u) : ℝ) * (2 * fV n a (i + j + 1) - 1))
            else 0)) := by
    intro i j u v
    rw [abs_adj_eq P]
    by_cases hij : i = j <;> by_cases huv : u = v
    · subst hij; subst huv; simp only [ite_true]; ring
    · subst hij; simp only [ite_true, huv, ite_false]; ring
    · subst huv; simp only [ite_true, hij, ite_false]; ring
    · simp only [hij, huv, ite_false]; ring
  have hsplit : ∀ i j : ZMod n, ∑ u, ∑ v, (if i = j then (if u = v then
              -(Q i u * Q i u * |(fV n a (2 * i + 1) : ℝ) - fV n a (2 * u)|)
            else Q i u * Q i v * ((fV n a (2 * i + 1) : ℝ) * (2 * fV n a (u + v) - 1)))
          else (if u = v then
              Q i u * Q j u * ((fV n a (2 * u) : ℝ) * (2 * fV n a (i + j + 1) - 1))
            else 0))
      = if i = j then
          (∑ u, -(Q i u * Q i u * |(fV n a (2 * i + 1) : ℝ) - fV n a (2 * u)|)
            + ∑ u, ∑ v, (if u = v then 0
              else Q i u * Q i v * ((fV n a (2 * i + 1) : ℝ) * (2 * fV n a (u + v) - 1))))
        else ∑ u, Q i u * Q j u * ((fV n a (2 * u) : ℝ) * (2 * fV n a (i + j + 1) - 1)) := by
    intro i j
    by_cases hij : i = j
    · simp only [hij, ite_true]
      rw [sum_sum_ite_diag]
    · simp only [hij, ite_false]
      rw [sum_sum_ite_diag]
      simp only [ite_self, Finset.sum_const_zero, add_zero]
  unfold cost
  simp only [hpt, Finset.sum_add_distrib]
  rw [show ∑ i, ∑ j, ∑ u, ∑ v, Q i u * Q j v * |(abar n a i j : ℝ) - bbar n a u v|
    = costBar n a Q from rfl]
  simp only [hsplit]
  rw [show ∀ G : ZMod n → ZMod n → ℝ, ∀ F : ZMod n → ℝ,
      ∑ i, ∑ j, (if i = j then F i else G i j)
        = ∑ i, F i + ∑ i, ∑ j, (if i = j then 0 else G i j) from fun G F => sum_sum_ite_diag F G]
  unfold gRow gCol gDiag
  simp only [Finset.sum_add_distrib, Finset.sum_neg_distrib]
  ring

omit [NeZero n] in
theorem sum_sq_le_sq_sum [Fintype (ZMod n)] (x : ZMod n → ℝ) (hx : ∀ k, 0 ≤ x k) :
    ∑ k, x k * x k ≤ (∑ k, x k) * (∑ k, x k) := by
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
    (Finset.single_le_sum (fun j _ => hx j) (Finset.mem_univ k)) (hx k)

theorem sq_gain_abstract (x F S G : ZMod n → ℝ) (p m : ℝ) (hFnn : ∀ k, 0 ≤ F k)
    (hS0 : ∀ k, 0 ≤ S k) (hG0 : ∀ k, 0 ≤ G k)
    (hpt : ∀ k, x k * x k = F k * F k + S k * S k + G k * G k)
    (hsF : ∑ k, F k = p) (hsS : ∑ k, S k = m - p) (hsG : ∑ k, G k = 1 - m)
    (hpm : p ≤ m) (hm : m ≤ 1) :
    (1 - (2 * p - 1) ^ 2) / 2 - 2 * (1 - m) ≤ 1 - ∑ k, x k * x k := by
  have h1 := sum_sq_le_sq_sum F hFnn
  have h2 := sum_sq_le_sq_sum S hS0
  have h3 := sum_sq_le_sq_sum G hG0
  rw [hsF] at h1
  rw [hsS] at h2
  rw [hsG] at h3
  have hsum : ∑ k, x k * x k = ∑ k, F k * F k + ∑ k, S k * S k + ∑ k, G k * G k := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => hpt k
  rw [hsum]
  nlinarith [mul_nonneg (show 0 ≤ 1 - m by linarith) (show 0 ≤ m - p + 1 by linarith)]

theorem sq_gain_row (hQ : Q ∈ doublyStochastic ℝ (ZMod n)) (i : ZMod n) :
    (1 - (2 * prow n L Q i - 1) ^ 2) / 2 - 2 * (1 - mrow n L Q i) ≤ 1 - ∑ u, Q i u * Q i u := by
  refine sq_gain_abstract (fun u => Q i u)
    (fun u => if 1 ≤ arc n i u then qs n L Q i u else 0)
    (fun u => qs n L Q i u - if 1 ≤ arc n i u then qs n L Q i u else 0)
    (fun u => ql n L Q i u) _ _ (fun u => ?_) (fun u => ?_) (fun u => ql_nonneg hQ i u)
    (fun u => ?_) rfl ?_ ?_ (prow_le_mrow hQ i) (mrow_le_one hQ i)
  · split_ifs
    · exact qs_nonneg hQ i u
    · exact le_rfl
  · split_ifs
    · simp
    · simpa using qs_nonneg (L := L) hQ i u
  · rw [← qs_add_ql (L := L) (Q := Q) i u]
    unfold qs ql
    split_ifs <;> ring
  · rw [Finset.sum_sub_distrib]; rfl
  · have := mrow_add (L := L) hQ i; linarith

theorem sq_gain_col (hQ : Q ∈ doublyStochastic ℝ (ZMod n)) (u : ZMod n) :
    (1 - (2 * pcol n L Q u - 1) ^ 2) / 2 - 2 * (1 - mcol n L Q u) ≤ 1 - ∑ i, Q i u * Q i u := by
  refine sq_gain_abstract (fun i => Q i u)
    (fun i => if 1 ≤ arc n i u then qs n L Q i u else 0)
    (fun i => qs n L Q i u - if 1 ≤ arc n i u then qs n L Q i u else 0)
    (fun i => ql n L Q i u) _ _ (fun i => ?_) (fun i => ?_) (fun i => ql_nonneg hQ i u)
    (fun i => ?_) rfl ?_ ?_ (pcol_le_mcol hQ u) (mcol_le_one hQ u)
  · split_ifs
    · exact qs_nonneg hQ i u
    · exact le_rfl
  · split_ifs
    · simp
    · simpa using qs_nonneg (L := L) hQ i u
  · rw [← qs_add_ql (L := L) (Q := Q) i u]
    unfold qs ql
    split_ifs <;> ring
  · rw [Finset.sum_sub_distrib]; rfl
  · have := mcol_add (L := L) hQ u; linarith

end B0035
