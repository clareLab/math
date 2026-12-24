module

public import B0035.BandRow
public import B0035.Upper
import Mathlib.Algebra.Order.Star.Int
import Mathlib.Algebra.Order.Star.Real

@[expose] public section

open Finset

namespace B0035
open Statements

noncomputable section

def ebar (n a : ℕ) [NeZero n] (Q : Matrix (ZMod n) (ZMod n) ℝ) (i u : ZMod n) : ℝ :=
  ∑ j, ∑ v, Q j v * |(abar n a i j : ℝ) - bbar n a u v|

def windowInd (n : ℕ) (w : ℤ) (ℓ : ℕ) (j : ZMod n) : ℝ := if (w - (j.val : ℤ)) % n < ℓ then 1 else 0

end

variable {n a L : ℕ} [NeZero n] {Q : Matrix (ZMod n) (ZMod n) ℝ}

omit [NeZero n] in
theorem abar_symm (i j : ZMod n) : abar n a i j = abar n a j i := by
  unfold abar; rw [add_comm i j]

omit [NeZero n] in
theorem bbar_symm (u v : ZMod n) : bbar n a u v = bbar n a v u := by
  unfold bbar; rw [add_comm u v]

theorem fZ_real_mem (P : Params n a) (t : ℤ) : (0 : ℝ) ≤ fZ n a t ∧ (fZ n a t : ℝ) ≤ 1 :=
  ⟨by exact_mod_cast fZ_nonneg P.a_le t, by exact_mod_cast fZ_le_one P.a_le t⟩

theorem abs_fZ_sub_le_one (P : Params n a) (x y : ℤ) : |(fZ n a x : ℝ) - fZ n a y| ≤ 1 := by
  obtain ⟨h0, h1⟩ := fZ_real_mem P x
  obtain ⟨h2, h3⟩ := fZ_real_mem P y
  rw [abs_le]; constructor <;> linarith

theorem abs_abar_sub_bbar_le (P : Params n a) (i j u v : ZMod n) :
    |(abar n a i j : ℝ) - bbar n a u v| ≤ 1 := by
  unfold abar bbar fV
  exact abs_fZ_sub_le_one P _ _

theorem min_abs_sub_one_ge (r a : ℤ) : min |r| a - 1 ≤ min |r - 1| a := by
  have h := abs_sub_abs_le_abs_sub r 1
  rw [abs_one] at h
  rcases le_total |r - 1| a with h1 | h1
  · rw [min_eq_left h1]; linarith [min_le_left |r| a]
  · rw [min_eq_right h1]; linarith [min_le_right |r| a]

omit [NeZero n] in
theorem windowInd_nonneg (w : ℤ) (ℓ : ℕ) (j : ZMod n) : 0 ≤ windowInd n w ℓ j := by
  unfold windowInd; split_ifs <;> norm_num

theorem sum_windowInd (w : ℤ) (ℓ : ℕ) (hℓ : ℓ ≤ n) : ∑ j : ZMod n, windowInd n w ℓ j = ℓ :=
  count_sub_int w ℓ hℓ

theorem abs_ncnt_le_sym (c z ρ : ℤ) (hρ : |ρ| ≤ L) (hLn : 2 * L ≤ n) :
    |(ncnt n c z (z + ρ) : ℝ)| ≤ if (c - z - 1 + L) % n < (2 * L : ℕ) then 1 else 0 := by
  obtain ⟨h1, h2⟩ := abs_le.mp hρ
  have hL0 : (0 : ℤ) ≤ L := Nat.cast_nonneg L
  have hw := abs_ncnt_le_window (n := n) c z ρ (-(L : ℤ)) (2 * L) hLn (by linarith)
    (by linarith) (by push_cast; linarith) (by push_cast; linarith)
  rwa [sub_neg_eq_add] at hw

theorem abs_fZ_jump_le (h : ℤ) (j : ZMod n) (ρ : ℤ) (hρ : |ρ| ≤ L)
    (hLn : 2 * L ≤ n) :
    |(fZ n a (h + j.val) : ℝ) - fZ n a (h + j.val + ρ)|
      ≤ windowInd n (0 - h - 1 + L) (2 * L) j + windowInd n (a - h - 1 + L) (2 * L) j := by
  have e : (fZ n a (h + j.val) : ℝ) - fZ n a (h + j.val + ρ)
      = (ncnt n a (h + j.val) (h + j.val + ρ) : ℝ) - ncnt n 0 (h + j.val) (h + j.val + ρ) := by
    have h0 := fZ_sub (n := n) a (h + j.val) (h + j.val + ρ)
    have h1 : (fZ n a (h + j.val + ρ) : ℝ) - fZ n a (h + j.val)
        = (ncnt n 0 (h + j.val) (h + j.val + ρ) : ℝ) - ncnt n a (h + j.val) (h + j.val + ρ) := by
      exact_mod_cast h0
    linarith
  rw [e]
  refine (abs_sub _ _).trans ?_
  rw [add_comm]
  have w0 := abs_ncnt_le_sym (n := n) 0 (h + j.val) ρ hρ hLn
  have wa := abs_ncnt_le_sym (n := n) a (h + j.val) ρ hρ hLn
  rw [show (0 : ℤ) - (h + j.val) - 1 + L = (0 - h - 1 + L) - (j.val : ℤ) by ring] at w0
  rw [show (a : ℤ) - (h + j.val) - 1 + L = (a - h - 1 + L) - (j.val : ℤ) by ring] at wa
  exact add_le_add w0 wa

theorem sum_abs_shift_arc (P : Params n a) (i u : ZMod n) :
    ∑ j : ZMod n, |fZ n a ((i.val : ℤ) + j.val + 1) - fZ n a (hd n i u + j.val)|
      = 2 * min |arc n i u - 1| a := by
  obtain ⟨m, hm⟩ := P.even
  have hr := lift_range (n := n) (u - i)
  have hδ : 2 * |arc n i u - 1| ≤ n := by
    have hm' : (n : ℤ) = m + m := by exact_mod_cast hm
    unfold arc
    rcases abs_cases (lift n (u - i) - 1) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> omega
  let F : ℤ → ℤ := fun t => |fZ n a t - fZ n a (t + (arc n i u - 1))|
  have hF : ∀ t k : ℤ, F (t + n * k) = F t := by
    intro t k
    show |fZ n a (t + n * k) - fZ n a (t + n * k + (arc n i u - 1))|
      = |fZ n a t - fZ n a (t + (arc n i u - 1))|
    rw [show t + (n : ℤ) * k + (arc n i u - 1) = t + (arc n i u - 1) + n * k by ring,
      fZ_periodic, fZ_periodic]
  have e : ∀ j : ZMod n, |fZ n a ((i.val : ℤ) + j.val + 1) - fZ n a (hd n i u + j.val)|
      = F ((j.val : ℤ) + ((i.val : ℤ) + 1)) := by
    intro j
    show _ = |fZ n a ((j.val : ℤ) + ((i.val : ℤ) + 1))
      - fZ n a ((j.val : ℤ) + ((i.val : ℤ) + 1) + (arc n i u - 1))|
    rw [show (i.val : ℤ) + j.val + 1 = (j.val : ℤ) + ((i.val : ℤ) + 1) by ring,
      show hd n i u + j.val = (j.val : ℤ) + ((i.val : ℤ) + 1) + (arc n i u - 1) by
        unfold hd; ring]
  rw [Finset.sum_congr rfl fun j _ => e j, sum_periodic_add F hF, ← sum_abs_fZ_shift P _ hδ]
  exact Finset.sum_congr rfl fun x _ => abs_sub_comm _ _

theorem ebar_ge (P : Params n a) (hQ : Q ∈ doublyStochastic ℝ (ZMod n)) (hLn : 2 * L ≤ n)
    (i u : ZMod n) :
    2 * ((min |arc n i u| a : ℤ) : ℝ) - 2 - 4 * L - wl n L Q ≤ ebar n a Q i u := by
  have hpt : ∀ j v : ZMod n,
      Q j v * |(fZ n a ((i.val : ℤ) + j.val + 1) : ℝ) - fZ n a (hd n i u + j.val)|
        - (Q j v * (windowInd n (0 - hd n i u - 1 + L) (2 * L) j
            + windowInd n (a - hd n i u - 1 + L) (2 * L) j) + ql n L Q j v)
      ≤ Q j v * |(abar n a i j : ℝ) - bbar n a u v| := by
    intro j v
    have hq : 0 ≤ Q j v := nonneg_of_mem_doublyStochastic hQ
    have hA : (abar n a i j : ℝ) = fZ n a ((i.val : ℤ) + j.val + 1) := by rw [abar_eq]
    have hB : (bbar n a u v : ℝ) = fZ n a (hd n i u + j.val + arc n j v) := by
      rw [bbar_eq_hd a i u j v, show hd n i u + hd n j v = hd n i u + j.val + arc n j v by
        unfold hd; ring]
    rw [hA, hB]
    have htri := abs_sub_le ((fZ n a ((i.val : ℤ) + j.val + 1) : ℝ))
      (fZ n a (hd n i u + j.val + arc n j v) : ℝ) (fZ n a (hd n i u + j.val) : ℝ)
    have hjump : Q j v * |(fZ n a (hd n i u + j.val + arc n j v) : ℝ) - fZ n a (hd n i u + j.val)|
        ≤ Q j v * (windowInd n (0 - hd n i u - 1 + L) (2 * L) j
            + windowInd n (a - hd n i u - 1 + L) (2 * L) j) + ql n L Q j v := by
      rw [abs_sub_comm]
      by_cases hs : |arc n j v| ≤ L
      · have hw := abs_fZ_jump_le (L := L) (a := a) (hd n i u) j (arc n j v) hs hLn
        rw [ql_of_short hs, add_zero]
        exact mul_le_mul_of_nonneg_left hw hq
      · have hw := abs_fZ_sub_le_one P (hd n i u + j.val) (hd n i u + j.val + arc n j v)
        have hl : ql n L Q j v = Q j v := by unfold ql; rw [ite_eq_right hs]
        have hwin := add_nonneg (windowInd_nonneg (n := n) (0 - hd n i u - 1 + L) (2 * L) j)
          (windowInd_nonneg (n := n) (a - hd n i u - 1 + L) (2 * L) j)
        rw [hl]
        nlinarith [mul_le_mul_of_nonneg_left hw hq, mul_nonneg hq hwin]
    have h1 := mul_le_mul_of_nonneg_left htri hq
    rw [mul_add] at h1
    linarith
  have s1 : ∑ j, ∑ v, Q j v * |(fZ n a ((i.val : ℤ) + j.val + 1) : ℝ) - fZ n a (hd n i u + j.val)|
      = 2 * ((min |arc n i u - 1| a : ℤ) : ℝ) := by
    rw [sum_mul_row hQ
      (fun j => |(fZ n a ((i.val : ℤ) + j.val + 1) : ℝ) - fZ n a (hd n i u + j.val)|)]
    have := sum_abs_shift_arc P i u
    exact_mod_cast this
  have s2 : ∑ j, ∑ v, Q j v * (windowInd n (0 - hd n i u - 1 + L) (2 * L) j
      + windowInd n (a - hd n i u - 1 + L) (2 * L) j) = 2 * L + 2 * L := by
    rw [sum_mul_row hQ (fun j => windowInd n (0 - hd n i u - 1 + L) (2 * L) j
      + windowInd n (a - hd n i u - 1 + L) (2 * L) j), Finset.sum_add_distrib,
      sum_windowInd _ _ hLn, sum_windowInd _ _ hLn]
    push_cast; ring
  have s3 : ∑ j, ∑ v, ql n L Q j v = wl n L Q := rfl
  have hsum := Finset.sum_le_sum fun j (_ : j ∈ (Finset.univ : Finset (ZMod n))) =>
    Finset.sum_le_sum fun v (_ : v ∈ (Finset.univ : Finset (ZMod n))) => hpt j v
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib] at hsum
  have hmin : ((min |arc n i u| a : ℤ) : ℝ) - 1 ≤ ((min |arc n i u - 1| a : ℤ) : ℝ) := by
    have := min_abs_sub_one_ge (arc n i u) a
    exact_mod_cast this
  unfold ebar
  linarith

theorem costBar_sub_shortCost_ge (P : Params n a) (hQ : Q ∈ doublyStochastic ℝ (ZMod n))
    (hLn : 2 * L ≤ n) :
    4 * sigL n a L Q - wl n L Q * (8 * L + 4 + 3 * wl n L Q)
      ≤ costBar n a Q - shortCost n a L Q := by
  have h1 : costBar n a Q
      = ∑ i, ∑ u, ∑ j, ∑ v, Q i u * Q j v * |(abar n a i j : ℝ) - bbar n a u v| := by
    unfold costBar
    exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
  have h2 : costBar n a Q - shortCost n a L Q
      = ∑ i, ∑ u, ∑ j, ∑ v, ql n L Q i u * (Q j v * |(abar n a i j : ℝ) - bbar n a u v|)
        + ∑ i, ∑ u, ∑ j, ∑ v,
            qs n L Q i u * ql n L Q j v * |(abar n a i j : ℝ) - bbar n a u v| := by
    rw [h1]
    unfold shortCost
    simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun u _ =>
      Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun v _ => ?_
    have e1 := qs_add_ql (L := L) (Q := Q) i u
    have e2 := qs_add_ql (L := L) (Q := Q) j v
    rw [← e1, ← e2]
    ring
  have h3 : ∑ i, ∑ u, ∑ j, ∑ v,
        qs n L Q i u * ql n L Q j v * |(abar n a i j : ℝ) - bbar n a u v|
      = ∑ i, ∑ u, ∑ j, ∑ v,
        ql n L Q i u * (qs n L Q j v * |(abar n a i j : ℝ) - bbar n a u v|) := by
    calc _ = ∑ j, ∑ v, ∑ i, ∑ u,
          qs n L Q i u * ql n L Q j v * |(abar n a i j : ℝ) - bbar n a u v| := sum4_swap _
      _ = _ := by
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun v _ =>
            Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun u _ => ?_
          rw [abar_symm i j, bbar_symm u v]
          ring
  have h4 : costBar n a Q - shortCost n a L Q = ∑ i, ∑ u, ql n L Q i u * (ebar n a Q i u
      + ∑ j, ∑ v, qs n L Q j v * |(abar n a i j : ℝ) - bbar n a u v|) := by
    rw [h2, h3]
    unfold ebar
    simp only [mul_add, Finset.mul_sum, Finset.sum_add_distrib]
  have hrow : ∀ i u : ZMod n,
      ql n L Q i u * (4 * ((min |arc n i u| a : ℤ) : ℝ))
          - ql n L Q i u * (8 * L + 4 + 3 * wl n L Q)
        ≤ ql n L Q i u * (ebar n a Q i u
          + ∑ j, ∑ v, qs n L Q j v * |(abar n a i j : ℝ) - bbar n a u v|) := by
    intro i u
    have hl := ql_nonneg (L := L) hQ i u
    have he := ebar_ge (L := L) P hQ hLn i u
    have hsplit : ebar n a Q i u
        = ∑ j, ∑ v, qs n L Q j v * |(abar n a i j : ℝ) - bbar n a u v|
          + ∑ j, ∑ v, ql n L Q j v * |(abar n a i j : ℝ) - bbar n a u v| := by
      unfold ebar
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [← add_mul, qs_add_ql]
    have hle : ∑ j, ∑ v, ql n L Q j v * |(abar n a i j : ℝ) - bbar n a u v| ≤ wl n L Q := by
      unfold wl
      refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun v _ => ?_
      have h1 := abs_abar_sub_bbar_le P i j u v
      have h2 := ql_nonneg (L := L) hQ j v
      nlinarith
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left (by linarith) hl
  have e1 : ∑ i, ∑ u, ql n L Q i u * (4 * ((min |arc n i u| a : ℤ) : ℝ)) = 4 * sigL n a L Q := by
    unfold sigL
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    ring
  have e2 : ∑ i, ∑ u, ql n L Q i u * (8 * L + 4 + 3 * wl n L Q)
      = wl n L Q * (8 * L + 4 + 3 * wl n L Q) := by
    simp only [← Finset.sum_mul]
    rfl
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset (ZMod n))) =>
    Finset.sum_le_sum fun u (_ : u ∈ (Finset.univ : Finset (ZMod n))) => hrow i u
  simp only [Finset.sum_sub_distrib] at hsum
  rw [h4]
  linarith

end B0035
