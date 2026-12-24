module

public import B0035.DiagonalSplit
import Mathlib.Algebra.Order.Star.Int
import Mathlib.Algebra.Order.Star.Real

@[expose] public section

open Finset

namespace B0035
open Statements

variable {n a L : ℕ} [NeZero n] {Q : Matrix (ZMod n) (ZMod n) ℝ}

theorem count_add_two_mul {m : ℕ} (hm : n = 2 * m) (w : ℤ) (k : ℕ) (hk : k ≤ m) :
    ∑ i : ZMod n, (if (w + 2 * (i.val : ℤ)) % n < (2 * k : ℕ) then (1 : ℝ) else 0) = 2 * k := by
  rw [← count_sub_two_mul hm w k hk]
  refine Fintype.sum_equiv (Equiv.neg (ZMod n)) _ _ fun i => ?_
  have hd : (n : ℤ) ∣ (w + 2 * (i.val : ℤ)) - (w - 2 * ((-i).val : ℤ)) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_add, Int.cast_sub,
      Int.cast_mul, Int.cast_mul, Int.cast_ofNat, cast_val, cast_val]
    ring
  have hmod : (w - 2 * ((-i).val : ℤ)) % n = (w + 2 * (i.val : ℤ)) % n :=
    Int.ModEq.eq ((Int.modEq_iff_dvd).mpr hd)
  simp only [Equiv.neg_apply, hmod]

theorem val_two_mul_add_one (i : ZMod n) :
    (((2 * i + 1).val : ℕ) : ℤ) = (1 + 2 * (i.val : ℤ)) % n := by
  have e : (2 * i + 1 : ZMod n) = ((1 + 2 * (i.val : ℤ) : ℤ) : ZMod n) := by
    rw [Int.cast_add, Int.cast_mul, Int.cast_one, Int.cast_ofNat, cast_val]; ring
  rw [e, ZMod.val_intCast]

theorem val_two_mul (u : ZMod n) : (((2 * u).val : ℕ) : ℤ) = (0 + 2 * (u.val : ℤ)) % n := by
  have e : (2 * u : ZMod n) = ((0 + 2 * (u.val : ℤ) : ℤ) : ZMod n) := by
    rw [Int.cast_add, Int.cast_mul, Int.cast_zero, Int.cast_ofNat, cast_val]; ring
  rw [e, ZMod.val_intCast]

noncomputable def badRow (n a L : ℕ) (i : ZMod n) : ℝ :=
  (if (1 + 2 * (i.val : ℤ)) % n < (2 * (L + 1) : ℕ) then 1 else 0)
    + (if ((2 * L : ℕ) - (a : ℤ) + 2 * (i.val : ℤ)) % n < (2 * L : ℕ) then 1 else 0)

noncomputable def badCol (n a L : ℕ) (u : ZMod n) : ℝ :=
  (if (0 + 2 * (u.val : ℤ)) % n < (2 * L : ℕ) then 1 else 0)
    + (if ((2 * L + 1 : ℕ) - (a : ℤ) + 2 * (u.val : ℤ)) % n < (2 * (L + 1) : ℕ) then 1 else 0)

omit [NeZero n] in
theorem badRow_nonneg (i : ZMod n) : 0 ≤ badRow n a L i := by
  unfold badRow; apply add_nonneg <;> split_ifs <;> norm_num

omit [NeZero n] in
theorem badCol_nonneg (u : ZMod n) : 0 ≤ badCol n a L u := by
  unfold badCol; apply add_nonneg <;> split_ifs <;> norm_num

theorem sum_badRow (P : Params n a) (hL : 2 * L + 1 ≤ a) : ∑ i, badRow n a L i = 4 * L + 2 := by
  obtain ⟨m, hm⟩ := P.even
  have hn2 : n = 2 * m := by omega
  have hk : L + 1 ≤ m := by have := P.two_a; omega
  unfold badRow
  rw [Finset.sum_add_distrib, count_add_two_mul hn2 _ _ hk, count_add_two_mul hn2 _ _ (by omega)]
  push_cast; ring

theorem sum_badCol (P : Params n a) (hL : 2 * L + 1 ≤ a) : ∑ u, badCol n a L u = 4 * L + 2 := by
  obtain ⟨m, hm⟩ := P.even
  have hn2 : n = 2 * m := by omega
  have hk : L + 1 ≤ m := by have := P.two_a; omega
  unfold badCol
  rw [Finset.sum_add_distrib, count_add_two_mul hn2 _ _ (by omega), count_add_two_mul hn2 _ _ hk]
  push_cast; ring

theorem one_le_badRow (i : ZMod n) (hfa : (2 * i + 1).val < a)
    (hbad : ¬ (2 * L + 1 ≤ (2 * i + 1).val ∧ (2 * i + 1).val + 2 * L ≤ a)) :
    1 ≤ badRow n a L i := by
  have hn := npos (n := n)
  have hx := val_two_mul_add_one i
  have hxn := ZMod.val_lt (2 * i + 1)
  unfold badRow
  by_cases h1 : (2 * i + 1).val ≤ 2 * L
  · have : (1 + 2 * (i.val : ℤ)) % n < (2 * (L + 1) : ℕ) := by rw [← hx]; push_cast; omega
    rw [ite_eq_left this]
    have : (0 : ℝ) ≤ if ((2 * L : ℕ) - (a : ℤ) + 2 * (i.val : ℤ)) % n < (2 * L : ℕ)
        then 1 else 0 := by split_ifs <;> norm_num
    linarith
  · have h2 : a < (2 * i + 1).val + 2 * L := by omega
    obtain ⟨q, hq⟩ : ∃ q : ℤ, 1 + 2 * (i.val : ℤ) = ((2 * i + 1).val : ℤ) + n * q :=
      ⟨(1 + 2 * (i.val : ℤ)) / n, by
        rw [hx]; have := Int.mul_ediv_add_emod (1 + 2 * (i.val : ℤ)) n; linarith⟩
    have e : ((2 * L : ℕ) - (a : ℤ) + 2 * (i.val : ℤ)) % n
        = ((2 * i + 1).val : ℤ) - 1 + 2 * L - a := by
      rw [show ((2 * L : ℕ) - (a : ℤ) + 2 * (i.val : ℤ))
          = (((2 * i + 1).val : ℤ) - 1 + 2 * L - a) + n * q by push_cast; linarith,
        Int.add_mul_emod_self_left]
      exact Int.emod_eq_of_lt (by omega) (by omega)
    have : ((2 * L : ℕ) - (a : ℤ) + 2 * (i.val : ℤ)) % n < (2 * L : ℕ) := by
      rw [e]; push_cast; omega
    rw [ite_eq_left this]
    have : (0 : ℝ) ≤ if (1 + 2 * (i.val : ℤ)) % n < (2 * (L + 1) : ℕ) then 1 else 0 := by
      split_ifs <;> norm_num
    linarith

theorem one_le_badCol (hL : 2 * L + 1 ≤ a) (u : ZMod n)
    (hfa : (2 * u).val < a) (hbad : ¬ (2 * L ≤ (2 * u).val + 1 ∧ (2 * u).val + 2 * L + 2 ≤ a)) :
    1 ≤ badCol n a L u := by
  have hn := npos (n := n)
  have hy := val_two_mul u
  have hyn := ZMod.val_lt (2 * u)
  unfold badCol
  by_cases h1 : (2 * u).val + 1 < 2 * L
  · have : (0 + 2 * (u.val : ℤ)) % n < (2 * L : ℕ) := by rw [← hy]; push_cast; omega
    rw [ite_eq_left this]
    have : (0 : ℝ) ≤ if ((2 * L + 1 : ℕ) - (a : ℤ) + 2 * (u.val : ℤ)) % n < (2 * (L + 1) : ℕ)
        then 1 else 0 := by split_ifs <;> norm_num
    linarith
  · have h2 : a < (2 * u).val + 2 * L + 2 := by omega
    obtain ⟨q, hq⟩ : ∃ q : ℤ, 0 + 2 * (u.val : ℤ) = ((2 * u).val : ℤ) + n * q :=
      ⟨(0 + 2 * (u.val : ℤ)) / n, by
        rw [hy]; have := Int.mul_ediv_add_emod (0 + 2 * (u.val : ℤ)) n; linarith⟩
    have e : ((2 * L + 1 : ℕ) - (a : ℤ) + 2 * (u.val : ℤ)) % n
        = ((2 * u).val : ℤ) + 2 * L + 1 - a := by
      rw [show ((2 * L + 1 : ℕ) - (a : ℤ) + 2 * (u.val : ℤ))
          = (((2 * u).val : ℤ) + 2 * L + 1 - a) + n * q by push_cast; linarith,
        Int.add_mul_emod_self_left]
      exact Int.emod_eq_of_lt (by omega) (by omega)
    have : ((2 * L + 1 : ℕ) - (a : ℤ) + 2 * (u.val : ℤ)) % n < (2 * (L + 1) : ℕ) := by
      rw [e]; push_cast; omega
    rw [ite_eq_left this]
    have : (0 : ℝ) ≤ if (0 + 2 * (u.val : ℤ)) % n < (2 * L : ℕ) then 1 else 0 := by
      split_ifs <;> norm_num
    linarith

theorem fV_pair_row (P : Params n a) (i u v : ZMod n) (hx1 : 2 * L + 1 ≤ (2 * i + 1).val)
    (hx2 : (2 * i + 1).val + 2 * L ≤ a) (hu : |arc n i u| ≤ L) (hv : |arc n i v| ≤ L) :
    fV n a (u + v) = 1 := by
  have hx := val_two_mul_add_one i
  obtain ⟨q, hq⟩ : ∃ q : ℤ, 1 + 2 * (i.val : ℤ) = ((2 * i + 1).val : ℤ) + n * q :=
    ⟨(1 + 2 * (i.val : ℤ)) / n, by
        rw [hx]; have := Int.mul_ediv_add_emod (1 + 2 * (i.val : ℤ)) n; linarith⟩
  have huv : u + v
      = (((((2 * i + 1).val : ℤ) + (arc n i u + arc n i v - 1)) + n * q : ℤ) : ZMod n) := by
    rw [show (((2 * i + 1).val : ℤ) + (arc n i u + arc n i v - 1)) + n * q
        = hd n i u + hd n i v by unfold hd; linarith, Int.cast_add, hd_cast, hd_cast]
  rw [huv, fZ_cast, fZ_periodic]
  obtain ⟨h1, h2⟩ := abs_le.mp hu
  obtain ⟨h3, h4⟩ := abs_le.mp hv
  have ha := P.a_le
  rw [fZ_of_lt ha (by omega) (by omega), ite_eq_left (by omega)]

theorem fV_pair_col (P : Params n a) (i j u : ZMod n) (hy1 : 2 * L ≤ (2 * u).val + 1)
    (hy2 : (2 * u).val + 2 * L + 2 ≤ a) (hi : |arc n i u| ≤ L) (hj : |arc n j u| ≤ L) :
    fV n a (i + j + 1) = 1 := by
  have hy := val_two_mul u
  obtain ⟨q, hq⟩ : ∃ q : ℤ, 0 + 2 * (u.val : ℤ) = ((2 * u).val : ℤ) + n * q :=
    ⟨(0 + 2 * (u.val : ℤ)) / n, by
        rw [hy]; have := Int.mul_ediv_add_emod (0 + 2 * (u.val : ℤ)) n; linarith⟩
  have hci : (i : ZMod n) = u - (arc n i u : ZMod n) := by
    have h := hd_cast i u
    unfold hd at h
    rw [Int.cast_add, cast_val] at h
    linear_combination h
  have hcj : (j : ZMod n) = u - (arc n j u : ZMod n) := by
    have h := hd_cast j u
    unfold hd at h
    rw [Int.cast_add, cast_val] at h
    linear_combination h
  have hij : i + j + 1
      = (((((2 * u).val : ℤ) - (arc n i u + arc n j u - 1)) + n * q : ℤ) : ZMod n) := by
    rw [show (((2 * u).val : ℤ) - (arc n i u + arc n j u - 1)) + n * q
        = 2 * (u.val : ℤ) - arc n i u - arc n j u + 1 by linarith]
    conv_lhs => rw [hci, hcj]
    rw [Int.cast_add, Int.cast_sub, Int.cast_sub, Int.cast_mul, Int.cast_one, Int.cast_ofNat,
      cast_val]
    ring
  rw [hij, fZ_cast, fZ_periodic]
  obtain ⟨h1, h2⟩ := abs_le.mp hi
  obtain ⟨h3, h4⟩ := abs_le.mp hj
  have ha := P.a_le
  rw [fZ_of_lt ha (by omega) (by omega), ite_eq_left (by omega)]

theorem fV_eq_ite (P : Params n a) (x : ZMod n) : fV n a x = if x.val < a then 1 else 0 := by
  unfold fV
  rw [fZ_of_lt P.a_le (by positivity) (by exact_mod_cast ZMod.val_lt x)]
  simp only [Nat.cast_lt]

theorem val_lt_of_fV (P : Params n a) {x : ZMod n} (h : (fV n a x : ℝ) = 1) : x.val < a := by
  rw [fV_eq_ite P] at h
  by_contra hc
  rw [ite_eq_right hc] at h
  norm_num at h

theorem gRow_eq (Q : Matrix (ZMod n) (ZMod n) ℝ) :
    gRow n a Q = ∑ i, (fV n a (2 * i + 1) : ℝ) *
      ∑ u, ∑ v, (if u = v then 0 else Q i u * Q i v * (2 * fV n a (u + v) - 1)) := by
  unfold gRow
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  split_ifs <;> ring

omit [NeZero n] in
theorem sum3_comm [Fintype (ZMod n)] (F : ZMod n → ZMod n → ZMod n → ℝ) :
    ∑ i, ∑ j, ∑ u, F i j u = ∑ u, ∑ i, ∑ j, F i j u := by
  calc ∑ i, ∑ j, ∑ u, F i j u = ∑ i, ∑ u, ∑ j, F i j u :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ u, ∑ i, ∑ j, F i j u := Finset.sum_comm

theorem gCol_eq (Q : Matrix (ZMod n) (ZMod n) ℝ) :
    gCol n a Q = ∑ u, (fV n a (2 * u) : ℝ) *
      ∑ i, ∑ j, (if i = j then 0 else Q i u * Q j u * (2 * fV n a (i + j + 1) - 1)) := by
  unfold gCol
  have e : ∀ i j : ZMod n, (if i = j then (0 : ℝ) else
      ∑ u, Q i u * Q j u * ((fV n a (2 * u) : ℝ) * (2 * fV n a (i + j + 1) - 1)))
      = ∑ u, (fV n a (2 * u) : ℝ) *
          (if i = j then 0 else Q i u * Q j u * (2 * fV n a (i + j + 1) - 1)) := by
    intro i j
    split_ifs
    · simp
    · exact Finset.sum_congr rfl fun u _ => by ring
  simp only [e]
  rw [sum3_comm]
  simp only [Finset.mul_sum]

theorem offdiag_split (x : ZMod n → ℝ) (F : ZMod n → ZMod n → ℝ) (hx : ∑ u, x u = 1) :
    ∑ u, ∑ v, (if u = v then 0 else x u * x v * (2 * F u v - 1))
      = (1 - ∑ u, x u * x u) - 2 * ∑ u, ∑ v, (if u = v then 0 else x u * x v * (1 - F u v)) := by
  have e : ∀ u v, (if u = v then (0 : ℝ) else x u * x v * (2 * F u v - 1))
      = (if u = v then 0 else x u * x v) - 2 * (if u = v then 0 else x u * x v * (1 - F u v)) := by
    intro u v; split_ifs <;> ring
  simp only [e, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have h1 : ∑ u, ∑ v, (if u = v then (0 : ℝ) else x u * x v) = 1 - ∑ u, x u * x u := by
    rw [Finset.sum_congr rfl fun u _ => sum_ite_eq_zero u (fun v => x u * x v),
      Finset.sum_sub_distrib, ← Finset.sum_mul_sum, hx]
    ring
  rw [h1]

theorem row_zero_pairs (P : Params n a) (hQ : Q ∈ doublyStochastic ℝ (ZMod n)) (i : ZMod n)
    (hfa : (2 * i + 1).val < a) :
    ∑ u, ∑ v, (if u = v then (0 : ℝ) else Q i u * Q i v * (1 - fV n a (u + v)))
      ≤ badRow n a L i + 2 * (1 - mrow n L Q i) := by
  have hq : ∀ u, 0 ≤ Q i u := fun u => nonneg_of_mem_doublyStochastic hQ
  have hf : ∀ u v, 0 ≤ 1 - (fV n a (u + v) : ℝ) ∧ 1 - (fV n a (u + v) : ℝ) ≤ 1 := fun u v => by
    have h0 : (0 : ℝ) ≤ fV n a (u + v) := by exact_mod_cast fV_nonneg P (u + v)
    have h1 : (fV n a (u + v) : ℝ) ≤ 1 := by exact_mod_cast fV_le_one P (u + v)
    constructor <;> linarith
  have hc1 : ∑ u, ∑ v, (if u = v then (0 : ℝ) else Q i u * Q i v * (1 - fV n a (u + v)))
      ≤ ∑ u, ∑ v, Q i u * Q i v * (1 - fV n a (u + v)) :=
    Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => by
      split_ifs
      · exact mul_nonneg (mul_nonneg (hq u) (hq v)) (hf u v).1
      · exact le_rfl
  have hsplit : ∀ u v, Q i u * Q i v * (1 - (fV n a (u + v) : ℝ))
      = qs n L Q i u * qs n L Q i v * (1 - fV n a (u + v))
        + (Q i u * Q i v - qs n L Q i u * qs n L Q i v) * (1 - fV n a (u + v)) := fun u v => by
    ring
  have hlong : ∑ u, ∑ v, (Q i u * Q i v - qs n L Q i u * qs n L Q i v) * (1 - fV n a (u + v))
      ≤ 2 * (1 - mrow n L Q i) := by
    have hle : ∀ u v, (Q i u * Q i v - qs n L Q i u * qs n L Q i v) * (1 - (fV n a (u + v) : ℝ))
        ≤ Q i u * Q i v - qs n L Q i u * qs n L Q i v := fun u v => by
      have hd : 0 ≤ Q i u * Q i v - qs n L Q i u * qs n L Q i v := by
        have := mul_le_mul (qs_le (L := L) hQ i u) (qs_le (L := L) hQ i v)
          (qs_nonneg hQ i v) (hq u)
        linarith
      nlinarith [(hf u v).1, (hf u v).2]
    have hsum : ∑ u, ∑ v, (Q i u * Q i v - qs n L Q i u * qs n L Q i v)
        = 1 - mrow n L Q i * mrow n L Q i := by
      simp only [Finset.sum_sub_distrib]
      rw [← Finset.sum_mul_sum, ← Finset.sum_mul_sum, sum_row_of_mem_doublyStochastic hQ]
      unfold mrow; ring
    have hm0 : 0 ≤ mrow n L Q i := Finset.sum_nonneg fun u _ => qs_nonneg hQ i u
    have hm1 := mrow_le_one (L := L) hQ i
    calc _ ≤ ∑ u, ∑ v, (Q i u * Q i v - qs n L Q i u * qs n L Q i v) :=
          Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => hle u v
      _ = 1 - mrow n L Q i * mrow n L Q i := hsum
      _ ≤ 2 * (1 - mrow n L Q i) := by nlinarith
  have hshort : ∑ u, ∑ v, qs n L Q i u * qs n L Q i v * (1 - fV n a (u + v))
      ≤ badRow n a L i := by
    by_cases hgood : 2 * L + 1 ≤ (2 * i + 1).val ∧ (2 * i + 1).val + 2 * L ≤ a
    · have hz : ∀ u v, qs n L Q i u * qs n L Q i v * (1 - (fV n a (u + v) : ℝ)) = 0 := by
        intro u v
        by_cases hu : |arc n i u| ≤ L
        · by_cases hv : |arc n i v| ≤ L
          · rw [fV_pair_row P i u v hgood.1 hgood.2 hu hv]; simp
          · rw [qs_of_long hv]; ring
        · rw [qs_of_long hu]; ring
      simp only [hz, Finset.sum_const_zero]
      exact badRow_nonneg i
    · have h1 := one_le_badRow (L := L) i hfa hgood
      have hm0 : 0 ≤ mrow n L Q i := Finset.sum_nonneg fun u _ => qs_nonneg hQ i u
      have hm1 := mrow_le_one (L := L) hQ i
      calc ∑ u, ∑ v, qs n L Q i u * qs n L Q i v * (1 - fV n a (u + v))
          ≤ ∑ u, ∑ v, qs n L Q i u * qs n L Q i v :=
            Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => by
              have := mul_nonneg (qs_nonneg (L := L) hQ i u) (qs_nonneg (L := L) hQ i v)
              nlinarith [(hf u v).1, (hf u v).2]
        _ = mrow n L Q i * mrow n L Q i := by rw [← Finset.sum_mul_sum]; rfl
        _ ≤ badRow n a L i := by nlinarith
  calc _ ≤ ∑ u, ∑ v, Q i u * Q i v * (1 - fV n a (u + v)) := hc1
    _ = ∑ u, ∑ v, qs n L Q i u * qs n L Q i v * (1 - fV n a (u + v))
        + ∑ u, ∑ v, (Q i u * Q i v - qs n L Q i u * qs n L Q i v) * (1 - fV n a (u + v)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun v _ => hsplit u v
    _ ≤ badRow n a L i + 2 * (1 - mrow n L Q i) := add_le_add hshort hlong

theorem gRow_ge (P : Params n a) (hQ : Q ∈ doublyStochastic ℝ (ZMod n)) (hL : 2 * L + 1 ≤ a) :
    (∑ i, (fV n a (2 * i + 1) : ℝ) * (1 - (2 * prow n L Q i - 1) ^ 2)) / 2 - 8 * L - 4
      - 6 * wl n L Q ≤ gRow n a Q := by
  rw [gRow_eq]
  have hrow : ∀ i, (fV n a (2 * i + 1) : ℝ) * ((1 - (2 * prow n L Q i - 1) ^ 2) / 2
        - 6 * (1 - mrow n L Q i)) - 2 * badRow n a L i
      ≤ (fV n a (2 * i + 1) : ℝ) *
        ∑ u, ∑ v, (if u = v then 0 else Q i u * Q i v * (2 * fV n a (u + v) - 1)) := by
    intro i
    have hb0 := badRow_nonneg (a := a) (L := L) i
    rcases fV_real_cases P (2 * i + 1) with hf | hf
    · rw [hf]; linarith
    · have hfa := val_lt_of_fV P hf
      rw [hf, one_mul, one_mul, offdiag_split (fun u => Q i u) (fun u v => (fV n a (u + v) : ℝ))
        (sum_row_of_mem_doublyStochastic hQ i)]
      have h1 := row_zero_pairs (L := L) P hQ i hfa
      have h2 := sq_gain_row (L := L) hQ i
      linarith
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset (ZMod n))) => hrow i
  have hb := sum_badRow (L := L) P hL
  have hW : ∑ i, (fV n a (2 * i + 1) : ℝ) * (1 - mrow n L Q i) ≤ wl n L Q := by
    unfold wl
    refine Finset.sum_le_sum fun i _ => ?_
    have h1 := mrow_add (L := L) hQ i
    have hm1 := mrow_le_one (L := L) hQ i
    have hf0 : (0 : ℝ) ≤ fV n a (2 * i + 1) := by exact_mod_cast fV_nonneg P _
    have hf1 : (fV n a (2 * i + 1) : ℝ) ≤ 1 := by exact_mod_cast fV_le_one P _
    nlinarith
  have e1 : ∑ i, ((fV n a (2 * i + 1) : ℝ) * ((1 - (2 * prow n L Q i - 1) ^ 2) / 2
        - 6 * (1 - mrow n L Q i)) - 2 * badRow n a L i)
      = (∑ i, (fV n a (2 * i + 1) : ℝ) * (1 - (2 * prow n L Q i - 1) ^ 2)) / 2
        - 6 * ∑ i, (fV n a (2 * i + 1) : ℝ) * (1 - mrow n L Q i)
        - 2 * ∑ i, badRow n a L i := by
    rw [Finset.sum_div, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e1, hb] at hsum
  linarith

theorem col_zero_pairs (P : Params n a) (hQ : Q ∈ doublyStochastic ℝ (ZMod n))
    (hL : 2 * L + 1 ≤ a) (u : ZMod n) (hfa : (2 * u).val < a) :
    ∑ i, ∑ j, (if i = j then (0 : ℝ) else Q i u * Q j u * (1 - fV n a (i + j + 1)))
      ≤ badCol n a L u + 2 * (1 - mcol n L Q u) := by
  have hq : ∀ i, 0 ≤ Q i u := fun i => nonneg_of_mem_doublyStochastic hQ
  have hf : ∀ i j, 0 ≤ 1 - (fV n a (i + j + 1) : ℝ) ∧ 1 - (fV n a (i + j + 1) : ℝ) ≤ 1 :=
    fun i j => by
      have h0 : (0 : ℝ) ≤ fV n a (i + j + 1) := by exact_mod_cast fV_nonneg P _
      have h1 : (fV n a (i + j + 1) : ℝ) ≤ 1 := by exact_mod_cast fV_le_one P _
      constructor <;> linarith
  have hc1 : ∑ i, ∑ j, (if i = j then (0 : ℝ) else Q i u * Q j u * (1 - fV n a (i + j + 1)))
      ≤ ∑ i, ∑ j, Q i u * Q j u * (1 - fV n a (i + j + 1)) :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
      split_ifs
      · exact mul_nonneg (mul_nonneg (hq i) (hq j)) (hf i j).1
      · exact le_rfl
  have hlong : ∑ i, ∑ j, (Q i u * Q j u - qs n L Q i u * qs n L Q j u) * (1 - fV n a (i + j + 1))
      ≤ 2 * (1 - mcol n L Q u) := by
    have hle : ∀ i j, (Q i u * Q j u - qs n L Q i u * qs n L Q j u) * (1 - (fV n a (i + j + 1) : ℝ))
        ≤ Q i u * Q j u - qs n L Q i u * qs n L Q j u := fun i j => by
      have hd : 0 ≤ Q i u * Q j u - qs n L Q i u * qs n L Q j u := by
        have := mul_le_mul (qs_le (L := L) hQ i u) (qs_le (L := L) hQ j u)
          (qs_nonneg hQ j u) (hq i)
        linarith
      nlinarith [(hf i j).1, (hf i j).2]
    have hsum : ∑ i, ∑ j, (Q i u * Q j u - qs n L Q i u * qs n L Q j u)
        = 1 - mcol n L Q u * mcol n L Q u := by
      simp only [Finset.sum_sub_distrib]
      rw [← Finset.sum_mul_sum, ← Finset.sum_mul_sum, sum_col_of_mem_doublyStochastic hQ]
      unfold mcol; ring
    have hm0 : 0 ≤ mcol n L Q u := Finset.sum_nonneg fun i _ => qs_nonneg hQ i u
    have hm1 := mcol_le_one (L := L) hQ u
    calc _ ≤ ∑ i, ∑ j, (Q i u * Q j u - qs n L Q i u * qs n L Q j u) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hle i j
      _ = 1 - mcol n L Q u * mcol n L Q u := hsum
      _ ≤ 2 * (1 - mcol n L Q u) := by nlinarith
  have hshort : ∑ i, ∑ j, qs n L Q i u * qs n L Q j u * (1 - fV n a (i + j + 1))
      ≤ badCol n a L u := by
    by_cases hgood : 2 * L ≤ (2 * u).val + 1 ∧ (2 * u).val + 2 * L + 2 ≤ a
    · have hz : ∀ i j, qs n L Q i u * qs n L Q j u * (1 - (fV n a (i + j + 1) : ℝ)) = 0 := by
        intro i j
        by_cases hi : |arc n i u| ≤ L
        · by_cases hj : |arc n j u| ≤ L
          · rw [fV_pair_col P i j u hgood.1 hgood.2 hi hj]; simp
          · rw [qs_of_long hj]; ring
        · rw [qs_of_long hi]; ring
      simp only [hz, Finset.sum_const_zero]
      exact badCol_nonneg u
    · have h1 := one_le_badCol (L := L) hL u hfa hgood
      have hm0 : 0 ≤ mcol n L Q u := Finset.sum_nonneg fun i _ => qs_nonneg hQ i u
      have hm1 := mcol_le_one (L := L) hQ u
      calc ∑ i, ∑ j, qs n L Q i u * qs n L Q j u * (1 - fV n a (i + j + 1))
          ≤ ∑ i, ∑ j, qs n L Q i u * qs n L Q j u :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
              have := mul_nonneg (qs_nonneg (L := L) hQ i u) (qs_nonneg (L := L) hQ j u)
              nlinarith [(hf i j).1, (hf i j).2]
        _ = mcol n L Q u * mcol n L Q u := by rw [← Finset.sum_mul_sum]; rfl
        _ ≤ badCol n a L u := by nlinarith
  calc _ ≤ ∑ i, ∑ j, Q i u * Q j u * (1 - fV n a (i + j + 1)) := hc1
    _ = ∑ i, ∑ j, qs n L Q i u * qs n L Q j u * (1 - fV n a (i + j + 1))
        + ∑ i, ∑ j, (Q i u * Q j u - qs n L Q i u * qs n L Q j u) * (1 - fV n a (i + j + 1)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
    _ ≤ badCol n a L u + 2 * (1 - mcol n L Q u) := add_le_add hshort hlong

theorem gCol_ge (P : Params n a) (hQ : Q ∈ doublyStochastic ℝ (ZMod n)) (hL : 2 * L + 1 ≤ a) :
    (∑ u, (fV n a (2 * u) : ℝ) * (1 - (2 * pcol n L Q u - 1) ^ 2)) / 2 - 8 * L - 4
      - 6 * wl n L Q ≤ gCol n a Q := by
  rw [gCol_eq]
  have hcol : ∀ u, (fV n a (2 * u) : ℝ) * ((1 - (2 * pcol n L Q u - 1) ^ 2) / 2
        - 6 * (1 - mcol n L Q u)) - 2 * badCol n a L u
      ≤ (fV n a (2 * u) : ℝ) *
        ∑ i, ∑ j, (if i = j then 0 else Q i u * Q j u * (2 * fV n a (i + j + 1) - 1)) := by
    intro u
    have hb0 := badCol_nonneg (a := a) (L := L) u
    rcases fV_real_cases P (2 * u) with hf | hf
    · rw [hf]; linarith
    · have hfa := val_lt_of_fV P hf
      rw [hf, one_mul, one_mul, offdiag_split (fun i => Q i u)
        (fun i j => (fV n a (i + j + 1) : ℝ)) (sum_col_of_mem_doublyStochastic hQ u)]
      have h1 := col_zero_pairs (L := L) P hQ hL u hfa
      have h2 := sq_gain_col (L := L) hQ u
      linarith
  have hsum := Finset.sum_le_sum fun u (_ : u ∈ (Finset.univ : Finset (ZMod n))) => hcol u
  have hb := sum_badCol (L := L) P hL
  have hW : ∑ u, (fV n a (2 * u) : ℝ) * (1 - mcol n L Q u) ≤ wl n L Q := by
    rw [wl_eq_col]
    refine Finset.sum_le_sum fun u _ => ?_
    have h1 := mcol_add (L := L) hQ u
    have hm1 := mcol_le_one (L := L) hQ u
    have hf0 : (0 : ℝ) ≤ fV n a (2 * u) := by exact_mod_cast fV_nonneg P _
    have hf1 : (fV n a (2 * u) : ℝ) ≤ 1 := by exact_mod_cast fV_le_one P _
    nlinarith
  have e1 : ∑ u, ((fV n a (2 * u) : ℝ) * ((1 - (2 * pcol n L Q u - 1) ^ 2) / 2
        - 6 * (1 - mcol n L Q u)) - 2 * badCol n a L u)
      = (∑ u, (fV n a (2 * u) : ℝ) * (1 - (2 * pcol n L Q u - 1) ^ 2)) / 2
        - 6 * ∑ u, (fV n a (2 * u) : ℝ) * (1 - mcol n L Q u)
        - 2 * ∑ u, badCol n a L u := by
    rw [Finset.sum_div, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun u _ => by ring
  rw [e1, hb] at hsum
  linarith

end B0035
