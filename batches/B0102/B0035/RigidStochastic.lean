module

public import B0035.Automorphism
public import B0035.MainInequality
import Mathlib.Algebra.Order.Star.Int

@[expose] public section

open Finset

namespace B0035
open Statements

noncomputable section

def localCost (n a : ℕ) [NeZero n] (Q : Matrix (ZMod n) (ZMod n) ℝ) (i u : ZMod n) : ℝ :=
  ∑ j, ∑ v, Q j v * |(aadj n a i j : ℝ) - badj n a u v|

def reidx (n a : ℕ) (Q : Matrix (ZMod n) (ZMod n) ℝ) (δ : ZMod n) (r : Bool) :
    Matrix (ZMod n) (ZMod n) ℝ := fun i w => Q i (autB n a δ r w)

end

variable {n a : ℕ} [NeZero n] {Q : Matrix (ZMod n) (ZMod n) ℝ}

theorem localCost_nonneg (hQ : Q ∈ doublyStochastic ℝ (ZMod n)) (i u : ZMod n) :
    0 ≤ localCost n a Q i u :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    mul_nonneg (nonneg_of_mem_doublyStochastic hQ) (abs_nonneg _)

theorem cost_eq_sum_localCost (Q : Matrix (ZMod n) (ZMod n) ℝ) :
    cost n a Q = ∑ i, ∑ u, Q i u * localCost n a Q i u := by
  unfold cost localCost
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun v _ => by ring

theorem row_avg_abs (hQ : Q ∈ doublyStochastic ℝ (ZMod n)) (k : ZMod n) (X : ℝ)
    (Y : ZMod n → ℝ) : |X - ∑ w, Q k w * Y w| ≤ ∑ w, Q k w * |X - Y w| := by
  have e : X - ∑ w, Q k w * Y w = ∑ w, Q k w * (X - Y w) := by
    simp only [mul_sub, Finset.sum_sub_distrib]
    rw [← Finset.sum_mul, sum_row_of_mem_doublyStochastic hQ, one_mul]
  rw [e]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
  exact Finset.sum_congr rfl fun w _ => by
    rw [abs_mul, abs_of_nonneg (nonneg_of_mem_doublyStochastic hQ)]

theorem col_avg_abs (hQ : Q ∈ doublyStochastic ℝ (ZMod n)) (w : ZMod n) (X : ℝ)
    (Y : ZMod n → ℝ) : |X - ∑ k, Q k w * Y k| ≤ ∑ k, Q k w * |X - Y k| := by
  have e : X - ∑ k, Q k w * Y k = ∑ k, Q k w * (X - Y k) := by
    simp only [mul_sub, Finset.sum_sub_distrib]
    rw [← Finset.sum_mul, sum_col_of_mem_doublyStochastic hQ, one_mul]
  rw [e]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
  exact Finset.sum_congr rfl fun k _ => by
    rw [abs_mul, abs_of_nonneg (nonneg_of_mem_doublyStochastic hQ)]

theorem row_contract (hQ : Q ∈ doublyStochastic ℝ (ZMod n)) (Y : ZMod n → ℝ) :
    ∑ k, |∑ w, Q k w * Y w| ≤ ∑ w, |Y w| := by
  calc ∑ k, |∑ w, Q k w * Y w| ≤ ∑ k, ∑ w, Q k w * |Y w| :=
        Finset.sum_le_sum fun k _ => (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq
          (Finset.sum_congr rfl fun w _ => by
            rw [abs_mul, abs_of_nonneg (nonneg_of_mem_doublyStochastic hQ)]))
    _ = ∑ w, |Y w| := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun w _ => by
          rw [← Finset.sum_mul, sum_col_of_mem_doublyStochastic hQ, one_mul]

theorem col_contract (hQ : Q ∈ doublyStochastic ℝ (ZMod n)) (Y : ZMod n → ℝ) :
    ∑ w, |∑ k, Q k w * Y k| ≤ ∑ k, |Y k| := by
  calc ∑ w, |∑ k, Q k w * Y k| ≤ ∑ w, ∑ k, Q k w * |Y k| :=
        Finset.sum_le_sum fun w _ => (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq
          (Finset.sum_congr rfl fun k _ => by
            rw [abs_mul, abs_of_nonneg (nonneg_of_mem_doublyStochastic hQ)]))
    _ = ∑ k, |Y k| := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ => by
          rw [← Finset.sum_mul, sum_row_of_mem_doublyStochastic hQ, one_mul]

theorem distortion (P : Params n a) (hQ : Q ∈ doublyStochastic ℝ (ZMod n)) (i j u v : ZMod n) :
    2 * |(truncDist n a i j : ℝ) - truncDist n a u v|
      ≤ localCost n a Q i u + localCost n a Q j v + 4 := by
  set SA : ℝ := ∑ k, |(aadj n a i k : ℝ) - aadj n a j k| with hSA
  set SB : ℝ := ∑ w, |(badj n a u w : ℝ) - badj n a v w| with hSB
  have hA : |SA - 2 * truncDist n a i j| ≤ 2 := by
    have h := abs_rowAadj_sub P i j
    rw [hSA]; exact_mod_cast h
  have hB : |SB - 2 * truncDist n a u v| ≤ 2 := by
    have h := abs_rowBadj_sub P u v
    rw [hSB]; exact_mod_cast h
  have h1 : SA ≤ localCost n a Q i u + localCost n a Q j v + SB := by
    have hpt : ∀ k, |(aadj n a i k : ℝ) - aadj n a j k|
        ≤ |(aadj n a i k : ℝ) - ∑ w, Q k w * badj n a u w|
          + |∑ w, Q k w * ((badj n a u w : ℝ) - badj n a v w)|
          + |(aadj n a j k : ℝ) - ∑ w, Q k w * badj n a v w| := by
      intro k
      have e : ∑ w, Q k w * ((badj n a u w : ℝ) - badj n a v w)
          = ∑ w, Q k w * (badj n a u w : ℝ) - ∑ w, Q k w * badj n a v w := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun w _ => by ring
      rw [e]
      have := abs_sub_le ((aadj n a i k : ℝ)) (∑ w, Q k w * (badj n a u w : ℝ))
        (∑ w, Q k w * (badj n a v w : ℝ))
      have := abs_sub_le ((aadj n a i k : ℝ)) (∑ w, Q k w * (badj n a v w : ℝ)) (aadj n a j k)
      rw [abs_sub_comm (∑ w, Q k w * (badj n a v w : ℝ))] at this
      linarith
    have s1 : ∑ k, |(aadj n a i k : ℝ) - ∑ w, Q k w * badj n a u w| ≤ localCost n a Q i u :=
      Finset.sum_le_sum fun k _ => row_avg_abs hQ k _ _
    have s2 : ∑ k, |∑ w, Q k w * ((badj n a u w : ℝ) - badj n a v w)| ≤ SB :=
      row_contract hQ _
    have s3 : ∑ k, |(aadj n a j k : ℝ) - ∑ w, Q k w * badj n a v w| ≤ localCost n a Q j v :=
      Finset.sum_le_sum fun k _ => row_avg_abs hQ k _ _
    have := Finset.sum_le_sum fun k (_ : k ∈ (Finset.univ : Finset (ZMod n))) => hpt k
    simp only [Finset.sum_add_distrib] at this
    rw [hSA]
    linarith
  have h2 : SB ≤ localCost n a Q i u + localCost n a Q j v + SA := by
    have hpt : ∀ w, |(badj n a u w : ℝ) - badj n a v w|
        ≤ |(badj n a u w : ℝ) - ∑ k, Q k w * aadj n a i k|
          + |∑ k, Q k w * ((aadj n a i k : ℝ) - aadj n a j k)|
          + |(badj n a v w : ℝ) - ∑ k, Q k w * aadj n a j k| := by
      intro w
      have e : ∑ k, Q k w * ((aadj n a i k : ℝ) - aadj n a j k)
          = ∑ k, Q k w * (aadj n a i k : ℝ) - ∑ k, Q k w * aadj n a j k := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun k _ => by ring
      rw [e]
      have := abs_sub_le ((badj n a u w : ℝ)) (∑ k, Q k w * (aadj n a i k : ℝ))
        (∑ k, Q k w * (aadj n a j k : ℝ))
      have := abs_sub_le ((badj n a u w : ℝ)) (∑ k, Q k w * (aadj n a j k : ℝ)) (badj n a v w)
      rw [abs_sub_comm (∑ k, Q k w * (aadj n a j k : ℝ))] at this
      linarith
    have hloc : ∀ x y : ZMod n, ∑ w, |(badj n a y w : ℝ) - ∑ k, Q k w * aadj n a x k|
        ≤ localCost n a Q x y := by
      intro x y
      calc ∑ w, |(badj n a y w : ℝ) - ∑ k, Q k w * aadj n a x k|
          ≤ ∑ w, ∑ k, Q k w * |(badj n a y w : ℝ) - aadj n a x k| :=
            Finset.sum_le_sum fun w _ => col_avg_abs hQ w _ _
        _ = localCost n a Q x y := by
            unfold localCost
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun w _ => by
              rw [abs_sub_comm]
    have s1 := hloc i u
    have s2 : ∑ w, |∑ k, Q k w * ((aadj n a i k : ℝ) - aadj n a j k)| ≤ SA := col_contract hQ _
    have s3 := hloc j v
    have := Finset.sum_le_sum fun w (_ : w ∈ (Finset.univ : Finset (ZMod n))) => hpt w
    simp only [Finset.sum_add_distrib] at this
    rw [hSB]
    linarith
  rw [abs_le] at hA hB
  rcases abs_cases ((truncDist n a i j : ℝ) - truncDist n a u v) with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] <;>
    linarith [hA.1, hA.2, hB.1, hB.2]

def LowLocalCost (n a : ℕ) [NeZero n] (Q : Matrix (ZMod n) (ZMod n) ℝ) (x : ZMod n) : Prop :=
  ∃ u, localCost n a Q x u ≤ 64

noncomputable def yOf (n a : ℕ) [NeZero n] (Q : Matrix (ZMod n) (ZMod n) ℝ) (x : ZMod n) :
    ZMod n :=
  if h : ∃ u, localCost n a Q x u ≤ 64 then Classical.choose h else x

theorem yOf_spec {x : ZMod n} (h : LowLocalCost n a Q x) :
    localCost n a Q x (yOf n a Q x) ≤ 64 := by
  unfold yOf
  split_ifs with h'
  · exact Classical.choose_spec h'
  · exact absurd h h'

theorem exists_lowLocalCost (P : Params n a) (hQ : Q ∈ doublyStochastic ℝ (ZMod n))
    (hD : cost n a Q < 2 * n) (s : ZMod n) :
    ∃ k : ℕ, k < n / 32 + 1 ∧ LowLocalCost n a Q (s + k) := by
  by_contra hcon
  push Not at hcon
  have hn4 := P.four_le
  have hrow : ∀ k, k < n / 32 + 1 → (64 : ℝ) ≤ ∑ u, Q (s + k) u * localCost n a Q (s + k) u := by
    intro k hk
    have hng := hcon k hk
    unfold LowLocalCost at hng
    push Not at hng
    calc (64 : ℝ) = ∑ u, Q (s + k) u * 64 := by
          rw [← Finset.sum_mul, sum_row_of_mem_doublyStochastic hQ, one_mul]
      _ ≤ ∑ u, Q (s + k) u * localCost n a Q (s + k) u :=
          Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (hng u).le
            (nonneg_of_mem_doublyStochastic hQ)
  have hinj : Set.InjOn (fun k : ℕ => s + (k : ZMod n)) (range (n / 32 + 1) : Set ℕ) := by
    intro k hk k' hk' h
    simp only [Finset.coe_range, Set.mem_Iio] at hk hk'
    have h' : ((k : ZMod n)).val = ((k' : ZMod n)).val := by
      simp only [add_right_inj] at h; rw [h]
    rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at h'
  have hsum : ∑ k ∈ range (n / 32 + 1), ∑ u, Q (s + k) u * localCost n a Q (s + k) u
      ≤ cost n a Q := by
    rw [cost_eq_sum_localCost]
    calc ∑ k ∈ range (n / 32 + 1), ∑ u, Q (s + k) u * localCost n a Q (s + k) u
        = ∑ x ∈ (range (n / 32 + 1)).image (fun k : ℕ => s + (k : ZMod n)),
            ∑ u, Q x u * localCost n a Q x u :=
          (Finset.sum_image (f := fun x => ∑ u, Q x u * localCost n a Q x u) hinj).symm
      _ ≤ ∑ x, ∑ u, Q x u * localCost n a Q x u :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun x _ _ =>
            Finset.sum_nonneg fun u _ =>
              mul_nonneg (nonneg_of_mem_doublyStochastic hQ) (localCost_nonneg hQ x u)
  have hlow : ∑ k ∈ range (n / 32 + 1), (64 : ℝ)
      ≤ ∑ k ∈ range (n / 32 + 1), ∑ u, Q (s + k) u * localCost n a Q (s + k) u :=
    Finset.sum_le_sum fun k hk => hrow k (Finset.mem_range.1 hk)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hlow
  have h64 : (2 : ℝ) * n < ((n / 32 + 1 : ℕ) : ℝ) * 64 := by
    have : 2 * n < (n / 32 + 1) * 64 := by omega
    exact_mod_cast this
  linarith

theorem distortion_of_lowLocalCost (P : Params n a) (hQ : Q ∈ doublyStochastic ℝ (ZMod n))
    (x x' : ZMod n) (hx : LowLocalCost n a Q x) (hx' : LowLocalCost n a Q x') :
    |truncDist n a x x' - truncDist n a (yOf n a Q x) (yOf n a Q x')| ≤ 66 := by
  have h := distortion P hQ x x' (yOf n a Q x) (yOf n a Q x')
  have h1 := yOf_spec hx
  have h2 := yOf_spec hx'
  have h3 : ((|truncDist n a x x' - truncDist n a (yOf n a Q x) (yOf n a Q x')| : ℤ) : ℝ) ≤ 66 := by
    push_cast; linarith
  exact_mod_cast h3

theorem reidx_mem (hQ : Q ∈ doublyStochastic ℝ (ZMod n)) {δ : ZMod n} (hδ : 2 * δ = 0) (r : Bool) :
    reidx n a Q δ r ∈ doublyStochastic ℝ (ZMod n) := by
  rw [mem_doublyStochastic_iff_sum]
  refine ⟨fun i w => nonneg_of_mem_doublyStochastic hQ, fun i => ?_, fun w => ?_⟩
  · show ∑ w, Q i (autB n a δ r w) = 1
    rw [Fintype.sum_equiv (autBPerm n a δ hδ r) (fun w => Q i (autB n a δ r w)) (fun u => Q i u)
      (fun w => rfl)]
    exact sum_row_of_mem_doublyStochastic hQ i
  · exact sum_col_of_mem_doublyStochastic hQ _

omit [NeZero n] in
theorem isBInt_reidx {b : ℕ} (hI : IsBInt n b Q) (δ : ZMod n) (r : Bool) :
    IsBInt n b (reidx n a Q δ r) := fun i _ => hI i _

theorem cost_reidx (P : Params n a) {δ : ZMod n} (hδ : 2 * δ = 0) (r : Bool) :
    cost n a (reidx n a Q δ r) = cost n a Q := by
  unfold cost reidx
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_equiv (autBPerm n a δ hδ r)
    (fun w => ∑ w', Q i (autB n a δ r w) * Q j (autB n a δ r w')
      * |(aadj n a i j : ℝ) - badj n a w w'|)
    (fun u => ∑ w', Q i u * Q j (autB n a δ r w')
      * |(aadj n a i j : ℝ) - badj n a (autB n a δ r u) w'|)
    (fun w => by
      show _ = ∑ w', Q i (autB n a δ r w) * Q j (autB n a δ r w')
        * |(aadj n a i j : ℝ) - badj n a (autB n a δ r (autB n a δ r w)) w'|
      rw [autB_autB hδ r w])]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Fintype.sum_equiv (autBPerm n a δ hδ r)
    (fun w' => Q i u * Q j (autB n a δ r w') * |(aadj n a i j : ℝ) - badj n a (autB n a δ r u) w'|)
    (fun v => Q i u * Q j v * |(aadj n a i j : ℝ) - badj n a u v|)
    (fun w' => by
      show _ = Q i u * Q j (autB n a δ r w')
        * |(aadj n a i j : ℝ) - badj n a u (autB n a δ r w')|
      rw [← badj_autB P hδ r (autB n a δ r u) w', autB_autB hδ r u])]

theorem localCost_reidx (P : Params n a) {δ : ZMod n} (hδ : 2 * δ = 0) (r : Bool) (i w : ZMod n) :
    localCost n a (reidx n a Q δ r) i w = localCost n a Q i (autB n a δ r w) := by
  unfold localCost reidx
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_equiv (autBPerm n a δ hδ r)
    (fun w' => Q j (autB n a δ r w') * |(aadj n a i j : ℝ) - badj n a w w'|)
    (fun v => Q j v * |(aadj n a i j : ℝ) - badj n a (autB n a δ r w) v|)
    (fun w' => by
      show _ = Q j (autB n a δ r w') * |(aadj n a i j : ℝ)
        - badj n a (autB n a δ r w) (autB n a δ r w')|
      rw [badj_autB P hδ r])]

theorem sum4_row_free (hQ : Q ∈ doublyStochastic ℝ (ZMod n))
    (X : ZMod n → ZMod n → ZMod n → ℝ) :
    ∑ i, ∑ j, ∑ u, ∑ v, Q i u * Q j v * X i u v = ∑ i, ∑ u, Q i u * ∑ v, X i u v := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sum3_comm, sum3_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  have : ∑ j, Q i u * Q j v * X i u v = Q i u * X i u v * ∑ j, Q j v := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
  rw [this, sum_col_of_mem_doublyStochastic hQ, mul_one]

theorem sum4_col_free (hQ : Q ∈ doublyStochastic ℝ (ZMod n))
    (Y : ZMod n → ZMod n → ZMod n → ℝ) :
    ∑ i, ∑ j, ∑ u, ∑ v, Q i u * Q j v * Y i j v = ∑ j, ∑ v, Q j v * ∑ i, Y i j v := by
  have h1 : ∀ i j, ∑ u, ∑ v, Q i u * Q j v * Y i j v = ∑ v, Q j v * Y i j v := by
    intro i j
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    have : ∑ u, Q i u * Q j v * Y i j v = Q j v * Y i j v * ∑ u, Q i u := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun u _ => by ring
    rw [this, sum_row_of_mem_doublyStochastic hQ, mul_one]
  simp only [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.mul_sum]

theorem costBar_le_cost (P : Params n a) (hQ : Q ∈ doublyStochastic ℝ (ZMod n)) :
    costBar n a Q ≤ cost n a Q + 2 * n := by
  have hpt : ∀ i j u v : ZMod n, |(abar n a i j : ℝ) - bbar n a u v|
      ≤ |(aadj n a i j : ℝ) - badj n a u v| + (if i = j then 1 else 0)
        + (if u = v then 1 else 0) := by
    intro i j u v
    have hA : |(abar n a i j : ℝ) - aadj n a i j| ≤ if i = j then 1 else 0 := by
      unfold aadj
      split_ifs with h
      · have := abs_fV_le_one P (i + j + 1)
        simp only [Int.cast_zero, sub_zero]
        exact_mod_cast this
      · simp
    have hB : |(bbar n a u v : ℝ) - badj n a u v| ≤ if u = v then 1 else 0 := by
      unfold badj
      split_ifs with h
      · have := abs_fV_le_one P (u + v)
        simp only [Int.cast_zero, sub_zero]
        exact_mod_cast this
      · simp
    have h1 := abs_sub_le ((abar n a i j : ℝ)) (aadj n a i j) (bbar n a u v)
    have h2 := abs_sub_le ((aadj n a i j : ℝ)) (badj n a u v) (bbar n a u v)
    rw [abs_sub_comm ((badj n a u v : ℝ))] at h2
    linarith
  have hsum : costBar n a Q ≤ cost n a Q
      + ∑ i, ∑ j, ∑ u, ∑ v, Q i u * Q j v * (if i = j then (1 : ℝ) else 0)
      + ∑ i, ∑ j, ∑ u, ∑ v, Q i u * Q j v * (if u = v then (1 : ℝ) else 0) := by
    unfold costBar cost
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
    have hq := mul_nonneg (nonneg_of_mem_doublyStochastic hQ (i := i) (j := u))
      (nonneg_of_mem_doublyStochastic hQ (i := j) (j := v))
    nlinarith [mul_le_mul_of_nonneg_left (hpt i j u v) hq]
  have hS1 : ∑ i, ∑ j, ∑ u, ∑ v, Q i u * Q j v * (if i = j then (1 : ℝ) else 0) = n := by
    simp only [sum_sum_row hQ]
    simp
  have hS2 : ∑ i, ∑ j, ∑ u, ∑ v, Q i u * Q j v * (if u = v then (1 : ℝ) else 0) = n := by
    rw [sum4_swap (fun i j u v => Q i u * Q j v * (if u = v then (1 : ℝ) else 0))]
    simp only [sum_sum_col hQ]
    simp
  linarith

theorem costBarIso_le (P : Params n a) (hQ : Q ∈ doublyStochastic ℝ (ZMod n)) (c0 : ZMod n)
    {ε : ℤ} (hε : ε = 1 ∨ ε = -1) :
    ((∑ i, ∑ j, |abar n a i j - bbar n a (isoF n c0 ε i) (isoF n c0 ε j)| : ℤ) : ℝ)
      ≤ costBar n a Q + 4 * ∑ i, ∑ u, Q i u * (truncDist n a u (isoF n c0 ε i) : ℝ) := by
  have e0 : ((∑ i, ∑ j, |abar n a i j - bbar n a (isoF n c0 ε i) (isoF n c0 ε j)| : ℤ) : ℝ)
      = ∑ i, ∑ j, ∑ u, ∑ v, Q i u * Q j v
          * |(abar n a i j : ℝ) - bbar n a (isoF n c0 ε i) (isoF n c0 ε j)| := by
    push_cast
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      (sum_sum_row hQ i j _).symm
  have hpt : ∀ i j u v, |(abar n a i j : ℝ) - bbar n a (isoF n c0 ε i) (isoF n c0 ε j)|
      ≤ |(abar n a i j : ℝ) - bbar n a u v| + |(bbar n a u v : ℝ) - bbar n a (isoF n c0 ε i) v|
        + |(bbar n a v (isoF n c0 ε i) : ℝ) - bbar n a (isoF n c0 ε j) (isoF n c0 ε i)| := by
    intro i j u v
    rw [bbar_symm v (isoF n c0 ε i), bbar_symm (isoF n c0 ε j) (isoF n c0 ε i)]
    have h1 := abs_sub_le ((abar n a i j : ℝ)) (bbar n a u v)
      (bbar n a (isoF n c0 ε i) (isoF n c0 ε j))
    have h2 := abs_sub_le ((bbar n a u v : ℝ)) (bbar n a (isoF n c0 ε i) v)
      (bbar n a (isoF n c0 ε i) (isoF n c0 ε j))
    linarith
  have s2 : ∑ i, ∑ j, ∑ u, ∑ v, Q i u * Q j v
        * |(bbar n a u v : ℝ) - bbar n a (isoF n c0 ε i) v|
      = ∑ i, ∑ u, Q i u * (2 * (truncDist n a u (isoF n c0 ε i) : ℝ)) := by
    rw [sum4_row_free hQ (fun i u v => |(bbar n a u v : ℝ) - bbar n a (isoF n c0 ε i) v|)]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun u _ => ?_
    have h := rowB_eq P u (isoF n c0 ε i)
    have h' : ∑ k, |(bbar n a u k : ℝ) - bbar n a (isoF n c0 ε i) k|
        = 2 * (truncDist n a u (isoF n c0 ε i) : ℝ) := by exact_mod_cast h
    rw [h']
  have s3 : ∑ i, ∑ j, ∑ u, ∑ v, Q i u * Q j v
        * |(bbar n a v (isoF n c0 ε i) : ℝ) - bbar n a (isoF n c0 ε j) (isoF n c0 ε i)|
      = ∑ j, ∑ v, Q j v * (2 * (truncDist n a v (isoF n c0 ε j) : ℝ)) := by
    rw [sum4_col_free hQ (fun i j v =>
      |(bbar n a v (isoF n c0 ε i) : ℝ) - bbar n a (isoF n c0 ε j) (isoF n c0 ε i)|)]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun v _ => ?_
    have h := rowB_eq P v (isoF n c0 ε j)
    have h' : ∑ k, |(bbar n a v k : ℝ) - bbar n a (isoF n c0 ε j) k|
        = 2 * (truncDist n a v (isoF n c0 ε j) : ℝ) := by exact_mod_cast h
    rw [← h']
    congr 1
    exact Fintype.sum_equiv (isoEquiv c0 hε) _ _ fun i => rfl
  rw [e0]
  calc ∑ i, ∑ j, ∑ u, ∑ v, Q i u * Q j v
        * |(abar n a i j : ℝ) - bbar n a (isoF n c0 ε i) (isoF n c0 ε j)|
      ≤ ∑ i, ∑ j, ∑ u, ∑ v, (Q i u * Q j v * |(abar n a i j : ℝ) - bbar n a u v|
        + Q i u * Q j v * |(bbar n a u v : ℝ) - bbar n a (isoF n c0 ε i) v|
        + Q i u * Q j v
          * |(bbar n a v (isoF n c0 ε i) : ℝ) - bbar n a (isoF n c0 ε j) (isoF n c0 ε i)|) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
          Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => by
            have hq := mul_nonneg (nonneg_of_mem_doublyStochastic hQ (i := i) (j := u))
              (nonneg_of_mem_doublyStochastic hQ (i := j) (j := v))
            nlinarith [mul_le_mul_of_nonneg_left (hpt i j u v) hq]
    _ = costBar n a Q + ∑ i, ∑ u, Q i u * (2 * (truncDist n a u (isoF n c0 ε i) : ℝ))
        + ∑ j, ∑ v, Q j v * (2 * (truncDist n a v (isoF n c0 ε j) : ℝ)) := by
        simp only [Finset.sum_add_distrib]
        rw [s2, s3]
        rfl
    _ = costBar n a Q + 4 * ∑ i, ∑ u, Q i u * (truncDist n a u (isoF n c0 ε i) : ℝ) := by
        have hS : ∑ i, ∑ u, Q i u * (2 * (truncDist n a u (isoF n c0 ε i) : ℝ))
            = 2 * ∑ i, ∑ u, Q i u * (truncDist n a u (isoF n c0 ε i) : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun u _ => by ring
        rw [hS]
        ring

theorem exists_aut_near_isometry (P : Params n a) (hn : 2 ^ 16 ≤ n)
    (hQ : Q ∈ doublyStochastic ℝ (ZMod n)) (hD : cost n a Q < 2 * n) (c0 : ZMod n) {ε : ℤ}
    (hε : ε = 1 ∨ ε = -1)
    (hpin : ∀ i u, 2 * ((min (circDist n u (isoF n c0 ε i)) ((a : ℤ) - 2 * (n / 12 : ℕ)) : ℤ) : ℝ)
      ≤ localCost n a Q i u + 596) :
    ∃ δ : ZMod n, 2 * δ = 0 ∧ ∃ r : Bool,
      ∀ x, circDist n (isoF n c0 ε x) (autB n a δ r x) ≤ 898 := by
  have h3a := P.three_a
  have hnR : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hmm : ∀ i u, 2 * (truncDist n a u (isoF n c0 ε i) : ℝ)
      ≤ 3 * (localCost n a Q i u + 596) := by
    intro i u
    have h := hpin i u
    have h1 : truncDist n a u (isoF n c0 ε i)
        ≤ 3 * min (circDist n u (isoF n c0 ε i)) ((a : ℤ) - 2 * (n / 12 : ℕ)) := by
      unfold truncDist
      have := circDist_nonneg (n := n) u (isoF n c0 ε i)
      omega
    have h1' : (truncDist n a u (isoF n c0 ε i) : ℝ)
        ≤ 3 * ((min (circDist n u (isoF n c0 ε i)) ((a : ℤ) - 2 * (n / 12 : ℕ)) : ℤ) : ℝ) := by
      exact_mod_cast h1
    linarith
  have hS : 2 * ∑ i, ∑ u, Q i u * (truncDist n a u (isoF n c0 ε i) : ℝ)
      ≤ 3 * cost n a Q + 1788 * n := by
    rw [cost_eq_sum_localCost, Finset.mul_sum]
    have hmass : ∑ i : ZMod n, ∑ u : ZMod n, Q i u = n := by
      simp only [sum_row_of_mem_doublyStochastic hQ, Finset.sum_const, Finset.card_univ,
        ZMod.card, nsmul_eq_mul, mul_one]
    calc ∑ i, 2 * ∑ u, Q i u * (truncDist n a u (isoF n c0 ε i) : ℝ)
        ≤ ∑ i, ∑ u, Q i u * (3 * (localCost n a Q i u + 596)) :=
          Finset.sum_le_sum fun i _ => by
            rw [Finset.mul_sum]
            exact Finset.sum_le_sum fun u _ => by
              have hq := nonneg_of_mem_doublyStochastic hQ (i := i) (j := u)
              nlinarith [mul_le_mul_of_nonneg_left (hmm i u) hq]
      _ = 3 * ∑ i, ∑ u, Q i u * localCost n a Q i u + 1788 * ∑ i, ∑ u, Q i u := by
          simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun u _ => by ring
      _ = 3 * ∑ i, ∑ u, Q i u * localCost n a Q i u + 1788 * n := by rw [hmass]
  have ha := costBar_le_cost P hQ
  have hb := costBarIso_le P hQ c0 hε
  have hc := costBarIso_eq P c0 hε
  have hc' : ((∑ i, ∑ j, |abar n a i j - bbar n a (isoF n c0 ε i) (isoF n c0 ε j)| : ℤ) : ℝ)
      = n * (2 * (truncDist n a (cpr n a c0 ε) 1 : ℝ)) := by rw [hc]; push_cast; ring
  rw [hc'] at hb
  have hM : truncDist n a (cpr n a c0 ε) 1 ≤ 1795 := by
    by_contra h
    push Not at h
    have h' : (1796 : ℝ) ≤ truncDist n a (cpr n a c0 ε) 1 := by exact_mod_cast h
    have : (n : ℝ) * (2 * 1796) ≤ n * (2 * (truncDist n a (cpr n a c0 ε) 1 : ℝ)) :=
      mul_le_mul_of_nonneg_left (by linarith) hnR.le
    linarith
  exact exists_aut_of_truncDist_le P hn c0 hε hM

theorem rigidity (P : Params n a) (hn : 2 ^ 16 ≤ n) (hQ : Q ∈ doublyStochastic ℝ (ZMod n))
    (hD : cost n a Q < 2 * n) :
    ∃ δ : ZMod n, 2 * δ = 0 ∧ ∃ r : Bool, ∀ i w,
      2 * ((min (circDist n w i) ((a : ℤ) - 2 * (n / 12 : ℕ)) : ℤ) : ℝ)
        ≤ localCost n a (reidx n a Q δ r) i w + 2392 := by
  have hdens := exists_lowLocalCost P hQ hD
  obtain ⟨c0, ε, hε, hτ⟩ := exists_near_isometry (good := LowLocalCost n a Q) (y := yOf n a Q) P hn
    hdens (distortion_of_lowLocalCost P hQ)
  have hpin : ∀ i u, 2 * ((min (circDist n u (isoF n c0 ε i)) ((a : ℤ) - 2 * (n / 12 : ℕ)) : ℤ) : ℝ)
      ≤ localCost n a Q i u + 596 := by
    intro i u
    have h := min_dist_le_of_near_isometry (good := LowLocalCost n a Q) (y := yOf n a Q) P hn
      hdens c0 hε hτ i u (⌊localCost n a Q i u⌋ + 68) (fun z hz => by
        have hd := distortion P hQ i z u (yOf n a Q z)
        have hz64 := yOf_spec hz
        have h2 : (2 * (truncDist n a u (yOf n a Q z) - truncDist n a i z) - 68 : ℤ)
            ≤ ⌊localCost n a Q i u⌋ := by
          rw [Int.le_floor]
          push_cast
          have := le_abs_self ((truncDist n a i z : ℝ) - truncDist n a u (yOf n a Q z))
          have := neg_abs_le ((truncDist n a i z : ℝ) - truncDist n a u (yOf n a Q z))
          linarith
        linarith)
    have hf := Int.floor_le (localCost n a Q i u)
    have h' : ((2 * min (circDist n u (isoF n c0 ε i)) ((a : ℤ) - 2 * (n / 12 : ℕ)) : ℤ) : ℝ)
        ≤ ((⌊localCost n a Q i u⌋ + 68 + 528 : ℤ) : ℝ) := by exact_mod_cast h
    push_cast at h' ⊢
    linarith
  obtain ⟨δ, hδ, r, hclose⟩ := exists_aut_near_isometry P hn hQ hD c0 hε hpin
  refine ⟨δ, hδ, r, fun i w => ?_⟩
  rw [localCost_reidx P hδ r]
  have e1 : circDist n w i = circDist n (autB n a δ r w) (autB n a δ r i) :=
    (circDist_autB δ r w i).symm
  have e2 : circDist n (autB n a δ r w) (autB n a δ r i)
      ≤ circDist n (autB n a δ r w) (isoF n c0 ε i) + 898 := by
    have h := circDist_triangle (n := n) (autB n a δ r w) (isoF n c0 ε i) (autB n a δ r i)
    have h' := hclose i
    linarith
  have hw := hpin i (autB n a δ r w)
  have hm : min (circDist n w i) ((a : ℤ) - 2 * (n / 12 : ℕ))
      ≤ min (circDist n (autB n a δ r w) (isoF n c0 ε i)) ((a : ℤ) - 2 * (n / 12 : ℕ)) + 898 := by
    rw [e1]
    have := circDist_nonneg (n := n) (autB n a δ r w) (isoF n c0 ε i)
    omega
  have hm' : ((min (circDist n w i) ((a : ℤ) - 2 * (n / 12 : ℕ)) : ℤ) : ℝ)
      ≤ ((min (circDist n (autB n a δ r w) (isoF n c0 ε i)) ((a : ℤ) - 2 * (n / 12 : ℕ)) : ℤ) : ℝ)
        + 898 := by exact_mod_cast hm
  linarith

end B0035
