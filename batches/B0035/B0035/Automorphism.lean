module

public import B0035.Rigid
import Mathlib.Algebra.Order.Star.Int

@[expose] public section

open Finset

namespace B0035
open Statements

def autB (n a : ℕ) (δ : ZMod n) : Bool → ZMod n → ZMod n
  | true, u => (((a - 1) / 2 : ℕ) : ZMod n) + δ - u
  | false, u => δ + u

def cpr (n a : ℕ) (c0 : ZMod n) (ε : ℤ) : ZMod n :=
  if ε = 1 then 2 * c0 else (a : ZMod n) - 1 - 2 * c0

variable {n a : ℕ} [NeZero n]

omit [NeZero n] in
theorem two_mul_half (P : Params n a) :
    (2 : ZMod n) * (((a - 1) / 2 : ℕ) : ZMod n) = (a : ZMod n) - 1 := by
  obtain ⟨k, hk⟩ := P.odd
  have h : 2 * ((a - 1) / 2) = a - 1 := by omega
  have h1 : 1 ≤ a := by omega
  have e : ((2 * ((a - 1) / 2) : ℕ) : ZMod n) = ((a - 1 : ℕ) : ZMod n) := by rw [h]
  rw [Nat.cast_sub h1, Nat.cast_mul, Nat.cast_one] at e
  exact_mod_cast e

theorem fV_refl (P : Params n a) (x : ZMod n) : fV n a ((a : ZMod n) - 1 - x) = fV n a x := by
  have hn := npos (n := n)
  have hx := ZMod.val_lt x
  have ha := P.a_le
  have ha0 := P.a_pos
  have e : ((a : ZMod n) - 1 - x) = (((a : ℤ) - 1 - x.val : ℤ) : ZMod n) := by
    rw [Int.cast_sub, Int.cast_sub, cast_val, Int.cast_one, Int.cast_natCast]
  rw [e, fZ_cast]
  unfold fV
  rw [fZ_eq ha, fZ_eq ha, Int.emod_eq_of_lt (show (0 : ℤ) ≤ x.val by positivity)
    (show (x.val : ℤ) < n by exact_mod_cast hx)]
  by_cases h : (x.val : ℤ) < a
  · rw [Int.emod_eq_of_lt (by omega) (by omega), ite_eq_left (by omega), ite_eq_left h]
  · rw [(ediv_emod_of hn (z := (a : ℤ) - 1 - x.val) (q := -1) (r := (a : ℤ) - 1 - x.val + n)
      (by ring) (by omega) (by omega)).2, ite_eq_right (by omega), ite_eq_right h]

theorem bbar_autB (P : Params n a) {δ : ZMod n} (hδ : 2 * δ = 0) (r : Bool) (u v : ZMod n) :
    bbar n a (autB n a δ r u) (autB n a δ r v) = bbar n a u v := by
  unfold bbar
  cases r
  · simp only [autB]
    congr 1
    linear_combination hδ
  · simp only [autB]
    rw [← fV_refl P (u + v)]
    congr 1
    linear_combination hδ + two_mul_half P

omit [NeZero n] in
theorem autB_autB {δ : ZMod n} (hδ : 2 * δ = 0) (r : Bool) (u : ZMod n) :
    autB n a δ r (autB n a δ r u) = u := by
  cases r <;> simp only [autB]
  · linear_combination hδ
  · ring

theorem circDist_autB (δ : ZMod n) (r : Bool) (x y : ZMod n) :
    circDist n (autB n a δ r x) (autB n a δ r y) = circDist n x y := by
  cases r <;> simp only [autB]
  · exact circDist_add_left _ _ _
  · exact circDist_sub_left _ _ _

def autBPerm (n a : ℕ) (δ : ZMod n) (hδ : 2 * δ = 0) (r : Bool) : Equiv.Perm (ZMod n) :=
  Function.Involutive.toPerm (autB n a δ r) (autB_autB hδ r)

theorem badj_autB (P : Params n a) {δ : ZMod n} (hδ : 2 * δ = 0) (r : Bool) (u v : ZMod n) :
    badj n a (autB n a δ r u) (autB n a δ r v) = badj n a u v := by
  unfold badj
  have hinj : autB n a δ r u = autB n a δ r v ↔ u = v :=
    ⟨fun h => by rw [← autB_autB hδ r u, h, autB_autB hδ r v], fun h => by rw [h]⟩
  by_cases h : u = v
  · rw [ite_eq_left h, ite_eq_left (hinj.2 h)]
  · rw [ite_eq_right h, ite_eq_right (fun h' => h (hinj.1 h')), bbar_autB P hδ]

def isoEquiv (c0 : ZMod n) {ε : ℤ} (hε : ε = 1 ∨ ε = -1) : ZMod n ≃ ZMod n where
  toFun := isoF n c0 ε
  invFun w := (ε : ZMod n) * (w - c0)
  left_inv x := by
    show (ε : ZMod n) * (isoF n c0 ε x - c0) = x
    unfold isoF
    rw [add_sub_cancel_left, ← mul_assoc, cast_eps_sq hε, one_mul]
  right_inv w := isoF_inv c0 hε w

theorem bbar_iso_eq (P : Params n a) (c0 : ZMod n) {ε : ℤ} (hε : ε = 1 ∨ ε = -1) (i j : ZMod n) :
    bbar n a (isoF n c0 ε i) (isoF n c0 ε j) = fV n a ((i + j + 1) + (cpr n a c0 ε - 1)) := by
  unfold bbar isoF cpr
  rcases hε with rfl | rfl
  · rw [ite_eq_left rfl]
    congr 1
    push_cast
    ring
  · rw [ite_eq_right (by norm_num), ← fV_refl P]
    congr 1
    push_cast
    ring

theorem costBarIso_eq (P : Params n a) (c0 : ZMod n) {ε : ℤ} (hε : ε = 1 ∨ ε = -1) :
    ∑ i, ∑ j, |abar n a i j - bbar n a (isoF n c0 ε i) (isoF n c0 ε j)|
      = n * (2 * truncDist n a (cpr n a c0 ε) 1) := by
  have hrow : ∀ i : ZMod n, ∑ j, |abar n a i j - bbar n a (isoF n c0 ε i) (isoF n c0 ε j)|
      = 2 * truncDist n a (cpr n a c0 ε) 1 := by
    intro i
    simp only [bbar_iso_eq P c0 hε]
    have e : ∑ j, |abar n a i j - fV n a ((i + j + 1) + (cpr n a c0 ε - 1))|
        = ∑ x : ZMod n, |fV n a (x + (cpr n a c0 ε - 1)) - fV n a x| :=
      Fintype.sum_equiv (Equiv.addLeft (i + 1)) _ _ fun j => by
        simp only [Equiv.coe_addLeft, abar]
        rw [abs_sub_comm (fV n a (i + j + 1))]
        congr 3 <;> ring
    rw [e, sum_abs_fV_shift P]
    rfl
  rw [Finset.sum_congr rfl fun i _ => hrow i, Finset.sum_const, Finset.card_univ, ZMod.card,
    nsmul_eq_mul]

theorem lift_two_mul_even (P : Params n a) (w : ZMod n) : ∃ C : ℤ, lift n (2 * w) = 2 * C := by
  obtain ⟨m, hm⟩ := P.even
  have h : (n : ℤ) ∣ lift n (2 * w) - 2 * w.val := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, lift_cast, Int.cast_mul,
      Int.cast_ofNat, cast_val, sub_self]
  obtain ⟨k, hk⟩ := h
  have hm' : (n : ℤ) = m + m := by exact_mod_cast hm
  rw [hm'] at hk
  exact ⟨w.val + m * k, by linear_combination hk⟩

theorem exists_aut_of_truncDist_le (P : Params n a) (hn : 2 ^ 16 ≤ n) (c0 : ZMod n) {ε : ℤ}
    (hε : ε = 1 ∨ ε = -1) (hM : truncDist n a (cpr n a c0 ε) 1 ≤ 1795) :
    ∃ δ : ZMod n, 2 * δ = 0 ∧ ∃ r : Bool,
      ∀ x, circDist n (isoF n c0 ε x) (autB n a δ r x) ≤ 898 := by
  have han := P.two_a
  have h3a := P.three_a
  have hn' : 65536 ≤ n := by simpa using hn
  have hd1 : circDist n (cpr n a c0 ε) 1 ≤ 1795 := by
    unfold truncDist at hM
    have := circDist_nonneg (n := n) (cpr n a c0 ε) 1
    omega
  have hone : circDist n (1 : ZMod n) 0 = 1 := by
    have := circDist_eq_of_cast (n := n) 1 0 1 (by simp) (by norm_num; omega)
    simpa using this
  have hd0 : circDist n (cpr n a c0 ε) 0 ≤ 1796 := by
    have := circDist_triangle (n := n) (cpr n a c0 ε) 1 0
    linarith
  have hdC : ∀ w : ZMod n, cpr n a c0 ε = 2 * w →
      ∃ C : ℤ, 2 * |C| ≤ 1796 ∧ (2 : ZMod n) * (C : ZMod n) = cpr n a c0 ε := by
    intro w hw
    obtain ⟨C, hC⟩ := lift_two_mul_even P w
    refine ⟨C, ?_, ?_⟩
    · have e : circDist n (cpr n a c0 ε) 0 = |lift n (2 * w)| := by
        rw [hw]; unfold circDist; rw [sub_zero]
      rw [e, hC, abs_mul, abs_two] at hd0
      exact hd0
    · have e := lift_cast (n := n) (2 * w)
      rw [hC, Int.cast_mul, Int.cast_ofNat] at e
      rw [e, hw]
  rcases hε with rfl | rfl
  · obtain ⟨C, hC1, hC2⟩ := hdC c0 (by rw [cpr, ite_eq_left rfl])
    refine ⟨c0 - C, ?_, false, fun x => ?_⟩
    · rw [mul_sub, hC2, cpr, ite_eq_left rfl, sub_self]
    · have e : isoF n c0 1 x = autB n a (c0 - C) false x + (C : ZMod n) := by
        simp only [isoF, autB, Int.cast_one, one_mul]; ring
      rw [e, circDist_off_zero _ C (by omega)]
      omega
  · obtain ⟨C, hC1, hC2⟩ := hdC ((((a - 1) / 2 : ℕ) : ZMod n) - c0)
      (by rw [cpr, ite_eq_right (by norm_num), mul_sub, two_mul_half P])
    refine ⟨c0 - (((a - 1) / 2 : ℕ) : ZMod n) + C, ?_, true, fun x => ?_⟩
    · rw [mul_add, mul_sub, hC2, two_mul_half P, cpr, ite_eq_right (by norm_num)]
      ring
    · have e : autB n a (c0 - (((a - 1) / 2 : ℕ) : ZMod n) + C) true x
          = isoF n c0 (-1) x + (C : ZMod n) := by
        simp only [isoF, autB, Int.cast_neg, Int.cast_one]; ring
      rw [e, circDist_comm, circDist_off_zero _ C (by omega)]
      omega

end B0035
