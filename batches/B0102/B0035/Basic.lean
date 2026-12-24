module

public import B0035.Defs
import Mathlib.Algebra.Order.Star.Int

@[expose] public section

open Finset

namespace B0035
open Statements

theorem ediv_emod_of {m : ℤ} (hm : 0 < m) {z q r : ℤ} (h : r + m * q = z) (h0 : 0 ≤ r)
    (h1 : r < m) : z / m = q ∧ z % m = r :=
  (Int.ediv_emod_unique hm).2 ⟨h, h0, h1⟩

theorem exists_ediv_emod {m : ℤ} (hm : 0 < m) (z : ℤ) :
    ∃ q r : ℤ, z = m * q + r ∧ 0 ≤ r ∧ r < m ∧ z / m = q ∧ z % m = r :=
  ⟨z / m, z % m, (Int.mul_ediv_add_emod z m).symm, Int.emod_nonneg z hm.ne',
    Int.emod_lt_of_pos z hm, rfl, rfl⟩

theorem sum_range_boole_eq {R : Type*} [AddCommMonoidWithOne R] (N : ℕ) (s : Finset ℕ)
    (p : ℕ → Prop) [DecidablePred p] (hp : ∀ k, (k < N ∧ p k) ↔ k ∈ s) :
    ∑ k ∈ range N, (if p k then (1 : R) else 0) = s.card := by
  rw [Finset.sum_boole]
  congr 2
  ext k
  simpa only [Finset.mem_filter, Finset.mem_range] using hp k

namespace Params

variable {n a : ℕ} (P : Params n a)
include P

theorem a_pos : 0 < a := P.odd.pos

theorem a_le : a ≤ n := by have := P.two_a; omega

theorem a_lt : a < n := by have := P.two_a; have := P.a_pos; omega

end Params

variable {n : ℕ} [NeZero n]

theorem npos : (0 : ℤ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)

theorem fZ_add_mul (a : ℕ) (t k : ℤ) : fZ n a (t + n * k) = fZ n a t := by
  have hn : (n : ℤ) ≠ 0 := (npos (n := n)).ne'
  unfold fZ
  rw [Int.add_mul_ediv_left _ _ hn, show t + n * k - a = t - a + n * k by ring,
    Int.add_mul_ediv_left _ _ hn]
  ring

theorem fZ_add_n (a : ℕ) (t : ℤ) : fZ n a (t + n) = fZ n a t := by
  simpa using fZ_add_mul (n := n) a t 1

theorem fZ_emod (a : ℕ) (t : ℤ) : fZ n a (t % n) = fZ n a t := by
  have h := Int.mul_ediv_add_emod t n
  calc fZ n a (t % n) = fZ n a (t % n + n * (t / n)) := (fZ_add_mul a _ _).symm
    _ = fZ n a t := by rw [add_comm, h]

theorem fZ_of_lt {a : ℕ} (ha : a ≤ n) {t : ℤ} (h0 : 0 ≤ t) (h1 : t < n) :
    fZ n a t = if t < a then 1 else 0 := by
  have hn := npos (n := n)
  have ha' : (a : ℤ) ≤ n := by exact_mod_cast ha
  unfold fZ
  rw [(ediv_emod_of hn (z := t) (q := 0) (r := t) (by ring) h0 h1).1]
  split_ifs with h
  · rw [(ediv_emod_of hn (z := t - a) (q := -1) (r := t - a + n) (by ring) (by linarith)
      (by linarith)).1]
    ring
  · rw [(ediv_emod_of hn (z := t - a) (q := 0) (r := t - a) (by ring)
      (by linarith [not_lt.mp h]) (by linarith)).1]
    ring

theorem fZ_eq {a : ℕ} (ha : a ≤ n) (t : ℤ) : fZ n a t = if t % n < a then 1 else 0 := by
  rw [← fZ_emod a t]
  exact fZ_of_lt ha (Int.emod_nonneg t npos.ne') (Int.emod_lt_of_pos t npos)

theorem fZ_nonneg {a : ℕ} (ha : a ≤ n) (t : ℤ) : 0 ≤ fZ n a t := by
  rw [fZ_eq ha]; split_ifs <;> norm_num

theorem fZ_le_one {a : ℕ} (ha : a ≤ n) (t : ℤ) : fZ n a t ≤ 1 := by
  rw [fZ_eq ha]; split_ifs <;> norm_num

theorem cast_val (x : ZMod n) : (((x.val : ℤ)) : ZMod n) = x := by
  rw [Int.cast_natCast, ZMod.natCast_zmod_val]

theorem fZ_cast (a : ℕ) (t : ℤ) : fV n a (t : ZMod n) = fZ n a t := by
  unfold fV
  rw [ZMod.val_intCast, fZ_emod]

theorem fV_add_one (a : ℕ) (x : ZMod n) : fV n a (x + 1) = fZ n a ((x.val : ℤ) + 1) := by
  rw [← fZ_cast]; congr 1
  simp only [Int.cast_add, Int.cast_one, cast_val]

theorem fV_two_mul (a : ℕ) (x : ZMod n) : fV n a (2 * x) = fZ n a (2 * (x.val : ℤ)) := by
  rw [← fZ_cast]; congr 1
  simp only [Int.cast_mul, Int.cast_ofNat, cast_val]

theorem fV_two_mul_add_one (a : ℕ) (x : ZMod n) :
    fV n a (2 * x + 1) = fZ n a (2 * (x.val : ℤ) + 1) := by
  rw [← fZ_cast]; congr 1
  simp only [Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_one, cast_val]

theorem fV_two_mul_add_two (a : ℕ) (x : ZMod n) :
    fV n a (2 * x + 2) = fZ n a (2 * (x.val : ℤ) + 2) := by
  rw [← fZ_cast]; congr 1
  simp only [Int.cast_add, Int.cast_mul, Int.cast_ofNat, cast_val]

theorem fZ_self {a : ℕ} (P : Params n a) : fZ n a n = 1 := by
  have h := fZ_add_mul (n := n) a 0 1
  rw [zero_add, mul_one] at h
  rw [h, fZ_of_lt P.a_le le_rfl npos, ite_eq_left (by exact_mod_cast P.a_pos)]

theorem fV_nonneg {a : ℕ} (P : Params n a) (x : ZMod n) : 0 ≤ fV n a x := fZ_nonneg P.a_le _

theorem fV_le_one {a : ℕ} (P : Params n a) (x : ZMod n) : fV n a x ≤ 1 := fZ_le_one P.a_le _

theorem abs_fZ_succ {a : ℕ} (P : Params n a) {t : ℤ} (h0 : 0 ≤ t) (h1 : t < n) :
    |fZ n a (t + 1) - fZ n a t| = if t + 1 = a ∨ t + 1 = n then 1 else 0 := by
  have ha := P.a_le; have ha1 := P.a_lt; have ha0 := P.a_pos
  rw [fZ_of_lt ha h0 h1]
  rcases lt_or_eq_of_le (show t + 1 ≤ n by omega) with h | h
  · rw [fZ_of_lt ha (by omega) h]
    split_ifs <;> simp <;> omega
  · rw [h, fZ_self P]
    split_ifs <;> simp <;> omega

section

variable {M : Type*} [AddCommMonoid M]

theorem sum_zmod (g : ZMod n → M) : ∑ x : ZMod n, g x = ∑ k ∈ range n, g k := by
  refine Finset.sum_nbij' (fun x => x.val) (fun k => (k : ZMod n)) ?_ ?_ ?_ ?_ ?_
  · intro x _; exact Finset.mem_range.2 (ZMod.val_lt x)
  · intro k _; exact Finset.mem_univ _
  · intro x _; exact ZMod.natCast_zmod_val x
  · intro k hk; exact ZMod.val_natCast_of_lt (Finset.mem_range.1 hk)
  · intro x _; simp only [ZMod.natCast_zmod_val]

theorem sum_zmod_val (g : ℕ → M) : ∑ x : ZMod n, g x.val = ∑ k ∈ range n, g k := by
  rw [sum_zmod]
  refine Finset.sum_congr rfl fun k hk => ?_
  show g (k : ZMod n).val = g k
  rw [ZMod.val_natCast_of_lt (Finset.mem_range.1 hk)]

theorem sum_shift (c : ZMod n) (g : ZMod n → M) : ∑ x : ZMod n, g (c + x) = ∑ x : ZMod n, g x :=
  Fintype.sum_equiv (Equiv.addLeft c) _ _ (fun x => by simp)

theorem sum_ite_eq_zero {M : Type*} [AddCommGroup M] (i : ZMod n) (F : ZMod n → M) :
    ∑ j, (if i = j then 0 else F j) = ∑ j, F j - F i := by
  have h : ∑ j, F j = ∑ j, ((if i = j then 0 else F j) + (if i = j then F j else 0)) :=
    Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
  rw [h, Finset.sum_add_distrib, Finset.sum_ite_eq]
  simp

theorem sum_two_mul {m : ℕ} (hm : n = 2 * m) (g : ℤ → ℤ) (hg : ∀ t, g (t + n) = g t) :
    ∑ x : ZMod n, g (2 * (x.val : ℤ)) = 2 * ∑ k ∈ range m, g (2 * (k : ℤ)) := by
  have key : ∀ k : ℕ, g (2 * ((m + k : ℕ) : ℤ)) = g (2 * (k : ℤ)) := by
    intro k
    rw [← hg (2 * k)]
    congr 1
    have : (n : ℤ) = 2 * m := by exact_mod_cast hm
    rw [this]; push_cast; ring
  rw [sum_zmod_val (fun k : ℕ => g (2 * (k : ℤ))), show n = m + m by omega, Finset.sum_range_add]
  simp only [key]
  ring

end

section

variable {a : ℕ}

theorem sum_fV (P : Params n a) : ∑ x : ZMod n, fV n a x = a := by
  calc ∑ x : ZMod n, fV n a x = ∑ k ∈ range n, fZ n a (k : ℤ) :=
        sum_zmod_val (fun k : ℕ => fZ n a k)
    _ = ∑ k ∈ range n, if (k : ℤ) < a then (1 : ℤ) else 0 :=
        Finset.sum_congr rfl fun k hk => fZ_of_lt P.a_le (by positivity)
          (by exact_mod_cast Finset.mem_range.1 hk)
    _ = (range a).card := sum_range_boole_eq n _ _ fun k => by
        simp only [Finset.mem_range]; have := P.a_le; omega
    _ = a := by rw [Finset.card_range]

theorem sum_fV_two_mul_add_one (P : Params n a) : ∑ i : ZMod n, fV n a (2 * i + 1) = a - 1 := by
  obtain ⟨m, hm⟩ := P.even
  obtain ⟨k, hk⟩ := P.odd
  have hn2 : n = 2 * m := by omega
  have ha := P.a_le
  calc ∑ i : ZMod n, fV n a (2 * i + 1) = ∑ i : ZMod n, fZ n a (2 * (i.val : ℤ) + 1) :=
        Finset.sum_congr rfl fun i _ => fV_two_mul_add_one a i
    _ = 2 * ∑ j ∈ range m, fZ n a (2 * (j : ℤ) + 1) :=
        sum_two_mul hn2 (fun t => fZ n a (t + 1)) fun t => by
          simp only [add_right_comm t (n : ℤ) 1, fZ_add_n]
    _ = 2 * ∑ j ∈ range m, if 2 * (j : ℤ) + 1 < a then (1 : ℤ) else 0 := by
        congr 1
        exact Finset.sum_congr rfl fun j hj => fZ_of_lt ha (by positivity)
          (by have := Finset.mem_range.1 hj; omega)
    _ = 2 * ((range k).card : ℤ) := by
        congr 1
        exact sum_range_boole_eq m _ _ fun j => by simp only [Finset.mem_range]; omega
    _ = a - 1 := by rw [Finset.card_range]; omega

theorem sum_fV_two_mul (P : Params n a) : ∑ u : ZMod n, fV n a (2 * u) = a + 1 := by
  obtain ⟨m, hm⟩ := P.even
  obtain ⟨k, hk⟩ := P.odd
  have hn2 : n = 2 * m := by omega
  have ha := P.a_le; have ha1 := P.a_lt
  calc ∑ u : ZMod n, fV n a (2 * u) = ∑ u : ZMod n, fZ n a (2 * (u.val : ℤ)) :=
        Finset.sum_congr rfl fun u _ => fV_two_mul a u
    _ = 2 * ∑ j ∈ range m, fZ n a (2 * (j : ℤ)) := sum_two_mul hn2 (fZ n a) (fZ_add_n a)
    _ = 2 * ∑ j ∈ range m, if 2 * (j : ℤ) < a then (1 : ℤ) else 0 := by
        congr 1
        exact Finset.sum_congr rfl fun j hj => fZ_of_lt ha (by positivity)
          (by have := Finset.mem_range.1 hj; omega)
    _ = 2 * ((range (k + 1)).card : ℤ) := by
        congr 1
        exact sum_range_boole_eq m _ _ fun j => by simp only [Finset.mem_range]; omega
    _ = a + 1 := by rw [Finset.card_range]; push_cast; omega

theorem sum_abs_fV_succ (P : Params n a) : ∑ x : ZMod n, |fV n a (x + 1) - fV n a x| = 2 := by
  have ha1 := P.a_lt; have ha0 := P.a_pos
  calc ∑ x : ZMod n, |fV n a (x + 1) - fV n a x|
      = ∑ x : ZMod n, |fZ n a ((x.val : ℤ) + 1) - fZ n a (x.val : ℤ)| :=
        Finset.sum_congr rfl fun x _ => by rw [fV_add_one, fV]
    _ = ∑ k ∈ range n, |fZ n a ((k : ℤ) + 1) - fZ n a (k : ℤ)| :=
        sum_zmod_val (fun k : ℕ => |fZ n a ((k : ℤ) + 1) - fZ n a (k : ℤ)|)
    _ = ∑ k ∈ range n, if ((k : ℤ) + 1 = a ∨ (k : ℤ) + 1 = n) then (1 : ℤ) else 0 :=
        Finset.sum_congr rfl fun k hk => abs_fZ_succ P (by positivity)
          (by exact_mod_cast Finset.mem_range.1 hk)
    _ = ({a - 1, n - 1} : Finset ℕ).card := sum_range_boole_eq n _ _ fun k => by
        simp only [Finset.mem_insert, Finset.mem_singleton]; omega
    _ = 2 := by rw [Finset.card_pair (by omega)]; norm_num

theorem sum_abs_diag0 (P : Params n a) :
    ∑ i : ZMod n, |fV n a (2 * i + 1) - fV n a (2 * i)| = 2 := by
  obtain ⟨m, hm⟩ := P.even
  obtain ⟨k, hk⟩ := P.odd
  have hn2 : n = 2 * m := by omega
  have ha1 := P.a_lt
  calc ∑ i : ZMod n, |fV n a (2 * i + 1) - fV n a (2 * i)|
      = ∑ i : ZMod n, |fZ n a (2 * (i.val : ℤ) + 1) - fZ n a (2 * (i.val : ℤ))| :=
        Finset.sum_congr rfl fun i _ => by rw [fV_two_mul_add_one, fV_two_mul]
    _ = 2 * ∑ j ∈ range m, |fZ n a (2 * (j : ℤ) + 1) - fZ n a (2 * (j : ℤ))| :=
        sum_two_mul hn2 (fun t => |fZ n a (t + 1) - fZ n a t|) fun t => by
          simp only [add_right_comm t (n : ℤ) 1, fZ_add_n]
    _ = 2 * ∑ j ∈ range m,
          if (2 * (j : ℤ) + 1 = a ∨ 2 * (j : ℤ) + 1 = n) then (1 : ℤ) else 0 := by
        congr 1
        exact Finset.sum_congr rfl fun j hj => abs_fZ_succ P (by positivity)
          (by have := Finset.mem_range.1 hj; omega)
    _ = 2 * (({k} : Finset ℕ).card : ℤ) := by
        congr 1
        exact sum_range_boole_eq m _ _ fun j => by simp only [Finset.mem_singleton]; omega
    _ = 2 := by simp

theorem sum_abs_diag1 (P : Params n a) :
    ∑ i : ZMod n, |fV n a (2 * i + 2) - fV n a (2 * i + 1)| = 2 := by
  obtain ⟨m, hm⟩ := P.even
  obtain ⟨k, hk⟩ := P.odd
  have hn2 : n = 2 * m := by omega
  have ha1 := P.a_lt
  calc ∑ i : ZMod n, |fV n a (2 * i + 2) - fV n a (2 * i + 1)|
      = ∑ i : ZMod n, |fZ n a (2 * (i.val : ℤ) + 2) - fZ n a (2 * (i.val : ℤ) + 1)| :=
        Finset.sum_congr rfl fun i _ => by rw [fV_two_mul_add_two, fV_two_mul_add_one]
    _ = 2 * ∑ j ∈ range m, |fZ n a (2 * (j : ℤ) + 2) - fZ n a (2 * (j : ℤ) + 1)| :=
        sum_two_mul hn2 (fun t => |fZ n a (t + 2) - fZ n a (t + 1)|) fun t => by
          simp only [add_right_comm t (n : ℤ) 1, add_right_comm t (n : ℤ) 2, fZ_add_n]
    _ = 2 * ∑ j ∈ range m,
          if (2 * (j : ℤ) + 1 + 1 = a ∨ 2 * (j : ℤ) + 1 + 1 = n) then (1 : ℤ) else 0 := by
        congr 1
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [show (2 : ℤ) * j + 2 = 2 * j + 1 + 1 by ring]
        exact abs_fZ_succ P (by positivity) (by have := Finset.mem_range.1 hj; omega)
    _ = 2 * (({m - 1} : Finset ℕ).card : ℤ) := by
        congr 1
        exact sum_range_boole_eq m _ _ fun j => by simp only [Finset.mem_singleton]; omega
    _ = 2 := by simp

end

end B0035
