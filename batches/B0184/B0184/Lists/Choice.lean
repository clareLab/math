module

public import B0184.Lists.SphereBound
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

noncomputable section

namespace B0184

open Finset Real Classical

theorem exists_sphereLists {m s b : ℕ} (hm : 0 < m) (hs : 0 < s) (hb : 0 < b)
    (h : m ≤ b ^ s) : ∃ g : PositionLists m,
      log m - ((s : ℝ) * log b - log m + 3 * log ((s : ℝ) * b ^ 2 + 1) + 4 * (s : ℝ) * log 2) ≤
        g.deficit := by
  obtain ⟨t, ht⟩ := exists_layer s b hb
  set L := univ.filter fun r : Fin s → Fin b => sqNorm r = t
  have hL : ∀ r ∈ L, sqNorm r = t := fun r hr => (mem_filter.1 hr).2
  have hne : L.Nonempty := by
    rw [← card_pos]
    have : (0 : ℝ) < (b : ℝ) ^ s / ((s : ℝ) * b ^ 2 + 1) := by
      have : (0 : ℝ) < b := Nat.cast_pos.2 hb
      positivity
    exact_mod_cast this.trans_le ht
  exact ⟨sphereLists hm h L t hL hne, sphereLists_deficit hm h hb L t hL hne ht⟩

theorem exists_sphereLists_sqrt {m : ℕ} (hm : 0 < m) : ∃ g : PositionLists m,
    log m - (17 + 14 * √(log (2 * (m : ℝ)))) ≤ g.deficit := by
  have hmR : (1 : ℝ) ≤ m := Nat.one_le_cast.2 hm
  have hlog2m : 0 < log (2 * (m : ℝ)) := Real.log_pos (by linarith)
  set t := √(log (2 * (m : ℝ))) with htdef
  have ht : 0 < t := Real.sqrt_pos.2 hlog2m
  have ht2 : t ^ 2 = log (2 * (m : ℝ)) := Real.sq_sqrt hlog2m.le
  set s := ⌈t⌉₊ with hsdef
  have hs : 0 < s := Nat.ceil_pos.2 ht
  have hsR : (0 : ℝ) < s := Nat.cast_pos.2 hs
  have hts : t ≤ s := Nat.le_ceil t
  have hst : (s : ℝ) < t + 1 := Nat.ceil_lt_add_one ht.le
  set x := (m : ℝ) ^ ((s : ℝ)⁻¹) with hxdef
  have hx1 : 1 ≤ x := Real.one_le_rpow hmR (by positivity)
  set b := ⌈x⌉₊ with hbdef
  have hbx : x ≤ b := Nat.le_ceil x
  have hb2 : (b : ℝ) < x + 1 := Nat.ceil_lt_add_one (by linarith)
  have hbR : (1 : ℝ) ≤ b := hx1.trans hbx
  have hb : 0 < b := by exact_mod_cast (show (0 : ℝ) < b by linarith)
  have hmb : m ≤ b ^ s := by
    have hxs : x ^ s = m := Real.rpow_inv_natCast_pow (by linarith) hs.ne'
    have : (m : ℝ) ≤ (b : ℝ) ^ s := by
      rw [← hxs]
      exact pow_le_pow_left₀ (by linarith) hbx s
    exact_mod_cast this
  obtain ⟨g, hg⟩ := exists_sphereLists hm hs hb hmb
  refine ⟨g, le_trans ?_ hg⟩
  have hlogx : log x = (s : ℝ)⁻¹ * log m := by
    rw [hxdef, Real.log_rpow (by linarith)]
  have hlogb : log b ≤ log 2 + (s : ℝ)⁻¹ * log m := by
    have : (b : ℝ) ≤ 2 * x := by linarith
    calc log (b : ℝ) ≤ log (2 * x) := Real.log_le_log (by linarith) this
      _ = log 2 + log x := Real.log_mul (by norm_num) (by linarith)
      _ = _ := by rw [hlogx]
  have hlm : (s : ℝ)⁻¹ * log m ≤ t := by
    have h1 : log (m : ℝ) ≤ log (2 * (m : ℝ)) := Real.log_le_log (by linarith) (by linarith)
    have h2 : log (2 * (m : ℝ)) ≤ t * s := by
      rw [← ht2, sq]
      exact mul_le_mul_of_nonneg_left hts ht.le
    rw [inv_mul_le_iff₀ hsR]
    linarith
  have hm0 : 0 ≤ log (m : ℝ) := Real.log_nonneg hmR
  have h1 : (s : ℝ) * log b ≤ s * log 2 + log m := by
    have := mul_le_mul_of_nonneg_left hlogb hsR.le
    rw [mul_add, ← mul_assoc, mul_inv_cancel₀ hsR.ne', one_mul] at this
    exact this
  have hsb : (1 : ℝ) ≤ (s : ℝ) * b ^ 2 := by
    have : (1 : ℝ) ≤ s := Nat.one_le_cast.2 hs
    nlinarith
  have h2 : log ((s : ℝ) * b ^ 2 + 1) ≤ log 2 + log s + 2 * log b := by
    calc log ((s : ℝ) * b ^ 2 + 1) ≤ log (2 * ((s : ℝ) * b ^ 2)) :=
          Real.log_le_log (by positivity) (by linarith)
      _ = log 2 + log s + 2 * log b := by
          rw [Real.log_mul (by norm_num) (by positivity), Real.log_mul hsR.ne' (by positivity),
            Real.log_pow]
          push_cast
          ring
  have h3 : log (s : ℝ) ≤ t := by
    have := Real.log_le_sub_one_of_pos hsR
    linarith
  have h4 : log (b : ℝ) ≤ log 2 + t := by linarith
  have hl2 := Real.log_two_lt_d9
  have hl2' : 0 < log 2 := Real.log_pos (by norm_num)
  have h5 : (s : ℝ) * log 2 ≤ (t + 1) * log 2 := mul_le_mul_of_nonneg_right hst.le hl2'.le
  have h6 : t * log 2 ≤ t * 0.6931471808 := mul_le_mul_of_nonneg_left hl2.le ht.le
  linarith

end B0184
