module

public import B0184.Counter.Main
public import B0184.Cost.Stabilization

@[expose] public section

noncomputable section

namespace B0184

open Finset Real Classical

theorem log_one_add_le_two_sqrt {L : ℝ} (hL : 0 ≤ L) : log (1 + L) ≤ 2 * √L := by
  set s := √L with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg L
  have hsL : s ^ 2 = L := Real.sq_sqrt hL
  have h1 : log (1 + L) ≤ log ((1 + s) ^ 2) :=
    Real.log_le_log (by linarith) (by nlinarith)
  have h2 : log (1 + s) ≤ s := by
    have := Real.log_le_sub_one_of_pos (show 0 < 1 + s by linarith)
    linarith
  rw [Real.log_pow] at h1
  push_cast at h1
  linarith

theorem log_two_pow_ten_lt : 10 * log 2 < 7 := by
  have := Real.log_two_lt_d9
  linarith

theorem Tinf_erasure_lt {ε : ℝ} (h0 : 0 < ε) (hL : 10000 ≤ logScale ε) :
    Tinf (erasure ε) < T (erasure ε) := by
  have hinv : 0 < 1 / ε := by positivity
  have hexp : exp 10000 ≤ 1 / ε := (Real.le_log_iff_exp_le hinv).1 hL
  have hexp' := Real.add_one_le_exp 10000
  have hε : 10001 * ε ≤ 1 := by
    have : (10001 : ℝ) ≤ 1 / ε := by linarith
    rwa [le_div_iff₀ h0] at this
  have h1 : ε < 1 := by linarith
  set L := logScale ε with hLdef
  set t := 1 / (400 * ε) with htdef
  have ht0 : 0 ≤ t := by positivity
  have htε : t * ε = 1 / 400 := by rw [htdef]; field_simp
  set m := ⌊t⌋₊ with hmdef
  have hmt : (m : ℝ) ≤ t := Nat.floor_le ht0
  have htm : t < m + 1 := Nat.lt_floor_add_one t
  have hmε : (m : ℝ) * ε ≤ 1 / 400 := by
    have := mul_le_mul_of_nonneg_right hmt h0.le
    linarith
  have hmε' : 1 / 800 ≤ (m : ℝ) * ε := by
    have := mul_lt_mul_of_pos_right htm h0
    nlinarith
  have hmR : (0 : ℝ) < m := by
    by_contra hc
    push Not at hc
    nlinarith
  have hm : 0 < m := by exact_mod_cast hmR
  have hl2 := Real.log_two_lt_d9
  have hl2' := Real.log_two_gt_d9
  have h10 := log_two_pow_ten_lt
  have hlog1024 : log (1024 : ℝ) = 10 * log 2 := by
    rw [show (1024 : ℝ) = 2 ^ 10 by norm_num, Real.log_pow]
    norm_num
  have hlogm : L - 7 ≤ log (m : ℝ) := by
    have hge : 1 / ε / 800 ≤ (m : ℝ) := by
      rw [div_div, div_le_iff₀ (by positivity)]
      nlinarith
    have := Real.log_le_log (by positivity) hge
    rw [Real.log_div hinv.ne' (by norm_num)] at this
    have h800 : log (800 : ℝ) ≤ log 1024 := Real.log_le_log (by norm_num) (by norm_num)
    rw [hLdef, logScale]
    linarith
  have hlog2m : log (2 * (m : ℝ)) ≤ L := by
    rw [hLdef, logScale]
    refine Real.log_le_log (by positivity) ?_
    rw [le_div_iff₀ h0]
    nlinarith
  have hsq : √(log (2 * (m : ℝ))) ≤ √L := Real.sqrt_le_sqrt hlog2m
  obtain ⟨g, hg⟩ := exists_sphereLists_sqrt hm
  have hD : L - 24 - 14 * √L ≤ g.deficit := by linarith
  have hblock := oneErasure_bound g ε h0 h1 hm
  set b₁ := oneErasureProb ε m with hb₁
  have hpow1 : (1 - ε) ^ (m - 1) ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  have hpow2 : 1 - ((m - 1 : ℕ) : ℝ) * ε ≤ (1 - ε) ^ (m - 1) := by
    have := one_add_le_pow_of_two_add_nonneg (a := -ε) (by linarith) (m - 1)
    rw [show (1 : ℝ) + -ε = 1 - ε by ring] at this
    linarith
  have hcast : ((m - 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast Nat.sub_le m 1
  have hpow3 : 399 / 400 ≤ (1 - ε) ^ (m - 1) := by
    have := mul_le_mul_of_nonneg_right hcast h0.le
    linarith
  have hb₁eq : b₁ = (m : ℝ) * ε * (1 - ε) ^ (m - 1) := by rw [hb₁, oneErasureProb]
  have hb₁lo : (m : ℝ) * ε * (399 / 400) ≤ b₁ := by
    rw [hb₁eq]
    exact mul_le_mul_of_nonneg_left hpow3 (by positivity)
  have hb₁hi : b₁ ≤ 1 / 400 := by
    rw [hb₁eq]
    have := mul_le_mul_of_nonneg_left hpow1 (show 0 ≤ (m : ℝ) * ε by positivity)
    linarith
  have hb₁pos : 0 < b₁ := lt_of_lt_of_le (mul_pos (mul_pos hmR h0) (by norm_num)) hb₁lo
  have hb₁lt : b₁ < 1 := by linarith
  have hh := binEntropy_le hb₁lt
  have hlogb : log (1 / b₁) ≤ 7 := by
    have hinvb : 1 / b₁ ≤ 1024 := by
      rw [div_le_iff₀ hb₁pos]
      nlinarith
    have := Real.log_le_log (by positivity) hinvb
    linarith
  set s := √L with hsdef
  have hL0 : 0 ≤ L := by linarith
  have hsL : s ^ 2 = L := Real.sq_sqrt hL0
  have hs100 : 100 ≤ s := by
    have h := Real.sqrt_le_sqrt (show (10000 : ℝ) ≤ L by linarith)
    rwa [show (10000 : ℝ) = 100 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at h
  have hL100 : 100 * s ≤ L := by
    have := mul_le_mul_of_nonneg_right hs100 (by linarith : (0 : ℝ) ≤ s)
    rw [← hsL, sq]
    exact this
  have hK : 0 < L - 14 * s - 43 := by linarith
  have hmV : b₁ * (L - 14 * s - 43) ≤ (m : ℝ) * erasureDeficit ε m := by
    have : b₁ * log (1 / b₁) ≤ b₁ * 7 := mul_le_mul_of_nonneg_left hlogb hb₁pos.le
    have := mul_le_mul_of_nonneg_left hD hb₁pos.le
    have := mul_le_mul_of_nonneg_left hl2.le hb₁pos.le
    linarith
  have hV : ε * (399 / 400) * (L - 14 * s - 43) ≤ erasureDeficit ε m := by
    have h := mul_le_mul_of_nonneg_right hb₁lo hK.le
    have h' : (m : ℝ) * (ε * (399 / 400) * (L - 14 * s - 43)) ≤
        (m : ℝ) * erasureDeficit ε m := by linarith
    exact le_of_mul_le_mul_left h' hmR
  have hV1 := erasure_single_bound h0 h1
  have hlog := log_one_add_le_two_sqrt hL0
  rw [← hsdef] at hlog
  rw [← hLdef] at hV1
  have hgap : ε * (13 + 2 * s) < ε * (399 / 400) * (L - 14 * s - 43) := by
    rw [mul_assoc]
    refine mul_lt_mul_of_pos_left ?_ h0
    linarith
  have hlt : erasureDeficit ε 1 < erasureDeficit ε m := by
    have := mul_le_mul_of_nonneg_left hlog h0.le
    linarith
  have e1 : erasureDeficit ε m = M (erasure ε) - rate (erasure ε) m := rfl
  have e2 : erasureDeficit ε 1 = M (erasure ε) - T (erasure ε) := by
    show M (erasure ε) - T (power (erasure ε) 1) / ((1 : ℕ) : ℝ) = _
    rw [T_power_one, Nat.cast_one, div_one]
  have := Tinf_le_rate (erasure ε) hm
  linarith

end B0184
