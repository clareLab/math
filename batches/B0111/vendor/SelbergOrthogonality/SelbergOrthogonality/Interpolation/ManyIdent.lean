module

public import SelbergOrthogonality.Interpolation.ManyErrorMain
public import SelbergOrthogonality.Interpolation.ELin

@[expose] public section

noncomputable section

open Finset Real MeasureTheory Set Filter
open scoped Topology

namespace Selberg.Interpolation

theorem large_cancel {f : ℝ → ℂ} {m B y : ℝ} (hm : 0 < m) (hB : 0 < B) (hy : 0 < y) :
    (∫ t in Ioi 0, (kap ((t / y - m) / B) : ℂ) * f t) / (B * y) =
      ∫ z in Icc (0 : ℝ) 1, (kap z : ℂ) * f ((m + B * z) * y) := by
  set G : ℝ → ℂ := fun t => (kap ((t / y - m) / B) : ℂ) * f t with hG
  have h0 : ∫ t in Ioi 0, G t = ∫ t, G t := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => ?_
    have ht' : t ≤ 0 := not_lt.mp ht
    have hty : t / y ≤ 0 := div_nonpos_of_nonpos_of_nonneg ht' hy.le
    have hneg : (t / y - m) / B < 0 := div_neg_of_neg_of_pos (by linarith) hB
    have hk : kap ((t / y - m) / B) = 0 := kap_of_not_mem fun h => absurd h.1 (not_le.mpr hneg)
    simp only [hG, hk, Complex.ofReal_zero, zero_mul]
  have hBy : 0 < B * y := mul_pos hB hy
  have h1 : ∫ z, G (z * (B * y) + m * y) = |(B * y)⁻¹| • ∫ t, G t := by
    rw [Measure.integral_comp_mul_right (fun u => G (u + m * y)) (B * y),
      integral_add_right_eq_self]
  have e : ∀ z : ℝ, ((z * (B * y) + m * y) / y - m) / B = z := by
    intro z
    field_simp
    ring
  have h2 : (fun z => G (z * (B * y) + m * y)) = fun z => (kap z : ℂ) * f ((m + B * z) * y) := by
    funext z
    simp only [hG, e]
    congr 2
    ring
  have h3 : ∫ z, (kap z : ℂ) * f ((m + B * z) * y) =
      ∫ z in Icc (0 : ℝ) 1, (kap z : ℂ) * f ((m + B * z) * y) :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by
      rw [kap_of_not_mem hz, Complex.ofReal_zero, zero_mul]).symm
  rw [h2, h3, abs_of_pos (inv_pos.mpr hBy)] at h1
  rw [h0, h1, Complex.real_smul, div_eq_inv_mul]
  push_cast
  ring

theorem dyadic_part {β : Type*} [AddCommMonoid β] (g : ℕ → β) (hg : g 0 = 0) (J : ℕ) :
    ∑ j ∈ range J, ∑ m ∈ Ico (2 ^ j) (2 * 2 ^ j), g m = ∑ m ∈ range (2 ^ J), g m := by
  induction J with
  | zero => simp [hg]
  | succ J ih => rw [sum_range_succ, ih, pow_succ', sum_range_add_sum_Ico _ (by omega)]

theorem dyadic_hasSum {a : ℕ → ℂ} (ha0 : a 0 = 0) (ha : Summable fun m => ‖a m‖) :
    HasSum (fun j : ℕ => ∑ m ∈ Ico (2 ^ j) (2 * 2 ^ j), a m) (∑' m, a m) := by
  have hn : Summable fun j : ℕ => ‖∑ m ∈ Ico (2 ^ j) (2 * 2 ^ j), a m‖ := by
    refine summable_of_sum_range_le (c := ∑' m, ‖a m‖) (fun _ => norm_nonneg _) fun J => ?_
    calc ∑ j ∈ range J, ‖∑ m ∈ Ico (2 ^ j) (2 * 2 ^ j), a m‖
        ≤ ∑ j ∈ range J, ∑ m ∈ Ico (2 ^ j) (2 * 2 ^ j), ‖a m‖ :=
          sum_le_sum fun j _ => norm_sum_le _ _
      _ = ∑ m ∈ range (2 ^ J), ‖a m‖ := dyadic_part (fun m => ‖a m‖) (by simp [ha0]) J
      _ ≤ ∑' m, ‖a m‖ := ha.sum_le_tsum _ fun _ _ => norm_nonneg _
  have hs := hn.of_norm
  have t2 : Tendsto (fun J : ℕ => ∑ m ∈ range (2 ^ J), a m) atTop (𝓝 (∑' m, a m)) :=
    ha.of_norm.hasSum.tendsto_sum_nat.comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  have heq := tendsto_nhds_unique hs.hasSum.tendsto_sum_nat
    (t2.congr fun J => (dyadic_part a ha0 J).symm)
  rw [← heq]
  exact hs.hasSum

theorem Af_summable {A : ArithmeticFunction ℂ} {CA C : ℝ} (hA : ∀ m : ℕ, ‖A m‖ ≤ CA * m)
    {f : ℝ → ℂ} (hf : ∀ x : ℝ, 0 ≤ x → x ^ 4 * ‖f x‖ ≤ C) {y : ℝ} (hy : 0 < y) :
    Summable fun m : ℕ => ‖A m * f (m * y)‖ := by
  have hCA : 0 ≤ CA := by
    have := hA 1
    rw [Nat.cast_one, mul_one] at this
    exact (norm_nonneg _).trans this
  have hC : 0 ≤ C := by
    have := hf 0 le_rfl
    simpa using this
  set K := CA * C * (y ^ 4)⁻¹ with hK
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_)
    ((Real.summable_nat_rpow.mpr (by norm_num : (-3 : ℝ) < -1)).mul_left K)
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm
    simp
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hmy : 0 < (m : ℝ) * y := mul_pos hm0 hy
  have hfy : ‖f (m * y)‖ ≤ C * (((m : ℝ) * y) ^ 4)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
    exact hf _ hmy.le
  have e : CA * m * (C * (((m : ℝ) * y) ^ 4)⁻¹) = K * (m : ℝ) ^ (-3 : ℝ) := by
    rw [hK, rpow_neg hm0.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, rpow_natCast]
    field_simp
  rw [norm_mul, ← e]
  exact mul_le_mul (hA m) hfy (norm_nonneg _) (by positivity)

theorem recover_mom_hasSum {X H : ℝ} {G : ℕ → ℕ → ℂ} {T : ℕ → ℂ}
    (h : ∀ p ∈ primesIn X H, HasSum (fun j => G j p) (T p)) (x : ℝ) :
    HasSum (fun j => recover 2 X H (moment 2 X H (G j)) x) (recover 2 X H (moment 2 X H T) x) := by
  simp only [recover, moment, Matrix.mulVec, dotProduct]
  exact (hasSum_sum fun r _ => ((hasSum_sum fun r' _ =>
    (hasSum_sum fun p hp => (h p hp).mul_left _).mul_left _)).mul_left _).mul_left _

namespace Data

variable (D : Data)

theorem block_eq {f : ℝ → ℂ} (hR : ∀ x > 0, D.R f x = -f x) (Xr : ℝ) {M : ℕ} (hM : 1 ≤ M)
    {y : ℝ} (hy : 0 < y) :
    D.block Xr M f y = ∑ m ∈ Ico M (2 * M), D.A m * f (m * y) := by
  have hmy : ∀ m ∈ Finset.Ico M (2 * M), (0 : ℝ) < m := fun m hm => by
    have := (Finset.mem_Ico.mp hm).1
    exact_mod_cast (show 0 < m by omega)
  unfold block
  split_ifs
  · unfold blockSmall
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun m hm => ?_
    rw [hR _ (mul_pos (hmy m hm) hy)]
    ring
  · unfold blockLarge
    obtain ⟨hB1, -⟩ := blockB_bounds M hM
    refine sum_congr rfl fun m hm => ?_
    have hm0 := hmy m hm
    rw [large_cancel hm0 (by linarith) hy]
    have hneg : ∫ z in Icc (0 : ℝ) 1, (kap z : ℂ) * D.R f ((m + blockB M * z) * y) =
        -∫ z in Icc (0 : ℝ) 1, (kap z : ℂ) * f ((m + blockB M * z) * y) := by
      rw [← integral_neg]
      refine setIntegral_congr_fun measurableSet_Icc fun z hz => ?_
      have hz0 : 0 < (m : ℝ) + blockB M * z := by nlinarith [hz.1]
      rw [hR _ (mul_pos hz0 hy)]
      ring
    rw [hneg, hR _ (mul_pos hm0 hy)]
    ring

theorem block_hasSum {CA C : ℝ} (hA : ∀ m : ℕ, ‖D.A m‖ ≤ CA * m) {f : ℝ → ℂ}
    (hf : ∀ x : ℝ, 0 ≤ x → x ^ 4 * ‖f x‖ ≤ C) (hR : ∀ x > 0, D.R f x = -f x) (Xr : ℝ) {y : ℝ}
    (hy : 0 < y) : HasSum (fun j : ℕ => D.block Xr (2 ^ j) f y) (D.S f y) := by
  have h := dyadic_hasSum (a := fun m : ℕ => D.A m * f (m * y)) (by simp) (Af_summable hA hf hy)
  unfold S
  convert h using 1
  funext j
  exact D.block_eq hR Xr Nat.one_le_two_pow hy

theorem S_ident (hL : 2 ≤ D.L) {CA C : ℝ} (hA : ∀ m : ℕ, ‖D.A m‖ ≤ CA * m) {f : ℝ → ℂ}
    (hf : ∀ x : ℝ, 0 ≤ x → x ^ 4 * ‖f x‖ ≤ C) (hR : ∀ x > 0, D.R f x = -f x) {x : ℝ}
    (hx : x = 1 ∨ (D.L : ℝ) ≤ x) :
    D.S f x = D.Dz (D.mom fun p => D.S f p) x + D.E f x := by
  have hL2 : (2 : ℝ) ≤ D.L := by exact_mod_cast hL
  rcases hx with rfl | hx
  · rw [Dz, D.pieceSum_low _ (by linarith), zero_add, E, ite_eq_left rfl]
    exact (D.block_hasSum hA hf hR 1 one_pos).tsum_eq.symm
  · have hL1 : 1 ≤ D.L := by omega
    obtain ⟨I, hI, hxI⟩ := D.exists_piece hL1 hx
    have hx1 : x ≠ 1 := by intro h; rw [h] at hx; linarith
    have hx0 : 0 < x := by linarith
    rw [Dz, D.pieceSum_eq hL1 _ hI hxI, E, ite_eq_right hx1, D.pieceSum_eq hL1 _ hI hxI]
    have hrec := recover_mom_hasSum (X := D.X I) (H := D.H I)
      (G := fun j (p : ℕ) => D.block (D.X I) (2 ^ j) f p) (T := fun p : ℕ => D.S f p)
      (fun p hp => D.block_hasSum hA hf hR _ (by
        exact_mod_cast (mem_filter.mp hp).2.pos)) x
    have hloc : HasSum (fun j : ℕ => D.localErr (D.block (D.X I) (2 ^ j) f) I x)
        (D.S f x - recover 2 (D.X I) (D.H I) (D.mom (fun p => D.S f p) I) x) :=
      (D.block_hasSum hA hf hR _ hx0).sub hrec
    rw [hloc.tsum_eq]
    ring

theorem S_ident_nat (hL : 2 ≤ D.L) {CA C : ℝ} (hA : ∀ m : ℕ, ‖D.A m‖ ≤ CA * m) {f : ℝ → ℂ}
    (hf : ∀ x : ℝ, 0 ≤ x → x ^ 4 * ‖f x‖ ≤ C) (hR : ∀ x > 0, D.R f x = -f x) (n : ℕ)
    (hn : n = 1 ∨ D.L ≤ n) :
    D.S f n = D.Dz (D.mom fun p => D.S f p) n + D.E f n :=
  D.S_ident hL hA hf hR (by
    rcases hn with rfl | hn
    · exact Or.inl Nat.cast_one
    · exact Or.inr (by exact_mod_cast hn))

end Data

end Selberg.Interpolation
