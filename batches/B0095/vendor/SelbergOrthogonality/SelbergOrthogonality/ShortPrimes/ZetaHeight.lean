module

public import SelbergOrthogonality.ShortPrimes.ZetaDisc
public import SelbergOrthogonality.ShortPrimes.ZetaWindow

@[expose] public section

noncomputable section
open Complex Set Metric MeasureTheory
open scoped Classical

namespace Selberg.ShortPrimes

theorem exists_good_height (hRH : _root_.RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 4 ≤ X → ∃ T ∈ Icc X (X + 1),
      ∀ s : ℂ, 1 / 4 ≤ s.re → s.re ≤ 3 / 4 → |s.im| = T →
        riemannZeta s ≠ 0 ∧ ‖deriv riemannZeta s / riemannZeta s‖ ≤ C * Real.log (X + 4) ^ 2 := by
  obtain ⟨A, hA, hwindow⟩ := exists_window_card_le
  obtain ⟨C, hC, hdisc⟩ := zeta_disc_bound hRH
  refine ⟨C * (32 * A + 2), by positivity, fun X hX => ?_⟩
  let L := Real.log (X + 4)
  have hL : 1 ≤ L := by
    dsimp [L]
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  let δ := 1 / ((32 * A + 2) * L)
  have hden : 0 < (32 * A + 2) * L := mul_pos (by linarith) (by linarith)
  have hδ : 0 < δ := one_div_pos.mpr hden
  have hδle : δ ≤ 1 / 2 := by
    dsimp [δ]
    apply (div_le_iff₀ hden).mpr
    nlinarith
  let E : Set ℂ := {ρ | ρ.re = 1 / 2 ∧ X - 1 / 2 ≤ |ρ.im| ∧
    |ρ.im| ≤ X + 3 / 2 ∧ riemannZeta ρ = 0}
  have hfin : E.Finite := by
    refine (ZeroCount.finite_zeros_compact differentiable_riemannZeta₁
      (c := 1) (by simp) (isCompact_closedBall 0 (X + 3))).subset ?_
    intro ρ hρ
    change ρ.re = 1 / 2 ∧ X - 1 / 2 ≤ |ρ.im| ∧ |ρ.im| ≤ X + 3 / 2 ∧ riemannZeta ρ = 0 at hρ
    have hn : ρ ≠ 1 := by
      intro he
      rw [he, one_re] at hρ
      norm_num at hρ
    refine ⟨?_, ?_⟩
    · rw [mem_closedBall, dist_zero_right]
      refine (Complex.norm_le_abs_re_add_abs_im ρ).trans ?_
      rw [hρ.1, abs_of_pos (by norm_num : 0 < (1 / 2 : ℝ))]
      linarith [hρ.2.2.1]
    · have he := hρ.2.2.2
      rw [riemannZeta_eq_inv_sub_mul hn, mul_eq_zero] at he
      exact he.resolve_left (inv_ne_zero (sub_ne_zero.mpr hn))
  let Z := hfin.toFinset
  have hZ (ρ : ℂ) : ρ ∈ Z ↔ ρ.re = 1 / 2 ∧ X - 1 / 2 ≤ |ρ.im| ∧
      |ρ.im| ≤ X + 3 / 2 ∧ riemannZeta ρ = 0 := hfin.mem_toFinset
  have hzcount (ρ : ℂ) : (Z.val.count ρ : ℕ∞) ≤ analyticOrderAt riemannZeta ρ := by
    by_cases hρ : ρ ∈ Z
    · have hp := (hZ ρ).mp hρ
      have hn : ρ ≠ 1 := by
        intro he
        rw [he, one_re] at hp
        norm_num at hp
      have ho : 1 ≤ analyticOrderAt riemannZeta ρ :=
        Order.one_le_iff_ne_zero.mpr ((analyticAt_riemannZeta hn).analyticOrderAt_ne_zero.mpr hp.2.2.2)
      exact (show (Z.val.count ρ : ℕ∞) ≤ 1 by
        exact_mod_cast (Multiset.nodup_iff_count_le_one.mp Z.nodup ρ)).trans ho
    · have hρ' : ρ ∉ Z.val := hρ
      rw [Multiset.count_eq_zero_of_notMem hρ', Nat.cast_zero]
      exact zero_le
  let F (t : ℝ) := Z.filter fun ρ => |ρ.im - t| ≤ 1 / 2
  have hF (t : ℝ) : ((F t).card : ℝ) ≤ A * Real.log (X + 2 + 4) := by
    change (((F t).val).card : ℝ) ≤ _
    rw [show (F t).val = Z.val.filter (fun ρ => |ρ.im - t| ≤ 1 / 2) from rfl]
    exact hwindow (X + 2) (by linarith) Z.val (fun ρ hρ => by
      have hp := (hZ ρ).mp (show ρ ∈ Z from hρ)
      exact ⟨hp.1, by linarith [hp.2.2.1]⟩) hzcount t
  have hF' (t : ℝ) : ((F t).card : ℝ) ≤ 2 * A * L := by
    have hl : Real.log (X + 2 + 4) ≤ 2 * L := by
      dsimp [L]
      rw [show 2 * Real.log (X + 4) = Real.log ((X + 4) ^ 2) from by
        rw [Real.log_pow]
        norm_num]
      exact Real.log_le_log (by linarith) (by nlinarith)
    exact (hF t).trans (by nlinarith [mul_le_mul_of_nonneg_left hl hA])
  have hsub : Z ⊆ (F X ∪ F (X + 1)) ∪ (F (-X) ∪ F (-(X + 1))) := by
    intro ρ hρ
    have hp := (hZ ρ).mp hρ
    have hlo := hp.2.1
    have hhi := hp.2.2.1
    by_cases hpos : 0 ≤ ρ.im
    · rw [abs_of_nonneg hpos] at hlo hhi
      apply Finset.mem_union_left
      by_cases hmid : ρ.im ≤ X + 1 / 2
      · apply Finset.mem_union_left
        exact Finset.mem_filter.mpr ⟨hρ, abs_le.mpr ⟨by linarith, by linarith⟩⟩
      · apply Finset.mem_union_right
        exact Finset.mem_filter.mpr ⟨hρ, abs_le.mpr ⟨by linarith, by linarith⟩⟩
    · rw [abs_of_neg (lt_of_not_ge hpos)] at hlo hhi
      apply Finset.mem_union_right
      by_cases hmid : -ρ.im ≤ X + 1 / 2
      · apply Finset.mem_union_left
        exact Finset.mem_filter.mpr ⟨hρ, abs_le.mpr ⟨by linarith, by linarith⟩⟩
      · apply Finset.mem_union_right
        exact Finset.mem_filter.mpr ⟨hρ, abs_le.mpr ⟨by linarith, by linarith⟩⟩
  have hcardN : Z.card ≤ (F X).card + (F (X + 1)).card + (F (-X)).card + (F (-(X + 1))).card := by
    have h₁ := Finset.card_le_card hsub
    have h₂ := Finset.card_union_le (F X ∪ F (X + 1)) (F (-X) ∪ F (-(X + 1)))
    have h₃ := Finset.card_union_le (F X) (F (X + 1))
    have h₄ := Finset.card_union_le (F (-X)) (F (-(X + 1)))
    omega
  have hcard : (Z.card : ℝ) ≤ 8 * A * L := by
    have h := (show (Z.card : ℝ) ≤ ((F X).card : ℝ) + ((F (X + 1)).card : ℝ) +
        ((F (-X)).card : ℝ) + ((F (-(X + 1))).card : ℝ) by exact_mod_cast hcardN)
    linarith [hF' X, hF' (X + 1), hF' (-X), hF' (-(X + 1))]
  have hδZ : 2 * δ * (Z.card : ℝ) < 1 := by
    rw [show 2 * δ * (Z.card : ℝ) = (2 * (Z.card : ℝ)) / ((32 * A + 2) * L) by
      dsimp [δ]
      ring, div_lt_one hden]
    nlinarith
  let B : Set ℝ := ⋃ ρ ∈ Z, Icc (|ρ.im| - δ) (|ρ.im| + δ)
  have hBfin : volume B ≠ ⊤ := by
    refine ne_of_lt ((measure_biUnion_finset_le Z _).trans_lt ?_)
    exact ENNReal.sum_lt_top.mpr fun ρ _ => measure_Icc_lt_top
  have hB : volume.real B ≤ 2 * δ * Z.card := by
    calc
      volume.real B ≤ ∑ ρ ∈ Z, volume.real (Icc (|ρ.im| - δ) (|ρ.im| + δ)) :=
        measureReal_biUnion_finset_le Z _
      _ = ∑ ρ ∈ Z, (2 * δ) := by
        refine Finset.sum_congr rfl fun ρ _ => ?_
        rw [Real.volume_real_Icc_of_le (by linarith)]
        ring
      _ = 2 * δ * Z.card := by rw [Finset.sum_const, nsmul_eq_mul]; ring
  have hex : ∃ T ∈ Icc X (X + 1), T ∉ B := by
    by_contra! hh
    have hvol := measureReal_mono (show Icc X (X + 1) ⊆ B from hh) hBfin
    rw [Real.volume_real_Icc_of_le (by linarith)] at hvol
    linarith
  obtain ⟨T, hT, hTnot⟩ := hex
  have hsep (ρ : ℂ) (hre : ρ.re = 1 / 2) (hzero : riemannZeta ρ = 0) :
      δ ≤ abs (T - abs ρ.im) := by
    by_contra! hbad
    have hnear := abs_lt.mp hbad
    have hρ : ρ ∈ Z := (hZ ρ).mpr
      ⟨hre, by linarith [hT.1], by linarith [hT.2], hzero⟩
    apply hTnot
    exact mem_iUnion.mpr ⟨ρ, mem_iUnion.mpr ⟨hρ, ⟨by linarith, by linarith⟩⟩⟩
  refine ⟨T, hT, fun s hslo hshi hsim => ?_⟩
  have hsep' (ρ : ℂ) (hre : ρ.re = 1 / 2) (hzero : riemannZeta ρ = 0) :
      δ ≤ ‖s - ρ‖ := calc
    δ ≤ abs (T - abs ρ.im) := hsep ρ hre hzero
    _ ≤ |s.im - ρ.im| := by rw [← hsim]; exact abs_abs_sub_abs_le_abs_sub _ _
    _ ≤ ‖s - ρ‖ := by simpa only [Complex.sub_im] using Complex.abs_im_le_norm (s - ρ)
  constructor
  · intro hzero
    have h1 : s ≠ 1 := by
      intro he
      rw [he, one_re] at hshi
      norm_num at hshi
    have htriv : ¬ ∃ n : ℕ, s = -2 * (n + 1) := by
      rintro ⟨n, he⟩
      rw [he] at hslo
      simp at hslo
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have hcrit := hRH s hzero htriv h1
    have h := hsep' s hcrit hzero
    rw [sub_self, norm_zero] at h
    linarith
  · have hb := hdisc s δ hslo (by linarith) (by linarith [hT.1]) hδ
      (hδle.trans (by norm_num)) hsep'
    have hlog : Real.log |s.im| ≤ L := by
      rw [hsim]
      exact Real.log_le_log (by linarith [hT.1]) (by linarith [hT.2])
    refine hb.trans ?_
    calc
      C * Real.log |s.im| / δ ≤ C * L / δ := by gcongr
      _ = C * (32 * A + 2) * Real.log (X + 4) ^ 2 := by
        dsimp [δ, L]
        rw [div_eq_mul_inv, one_div, inv_inv]
        ring

end Selberg.ShortPrimes
