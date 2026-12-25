module

public import SelbergOrthogonality.FixedPoint.TwFixed
public import SelbergOrthogonality.FixedPoint.Decay
public import SelbergOrthogonality.FixedPoint.MasterSigned
public import SelbergOrthogonality.FixedPoint.RowMass
public import SelbergOrthogonality.Interpolation.ESum

@[expose] public section

noncomputable section

open Finset Real Filter
open Selberg.Interpolation

namespace Selberg.FixedPoint

theorem pow_cond_eventually {C C0 θ κ : ℝ} (hC : 0 ≤ C) (hC0 : 0 ≤ C0) (hθκ : θ < κ) :
    ∃ X₂ : ℝ, ∀ x : ℝ, X₂ ≤ x → C * log x ^ (-3 : ℝ) ≤ 1 ∧
      C * (1 + log x) ^ C0 * x ^ θ ≤ x ^ κ := by
  have hK : 0 < C * (2 : ℝ) ^ C0 + 1 := by positivity
  have hlog : Tendsto (fun x : ℝ => log x ^ (-3 : ℝ)) atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3)).comp tendsto_log_atTop
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp
    ((eventually_log_pow_small (r := C0) (by linarith : 0 < κ - θ) (one_div_pos.mpr hK)).and
      ((eventually_small hlog (1 / (C + 1)) (by positivity)).and (eventually_ge_atTop 3)))
  refine ⟨X₀, fun x hx => ?_⟩
  obtain ⟨hs, hl, hx3⟩ := hX₀ x hx
  have hx0 : 0 < x := by linarith
  have hl1 : 1 ≤ log x := by
    rw [le_log_iff_exp_le hx0]
    exact (exp_one_lt_d9.le.trans (by norm_num)).trans hx3
  have hl0 : 0 < log x := by linarith
  refine ⟨?_, ?_⟩
  · calc C * log x ^ (-3 : ℝ) ≤ C * (1 / (C + 1)) := mul_le_mul_of_nonneg_left hl hC
      _ ≤ 1 := by
          rw [mul_one_div, div_le_one (by linarith)]
          linarith
  · have h1 : (1 + log x) ^ C0 ≤ (2 : ℝ) ^ C0 * log x ^ C0 := by
      rw [← mul_rpow (by norm_num) hl0.le]
      exact rpow_le_rpow (by linarith) (by linarith) hC0
    have h2 : x ^ θ = x ^ κ * x ^ (-(κ - θ)) := by
      rw [← rpow_add hx0]
      ring_nf
    have hB : 0 ≤ x ^ (-(κ - θ)) * log x ^ C0 := by positivity
    have hxk : 0 < x ^ κ := rpow_pos_of_pos hx0 κ
    calc C * (1 + log x) ^ C0 * x ^ θ ≤ C * ((2 : ℝ) ^ C0 * log x ^ C0) * x ^ θ := by
          gcongr
      _ = (C * (2 : ℝ) ^ C0) * x ^ κ * (x ^ (-(κ - θ)) * log x ^ C0) := by rw [h2]; ring
      _ ≤ (C * (2 : ℝ) ^ C0) * x ^ κ * (1 / (C * (2 : ℝ) ^ C0 + 1)) := by
          apply mul_le_mul_of_nonneg_left hs
          positivity
      _ ≤ x ^ κ := by
          rw [mul_one_div, div_le_iff₀ hK]
          nlinarith [mul_nonneg (mul_nonneg hC (rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) C0)) hxk.le]

theorem rcoef_maj {d : ℕ} {S : LocalData} {C₀ : ℝ} {L₀ : ℕ} (hS : IsLocalData d S C₀ L₀)
    {θ κ : ℝ} (hθ : 0 ≤ θ) (hθκ : θ < κ) (hκ : 0 ≤ κ) :
    ∃ L₅ : ℕ, L₀ ≤ L₅ ∧ ∀ L : ℕ, L₅ ≤ L → ∀ (ε : ℕ → ℤˣ) (c : ℕ → ℂ),
      (∀ p : ℕ, p.Prime → L ≤ p → Admissible p (c p)) →
      (∀ p : ℕ, p.Prime → L ≤ p → ‖c p‖ ≤ (p : ℝ) ^ (-θ) * log p ^ (-3 : ℝ)) →
      ∀ n : ℕ, ‖rcoef S L ε c n‖ ≤ maj (2 * max 1 |C₀|) |C₀| θ L n ∧
        (n ≠ 0 → maj (2 * max 1 |C₀|) |C₀| θ L n ≤ (n : ℝ) ^ κ) := by
  set C := max 1 |C₀| with hCdef
  have hC1 : 1 ≤ C := le_max_left _ _
  obtain ⟨X₂, hX₂⟩ := pow_cond_eventually (C := 2 * C) (C0 := |C₀|) (by linarith) (abs_nonneg _)
    hθκ
  refine ⟨max L₀ ⌈X₂⌉₊, le_max_left _ _, fun L hL ε c hadm hb n => ?_⟩
  have hL₀ : L₀ ≤ L := (le_max_left _ _).trans hL
  have hpX : ∀ p : ℕ, L ≤ p → X₂ ≤ p := fun p hp =>
    (Nat.le_ceil X₂).trans (by exact_mod_cast (le_max_right _ _).trans (hL.trans hp))
  have hlocmaj : ∀ p : ℕ, p.Prime → L ≤ p →
      locmaj C |C₀| θ L p 1 = (p : ℝ) ^ (-θ) * (C * log p ^ (-3 : ℝ)) := by
    intro p _ hp
    unfold locmaj mloc
    rw [ite_eq_right (not_lt.mpr hp), ite_eq_left rfl, Nat.cast_one, mul_one]
  have hlog1 : ∀ p : ℕ, p.Prime → L ≤ p → C * log p ^ (-3 : ℝ) ≤ 1 := by
    intro p hp hpL
    have h := (hX₂ p (hpX p hpL)).1
    have h0 : 0 ≤ log (p : ℝ) ^ (-3 : ℝ) := rpow_nonneg (log_natCast_nonneg p) _
    nlinarith
  have hpθ : ∀ p : ℕ, p.Prime → (p : ℝ) ^ (-θ) ≤ 1 := fun p hp =>
    rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hp.one_lt.le) (by linarith)
  refine ⟨rcoef_norm_le hS hL₀ ε (le_max_right _ _) hadm (fun p hp hpL => ?_)
    (fun p hp hpL => ?_) n, fun hn => ?_⟩
  · rw [hlocmaj p hp hpL]
    have h0 : 0 ≤ log (p : ℝ) ^ (-3 : ℝ) := rpow_nonneg (log_natCast_nonneg p) _
    have h1 : 0 ≤ (p : ℝ) ^ (-θ) := rpow_nonneg (Nat.cast_nonneg _) _
    calc ‖c p‖ ≤ (p : ℝ) ^ (-θ) * log p ^ (-3 : ℝ) := hb p hp hpL
      _ ≤ (p : ℝ) ^ (-θ) * (C * log p ^ (-3 : ℝ)) := by
          apply mul_le_mul_of_nonneg_left _ h1
          nlinarith
  · rw [hlocmaj p hp hpL]
    have h0 : 0 ≤ C * log (p : ℝ) ^ (-3 : ℝ) :=
      mul_nonneg (by linarith) (rpow_nonneg (log_natCast_nonneg p) _)
    calc (p : ℝ) ^ (-θ) * (C * log p ^ (-3 : ℝ)) ≤ 1 * 1 :=
          mul_le_mul (hpθ p hp) (hlog1 p hp hpL) h0 zero_le_one
      _ = 1 := one_mul 1
  · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
    have hms := mstar_le_rpow (C := 2 * C) (C0 := |C₀|) (θ := θ) (L := L) (κ := κ) (by linarith) hκ
      (fun p hpL _ => (hX₂ p (hpX p hpL)).1) (fun p hpL _ => (hX₂ p (hpX p hpL)).2) hn
    unfold maj
    calc (n : ℝ) ^ (-θ) * mstar (2 * C) |C₀| θ L n ≤ 1 * (n : ℝ) ^ κ :=
          mul_le_mul (rpow_le_one_of_one_le_of_nonpos hn1 (by linarith)) hms
            (mstar_nonneg (by linarith) n) zero_le_one
      _ = (n : ℝ) ^ κ := one_mul _

theorem rcoef_prime (S : LocalData) (L : ℕ) (ε : ℕ → ℤˣ) (c : ℕ → ℂ) {n : ℕ} (hn : n.Prime) :
    rcoef S L ε c n = 0 := by
  unfold rcoef
  rw [ite_eq_left hn]

theorem rcoef_sum_pow {r : ℕ → ℂ} {M : ℕ → ℝ} (hr : ∀ n, ‖r n‖ ≤ M n)
    (hM : ∀ n, n ≠ 0 → M n ≤ (n : ℝ) ^ (1 / 500 : ℝ)) :
    Summable fun n : ℕ => ‖r n‖ * (n : ℝ) ^ (-(1 + 1 / 250 : ℝ)) := by
  refine Summable.of_nonneg_of_le (fun n => mul_nonneg (norm_nonneg _) (rpow_nonneg
    (Nat.cast_nonneg _) _)) (fun n => ?_) (summable_nat_rpow.mpr (by norm_num :
      (-(1 + 1 / 500) : ℝ) < -1))
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · subst h0
    rw [Nat.cast_zero, zero_rpow (by norm_num), mul_zero]
    exact rpow_nonneg le_rfl _
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hpos
  calc ‖r n‖ * (n : ℝ) ^ (-(1 + 1 / 250 : ℝ)) ≤ (n : ℝ) ^ (1 / 500 : ℝ) *
        (n : ℝ) ^ (-(1 + 1 / 250 : ℝ)) :=
        mul_le_mul_of_nonneg_right ((hr n).trans (hM n hpos.ne')) (rpow_nonneg hn0.le _)
    _ = (n : ℝ) ^ (-(1 + 1 / 500) : ℝ) := by
        rw [← rpow_add hn0]
        norm_num

theorem ecst_nonneg {L : ℕ} (hL : 1 ≤ L) {CE : ℝ} (hCE : 0 ≤ CE) (n : ℕ) : 0 ≤ ecst L CE n := by
  unfold ecst
  split_ifs
  · exact hCE
  · have hP := lvP_one hL (pieceOf L n).1
    have hX : lvP L (pieceOf L n).1 ≤ Xof L (pieceOf L n) := Levels.left_ge (by linarith) _ _
    exact mul_nonneg hCE (rpow_nonneg (by linarith) _)
  · exact le_rfl

theorem rcoef_sum_ecst {C C0 θ κ : ℝ} (hC : 1 ≤ C) (hC0 : 0 ≤ C0) (hθ : 0 < θ) (hθκ : θ < κ)
    (hκ : κ < 1 / 1500) :
    ∃ L0 : ℕ, 3 ≤ L0 ∧ ∀ L : ℕ, L0 ≤ L → ∀ (r : ℕ → ℂ) (CE Cul : ℝ), 0 ≤ CE →
      (∀ n, ‖r n‖ ≤ maj C C0 θ L n) → (∀ n, n.Prime → r n = 0) →
      (∀ a i, ∑ _ij ∈ (retFin L a).filter (fun ij => ij.1 = i), mainLevels.len (lvP L a) i ≤
        Cul * lvP L a ^ lam i) →
      Summable fun n => ‖r n‖ * ecst L CE n := by
  obtain ⟨L0, hL0, hm⟩ := row_mass hC hC0 hθ.le hθκ hκ
  refine ⟨L0, hL0, fun L hL r CE Cul hCE hr hrp hul => ?_⟩
  have hL1 : 1 ≤ L := by omega
  refine ev_weight (by linarith) hθ r (ecst L CE) hr hrp (ecst_nonneg hL1 hCE)
    (by unfold ecst; rw [ite_eq_left rfl]) (hm L hL (ecst L CE) lam CE Cul hCE
      (ecst_nonneg hL1 hCE) (fun a ij hij n hn => ?_) hul).1
  have hin : InPiece L (a, ij) n := ⟨hij, hn⟩
  have hpe : pieceOf L n = (a, ij) := pieceOf_eq hL1 hin
  obtain ⟨hb1, hb2, -⟩ := piece_bounds hL1 hin
  have hLn : L ≤ n := by
    have := (lvP_ge (L := L) a).trans (hb1.trans hb2)
    exact_mod_cast this
  unfold ecst
  rw [ite_eq_right (by omega : n ≠ 1), ite_eq_left hLn, hpe]
  have hP := lvP_one hL1 a
  have hexp : -lam ij.1 - 4 / 1000 ≤ (0 : ℝ) := by linarith [lam_nonneg ij.1]
  have e : (-(lam ij.1) - 0.004 : ℝ) = -lam ij.1 - 4 / 1000 := by norm_num
  rw [e]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by linarith) hb1 hexp) hCE

end Selberg.FixedPoint
