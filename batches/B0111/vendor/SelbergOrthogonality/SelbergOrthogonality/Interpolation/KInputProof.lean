module

public import SelbergOrthogonality.Interpolation.KLimInst
public import SelbergOrthogonality.Interpolation.TwRecover
public import SelbergOrthogonality.MainFinish.Root
public import SelbergOrthogonality.ShortPrimes.Main

@[expose] public section

noncomputable section

open Finset Real Set MeasureTheory Filter
open scoped ComplexConjugate

namespace Selberg.Interpolation

open Selberg.FixedPoint

theorem A_lin {D : Data} {ε C1 C2 C3 : ℝ} (hE : ErrHyp D ε C1 C2 C3) (hε1 : ε ≤ 1)
    (hC3 : 0 ≤ C3) (m : ℕ) : ‖D.A m‖ ≤ C3 * m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  have hl1 : 2 ^ Nat.log 2 m ≤ m := Nat.pow_log_le_self 2 hm.ne'
  have hl2 : m < 2 ^ (Nat.log 2 m + 1) := Nat.lt_pow_succ_log_self (by norm_num) m
  have h := hE.short (Nat.log 2 m) m 1 hl1 (by rw [pow_succ] at hl2; omega)
  rw [Nat.Ico_succ_singleton, Finset.sum_singleton, Nat.cast_one, Real.sqrt_one, mul_one] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ hC3)
  have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ Nat.log 2 m := one_le_pow₀ (by norm_num)
  calc ((2 : ℝ) ^ Nat.log 2 m) ^ ε ≤ ((2 : ℝ) ^ Nat.log 2 m) ^ (1 : ℝ) :=
        rpow_le_rpow_of_exponent_le h2 hε1
    _ = (2 : ℝ) ^ Nat.log 2 m := rpow_one _
    _ ≤ m := by exact_mod_cast hl1

theorem kinput_holds : ∀ d : ℕ, 5 ≤ d → ∀ C C₁ : ℝ, 0 ≤ C → 0 ≤ C₁ → ∃ CK : ℝ, 0 < CK ∧
    ∃ L₆ : ℕ, ∀ D : Data, D.d = d →
    L₆ ≤ D.L → D.e = twistE d PrimChar.one → D.w = twistRoot d D.L PrimChar.one →
    ErrHyp D (constructionEps d) C C C → D.A * D.b = 1 →
    (∀ l s h : ℕ, 2 ^ l ≤ s → s + h ≤ 2 * 2 ^ l →
      ‖∑ m ∈ Ico s (s + h), D.b m‖ ≤ C * (((2 : ℝ) ^ l) ^ constructionEps d * √(h : ℝ))) →
    (∀ m : ℕ, 1 ≤ m → ‖D.b m‖ ≤ C₁ * (m : ℝ) ^ (3 * constructionEps d / 8)) →
    ∃ (k : Idx → (Fin 2 → ℂ) →ₗ[ℝ] (ℝ → ℂ)) (δ : ℝ), KHyp D k CK ∧ KLim D k δ ∧ 0 ≤ δ ∧
      δ ≤ 1 / 2 ∧
      (∀ f, Sample D.d f → (∀ x > 0, D.R f x = -f x) → Recovers D k f) ∧
      (∀ f, Sample D.d f → (∀ x > 0, D.R f x = -f x) → ∀ n : ℕ, (n = 1 ∨ D.L ≤ n) →
        D.S f n = D.Dz (D.mom fun p => D.S f p) n + D.E f n) ∧
      ((∀ n, (D.A n).im = 0) → (∀ n, (D.b n).im = 0) →
        (∀ I z, k I (star z) =ᵐ[MeasureTheory.volume.restrict (Set.Ioi 0)]
          fun x => conj (k I z x)) ∧
        ∀ g, FinNorm constructionVarpi g → ∀ n : ℕ,
          D.E (fun x => conj (g x)) n = conj (D.E g n)) := by
  intro d hd C C₁ hC hC₁
  obtain ⟨hτ0, -⟩ := tau_le hd
  have hd5 : (5 : ℝ) ≤ d := by exact_mod_cast hd
  have hτ2 : tau d ≤ 1 / 2000 := by
    have hp : 0 < 100 * (d : ℝ) * ((d : ℝ) - 1) := by nlinarith
    unfold tau
    rw [div_le_div_iff₀ hp (by norm_num)]
    nlinarith
  have hεe : constructionEps d = tau d / 100 := rfl
  have hε0 : 0 < constructionEps d := by rw [hεe]; positivity
  have hε : constructionEps d ≤ 1 / 200000 := by rw [hεe]; linarith
  have hη0 : 0 < 3 * constructionEps d / 8 := by positivity
  have hη : 3 * constructionEps d / 8 ≤ tau d / 16 := by rw [hεe]; linarith
  set Cb := max (max C C₁) 1 with hCbd
  have hCb1 : 1 ≤ Cb := le_max_right _ _
  have hCCb : C ≤ Cb := (le_max_left _ _).trans (le_max_left _ _)
  have hC₁Cb : C₁ ≤ Cb := (le_max_right _ _).trans (le_max_left _ _)
  obtain ⟨L₀, hK⟩ := klim_exists hd hC hC hC hε0.le hε (by linarith : 0 ≤ Cb) hη0 hη (CA := C)
    (δ := 1 / 4) (by norm_num) (by norm_num)
  obtain ⟨P₁, -, hP₁⟩ := level0_admissible ShortPrimes.errPsi_le
  refine ⟨2 * CJ Cb (3 * constructionEps d / 8), by unfold CJ gramK; positivity,
    max L₀ (max 2 ⌈P₁⌉₊), fun D hDd hL _ hw hE hAb hsh hbg => ?_⟩
  have hL2 : 2 ≤ D.L := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL
  have hLP : P₁ ≤ D.L := (Nat.le_ceil P₁).trans (by
    exact_mod_cast le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL)
  have hadm : ∀ a, ∀ j < mainLevels.count (D.bigP a) 0, mainLevels.Admissible (D.bigP a) 0 j :=
    fun a => hP₁ _ (hLP.trans (D.bigP_ge (by omega) a))
  have hA := A_lin hE (by linarith) hC
  have hsh' : ShortB D.b Cb (constructionEps d) := fun l s h h1 h2 =>
    (hsh l s h h1 h2).trans (mul_le_mul_of_nonneg_right hCCb (by positivity))
  have hbg' : ∀ m : ℕ, 1 ≤ m → ‖D.b m‖ ≤ Cb * (m : ℝ) ^ (3 * constructionEps d / 8) :=
    fun m hm => (hbg m hm).trans (mul_le_mul_of_nonneg_right hC₁Cb (by positivity))
  obtain ⟨k, hU, hk, hKL, hreal⟩ := hK D hDd (le_trans (le_max_left _ _) hL) hadm hE hsh' hbg' hA
  have hw' : conj D.w = D.w := by rw [hw]; exact MainFinish.twistRoot_one_conj d D.L
  refine ⟨k, 1 / 4, hk, hKL, by norm_num, by norm_num,
    fun f hf hR => recovers hL2 hU hk hKL (by norm_num) hAb hA hbg' (by linarith) hf hR,
    fun f hf hR n hn => ?_, fun hAr hbr => ?_⟩
  · obtain ⟨-, -, C', hC'⟩ := hf
    exact D.S_ident_nat hL2 hA hC' hR n hn
  · have hA' : ∀ n, conj (D.A n) = D.A n := fun n => Complex.conj_eq_iff_im.mpr (hAr n)
    have hb' : ∀ n, conj (D.b n) = D.b n := fun n => Complex.conj_eq_iff_im.mpr (hbr n)
    exact ⟨hreal hA' hb' hw', fun g _ n => D.E_conj hA' hw' g n⟩

end Selberg.Interpolation
