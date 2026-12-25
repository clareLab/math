module

public import SelbergDefinitions.FixedPoint.DataOf
public import SelbergOrthogonality.FixedPoint.DataSigns
public import SelbergOrthogonality.Interpolation.TwSignsData
public import SelbergOrthogonality.MainFinish.Signed
public import SelbergOrthogonality.FixedPoint.MasterOps
public import SelbergOrthogonality.Interpolation.ULevels
public import SelbergOrthogonality.ShortPrimes.Main

@[expose] public section

noncomputable section

open Finset Real
open Selberg.Interpolation

namespace Selberg.FixedPoint

theorem twistE_le_one (d : ℕ) : twistE d PrimChar.one ≤ 1 := by
  unfold twistE
  have := Nat.mod_lt (d / 2 + parity PrimChar.one) (by norm_num : 0 < 2)
  omega

theorem oscPsi_abs_le (x : ℝ) : |MainFinish.oscPsi x| ≤ 1 := by
  rw [abs_of_nonneg (MainFinish.oscPsi_nonneg x)]
  exact MainFinish.oscBump.le_one

theorem oscPsi_lipschitz : ∃ Lψ : ℝ, 0 ≤ Lψ ∧
    ∀ x y, |MainFinish.oscPsi x - MainFinish.oscPsi y| ≤ Lψ * |x - y| := by
  have hcs : HasCompactSupport MainFinish.oscPsi :=
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport _)
      (MainFinish.oscPsi_tsupport.trans Set.Ioo_subset_Icc_self)
  obtain ⟨K, hK⟩ := (MainFinish.oscPsi_contDiff 1).lipschitzWith_of_hasCompactSupport hcs
    (by norm_num)
  refine ⟨K, K.2, fun x y => ?_⟩
  have h := hK.dist_le_mul x y
  rwa [Real.dist_eq, Real.dist_eq] at h

theorem data_signs {d : ℕ} (hd : 5 ≤ d) {n : ℕ} {S : Fin n → LocalData} {C₀ : ℝ} {L₀ : ℕ}
    (hS : ∀ i, IsLocalData d (S i) C₀ L₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℕ, 1 ≤ L → ∃ εb : ℕ → Bool, ∀ i,
      ErrHyp (dataOf d L (S i) (toSign εb)) (constructionEps d) C C C ∧
      (∀ l (s h : ℕ), 2 ^ l ≤ s → s + h ≤ 2 * 2 ^ l →
        ‖∑ m ∈ Ico s (s + h), (dataOf d L (S i) (toSign εb)).b m‖ ≤
          C * (((2 : ℝ) ^ l) ^ constructionEps d * √(h : ℝ))) ∧
      (∀ l (σ : Bool) (r v : ℝ), 1 / 2 ≤ r → r ≤ 2 → 0 ≤ v → v ≤ ((2 : ℝ) ^ l) ^ 4 →
        ‖∑ m ∈ Ico (2 ^ l) (2 * 2 ^ l),
          phaseCoeff (dataOf d L (S i) (toSign εb)).A MainFinish.oscPsi d ((2 : ℝ) ^ l) r v
            (if σ then 1 else -1) m‖ ≤
          C * ((2 : ℝ) ^ l) ^ (1 / 2 + constructionEps d)) := by
  obtain ⟨C₁, hC₁, hpoly⟩ := family_poly (by omega : 2 ≤ d) hS
  obtain ⟨Lψ, hLψ, hψL⟩ := oscPsi_lipschitz
  obtain ⟨C, hC, hsign⟩ := twsigns_data hd (ι := Fin n) hC₁ MainFinish.oscPsi hLψ
    oscPsi_abs_le hψL
  refine ⟨C, hC, fun L hL => ?_⟩
  obtain ⟨εb, h1, h2, h3⟩ := hsign (fun i => eulerCoeff (fun p => ((S i).A0 p)⁻¹))
    (fun i => eulerCoeff (fun p => (S i).A0 p)) (fun i m hm => (hpoly i m hm).2)
    (fun i m hm => (hpoly i m hm).1) L (twistE d PrimChar.one) hL (twistE_le_one d)
  have hA : ∀ i m, 0 < m → (dataOf d L (S i) (toSign εb)).A m =
      signedKernel εb m • eulerCoeff (fun p => ((S i).A0 p)⁻¹) m :=
    fun i m hm => initCoeff_signed (hS i).constA εb hm
  refine ⟨εb, fun i => ⟨h1 i _ rfl rfl rfl (baseArch d L).hr (hA i), fun l s h hs hsh => ?_,
    fun l σ r v hr1 hr2 hv0 hv => ?_⟩⟩
  · refine le_of_eq_of_le (congrArg norm (Finset.sum_congr rfl fun m hm => ?_)) (h2 i l s h hs hsh)
    have hm0 : 0 < m := lt_of_lt_of_le (Nat.two_pow_pos l)
      (hs.trans (Finset.mem_Ico.mp hm).1)
    exact invCoeff_signed (S i) εb hm0
  · refine le_of_eq_of_le (congrArg norm (Finset.sum_congr rfl fun m hm => ?_))
      (h3 i l σ r v hr1 hr2 hv0 hv)
    have hm0 : 0 < m := lt_of_lt_of_le (Nat.two_pow_pos l)
      (Finset.mem_Ico.mp hm).1
    unfold phaseCoeff
    rw [hA i m hm0, Complex.real_smul, Complex.real_smul]
    ring

theorem eps_small {d : ℕ} (hd : 5 ≤ d) : 0 ≤ constructionEps d ∧ constructionEps d ≤ 1 / 200000 := by
  have h : (5 : ℝ) ≤ d := by exact_mod_cast hd
  have hp : 0 < 100 * (d : ℝ) * ((d : ℝ) - 1) := by nlinarith
  unfold constructionEps tau
  refine ⟨by positivity, ?_⟩
  rw [div_div, div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith

theorem data_ops {d : ℕ} (hd : 5 ≤ d) {C : ℝ} (hC : 0 ≤ C) :
    ∃ CE : ℝ, 0 ≤ CE ∧ ∃ L₄ : ℕ, ∀ D : Data, D.d = d → L₄ ≤ D.L →
      ErrHyp D (constructionEps d) C C C → ELin D ∧ EBound D CE := by
  obtain ⟨he0, he1⟩ := eps_small hd
  obtain ⟨P₀, -, hP₀⟩ := elin_exists (by omega : 3 ≤ d) hC hC hC he0 he1
  obtain ⟨P₀', -, CE, hCE, hP₀'⟩ := ebound_exists (by omega : 3 ≤ d) hC hC hC he0 he1
  obtain ⟨P₁, hP₁3, hP₁⟩ := level0_admissible ShortPrimes.errPsi_le
  refine ⟨CE, hCE, max (max ⌈P₀⌉₊ ⌈P₀'⌉₊) ⌈P₁⌉₊, fun D hDd hL hE => ?_⟩
  have hL0 : P₀ ≤ D.L := (Nat.le_ceil P₀).trans (by exact_mod_cast (le_trans (le_trans
    (le_max_left _ _) (le_max_left _ _)) hL))
  have hL0' : P₀' ≤ D.L := (Nat.le_ceil P₀').trans (by exact_mod_cast (le_trans (le_trans
    (le_max_right _ _) (le_max_left _ _)) hL))
  have hL1 : P₁ ≤ D.L := (Nat.le_ceil P₁).trans (by exact_mod_cast (le_trans
    (le_max_right _ _) hL))
  have hDL1 : (1 : ℝ) ≤ D.L := by linarith
  have hadm : ∀ a, ∀ j < mainLevels.count (D.bigP a) 0, mainLevels.Admissible (D.bigP a) 0 j :=
    fun a => hP₁ _ (hL1.trans (D.bigP_ge (by exact_mod_cast hDL1) a))
  exact ⟨hP₀ D hDd hL0 hadm hE, hP₀' D hDd hL0' hadm hE⟩

end Selberg.FixedPoint
