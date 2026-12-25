module

public import SelbergOrthogonality.FixedPoint.Apply
public import SelbergOrthogonality.FixedPoint.DataOf
public import SelbergOrthogonality.FixedPoint.Weights
public import SelbergOrthogonality.FixedPoint.MainSigned
public import SelbergOrthogonality.FixedPoint.Real
public import SelbergOrthogonality.OffLine.Final
public import SelbergOrthogonality.Interpolation.KInputProof

@[expose] public section

noncomputable section

open Finset Real Filter
open scoped ComplexConjugate
open Selberg.Interpolation

namespace Selberg.FixedPoint

theorem signedKernel_abs (ε : ℕ → Bool) (n : ℕ) : ‖signedKernel ε n‖ = 1 := by
  rw [signedKernel, norm_prod]
  apply prod_eq_one
  intro p _
  cases ε p <;> norm_num [signValue]

theorem init_real {d : ℕ} {S : LocalData} {C₀ : ℝ} {L₀ : ℕ} (hS : IsLocalData d S C₀ L₀)
    (hR : RealData S L₀) (ε : ℕ → ℤˣ) (n : ℕ) : (eulerCoeff (initFactor S ε) n).im = 0 :=
  eulerCoeff_real (fun p hp k => inv_real (by
    rw [constantCoeff_signed, hS.constA p hp]
    exact one_ne_zero) (fun m => hR.2.1 (ε p) p m hp) k) n

theorem invf_real {S : LocalData} {L₀ : ℕ} (hR : RealData S L₀) (ε : ℕ → ℤˣ) (n : ℕ) :
    (eulerCoeff (fun p => signed (ε p) (S.A0 p)) n).im = 0 :=
  eulerCoeff_real (fun p hp k => hR.2.1 (ε p) p k hp) n

theorem pow_mono_exp {C a b : ℝ} (hC : 0 ≤ C) (hab : a ≤ b) {m : ℕ} (hm : 1 ≤ m) :
    C * (m : ℝ) ^ a ≤ C * (m : ℝ) ^ b :=
  mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le (by exact_mod_cast hm) hab) hC

theorem _root_.Selberg.main_signed_both : MainTheorem SignedAtBoth := by
  refine main_signed_both_of fun d hd n S C₀ L₀ hS => ?_
  have hτ := tau_pos' (by omega : 2 ≤ d)
  have hθ : 0 < thetaMain d := by rw [thetaMain_eq]; positivity
  have hθs := thetaMain_small hd
  obtain ⟨he0, he1⟩ := eps_small hd
  obtain ⟨C, hC, hsig⟩ := data_signs hd hS
  obtain ⟨C₁, hC₁, hpoly⟩ := family_poly (by omega : 2 ≤ d) hS
  obtain ⟨CE, hCE, L₄, hops⟩ := data_ops hd hC.le
  obtain ⟨CK, hCK, L₆, hKin⟩ := kinput_holds d hd C C₁ hC.le hC₁.le
  have htw0 := fun i => apply_twfixed hd (hS i) hCK hCE
  choose L₁ hL₁0 htw using htw0
  have hmaj0 := fun i => rcoef_maj (hS i) hθ.le (by linarith : thetaMain d < 1 / 500)
    (by norm_num : (0 : ℝ) ≤ 1 / 500)
  choose L₅ hL₅0 hmaj using hmaj0
  have hCm : (1 : ℝ) ≤ 2 * max 1 |C₀| := by linarith [le_max_left 1 |C₀|]
  obtain ⟨L₇, -, hsumE⟩ := rcoef_sum_ecst hCm (abs_nonneg C₀) hθ hθs (by norm_num)
  obtain ⟨Cul, -, L₃, -, hul⟩ := ul_bound
  obtain ⟨P₁, -, hP₁⟩ := level0_admissible ShortPrimes.errPsi_le
  have hmc' (sgn : Bool) := mc_signedSign sgn hd he0 he1 hC₁.le hC.le
    MainFinish.oscPsi_contDiff MainFinish.oscPsi_tsupport
  choose P₀ hP₀ hmc using hmc'
  set M : ℕ := max (max (max L₀ (Finset.univ.sup L₁)) (max (Finset.univ.sup L₅) L₇))
    (max (max L₃ ⌈P₁⌉₊) (max (max (max ⌈P₀ true⌉₊ ⌈P₀ false⌉₊) L₄) (max L₆ 2))) with hM
  refine ⟨M, by omega, fun L hL => ⟨rootSign_cases d L, ?_⟩⟩
  have hLi1 : ∀ i, L₁ i ≤ L := fun i =>
    (Finset.le_sup (f := L₁) (Finset.mem_univ i)).trans (by omega)
  have hLi5 : ∀ i, L₅ i ≤ L := fun i =>
    (Finset.le_sup (f := L₅) (Finset.mem_univ i)).trans (by omega)
  have hL2 : 2 ≤ L := by omega
  have hLP₁ : P₁ ≤ L := (Nat.le_ceil P₁).trans (by exact_mod_cast (show ⌈P₁⌉₊ ≤ L by omega))
  have hLP₀ (sgn : Bool) : P₀ sgn ≤ L := (Nat.le_ceil (P₀ sgn)).trans (by
    exact_mod_cast (show ⌈P₀ sgn⌉₊ ≤ L by cases sgn <;> omega))
  obtain ⟨εb, hεb⟩ := hsig L (by omega)
  refine ⟨toSign εb, fun i => ?_⟩
  set ε := toSign εb with hεdef
  set D := dataOf d L (S i) ε with hDdef
  obtain ⟨hErr, hsh, hph⟩ := hεb i
  obtain ⟨hE, hEB⟩ := hops D rfl (by show L₄ ≤ L; omega) hErr
  have hAb : D.A * D.b = 1 := init_mul_inv (hS i).constA ε
  have hbbd : ∀ m : ℕ, 1 ≤ m → ‖D.b m‖ ≤ C₁ * (m : ℝ) ^ (3 * constructionEps d / 8) := by
    intro m hm
    have e : D.b m = signedKernel εb m • eulerCoeff (fun p => (S i).A0 p) m :=
      invCoeff_signed (S i) εb hm
    rw [e, norm_smul, signedKernel_abs, one_mul]
    exact (hpoly i m hm).1
  obtain ⟨k, δ, hk, hKL, -, hδ1, hrec, hid, hreal⟩ :=
    hKin D rfl (by show L₆ ≤ L; omega) rfl rfl hErr hAb hsh hbbd
  obtain ⟨u, hb, hadm, hcr, hMq⟩ := htw i L (hLi1 i) ε D k rfl rfl hk hE hEB
    (fun hR => hreal (init_real (hS i) hR ε) (invf_real hR ε))
  obtain ⟨CA, hCA⟩ := initCoeff_bound (hS i) ε
  set c := cOf (pieceOf L) (vOf L) u with hc
  have hmj := hmaj i L (hLi5 i) ε c hadm hb
  have hrS := rcoef_sum_pow (fun n => (hmj n).1) (fun n hn => (hmj n).2 hn)
  have hrE := hsumE L (by omega) (rcoef (S i) L ε c) CE Cul hCE (fun n => (hmj n).1)
    (fun n hn => rcoef_prime (S i) L ε c hn) (hul L (by omega))
  have hadm0 : ∀ a, ∀ j < mainLevels.count (D.bigP a) 0, mainLevels.Admissible (D.bigP a) 0 j :=
    fun a => hP₁ _ (hLP₁.trans (D.bigP_ge (by exact_mod_cast (by omega : 1 ≤ L)) a))
  have hAbd : ∀ m : ℕ, 1 ≤ m → ‖D.A m‖ ≤ C₁ * (m : ℝ) ^ constructionEps d := by
    intro m hm
    have e : D.A m = signedKernel εb m • eulerCoeff (fun p => ((S i).A0 p)⁻¹) m :=
      initCoeff_signed (hS i).constA εb hm
    rw [e, norm_smul, signedKernel_abs, one_mul]
    exact ((hpoly i m hm).2).trans (pow_mono_exp hC₁.le (by linarith) hm)
  have hErrS (sgn : Bool) : SignedError sgn d L (localCoeff (S i) L ε c) := by
    obtain ⟨Cm, hCm⟩ := hmc sgn (S i) ε u D k CK CE CA δ (rootSign d L) C₁
      (3 * constructionEps d / 8) rfl (hLP₀ sgn) rfl hCK hCE (rootSign_cases d L) hk
      hE hEB hKL hδ1 hCA hMq hAb hC₁.le (by linarith) hbbd hrS hrE hadm0 hAbd
      (fun l r v hr1 hr2 hv0 hv => by
        cases sgn
        · exact hph l true r v hr1 hr2 hv0 hv
        · exact hph l false r v hr1 hr2 hv0 hv)
    refine ⟨Cm, ?_⟩
    have h := hCm (mainBeta ((d : ℝ) / 2) (twistOscillationShift d L (twistE d PrimChar.one))
      (twistRoot d L PrimChar.one).re)
    unfold constructionVarpi
    exact h
  exact ⟨c, ⟨hb, hadm, hcr, mc_tests hd hL2 rfl rfl rfl rfl rfl hCK hCE hk hE hEB hrec hid hCA hMq,
    hErrS true⟩, hErrS false⟩

theorem _root_.Selberg.main_signed : MainTheorem SignedAt :=
  main_signed_both.mono fun _ _ _ _ _ ⟨d, hd, h⟩ =>
    ⟨d, hd, signedMeanSign_true_iff.mp (h true)⟩

theorem _root_.Selberg.uniform_main : MainTheorem fun _ => True :=
  main_signed.mono fun _ _ _ _ _ _ => trivial

end Selberg.FixedPoint
