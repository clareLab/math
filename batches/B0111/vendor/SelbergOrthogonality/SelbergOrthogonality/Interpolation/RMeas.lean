module

public import SelbergOrthogonality.Interpolation.Space
public import SelbergDefinitions.Interpolation.Operators
public import SelbergOrthogonality.Interpolation.Pieces
public import SelbergOrthogonality.Interpolation.Moments
public import SelbergOrthogonality.Interpolation.Kappa
public import SelbergOrthogonality.Recovery.Kernel
public import SelbergOrthogonality.Interpolation.TwSigns
public import Mathlib.NumberTheory.ArithmeticFunction.Defs
public import Mathlib.MeasureTheory.Function.Floor

@[expose] public section

noncomputable section

open Finset Real Set MeasureTheory
open scoped ComplexConjugate Classical

namespace Selberg.Interpolation

def Kt (d L e : ℕ) : ℝ → ℂ := (Ioi (0 : ℝ)).piecewise (fun v => ((recKernel d L e v : ℝ) : ℂ)) 0

theorem Kt_measurable {d L : ℕ} (hd : 3 ≤ d) (hL : 1 ≤ L) (e : ℕ) : Measurable (Kt d L e) :=
  ContinuousOn.measurable_piecewise
    (Complex.continuous_ofReal.comp_continuousOn (recKernel_continuousOn hd hL e))
    continuousOn_const measurableSet_Ioi

def Rt (d L e : ℕ) (w : ℂ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  w * ∫ y in Ioi 0, Kt d L e (x * y) * conj (f y)

theorem R_eq_Rt {d L e : ℕ} {w : ℂ} {f : ℝ → ℂ} {x : ℝ} (hx : 0 < x) :
    recR d L e w f x = Rt d L e w f x := by
  unfold recR Rt
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro y hy
  simp only
  rw [Kt, Set.piecewise_eq_of_mem _ _ _ (show x * y ∈ Set.Ioi 0 from mul_pos hx hy)]

theorem Rt_sm {d L : ℕ} (hd : 3 ≤ d) (hL : 1 ≤ L) (e : ℕ) (w : ℂ) {f : ℝ → ℂ}
    (hf : StronglyMeasurable f) : StronglyMeasurable (Rt d L e w f) := by
  have h : StronglyMeasurable (fun p : ℝ × ℝ => Kt d L e (p.1 * p.2) * conj (f p.2)) :=
    ((Kt_measurable hd hL e).comp measurable_mul).stronglyMeasurable.mul
      (Complex.continuous_conj.comp_stronglyMeasurable (hf.comp_measurable measurable_snd))
  exact stronglyMeasurable_const.mul (h.integral_prod_right' (ν := volume.restrict (Ioi 0)))

theorem recR_congr {d L e : ℕ} {w : ℂ} {f g : ℝ → ℂ} (h : f =ᵐ[volume.restrict (Ioi 0)] g) :
    recR d L e w f = recR d L e w g := by
  funext x
  unfold recR
  congr 1
  apply integral_congr_ae
  filter_upwards [h] with y hy
  rw [hy]

theorem aesm_of_eqOn {g h : ℝ → ℂ} (hh : Measurable h) (heq : ∀ x, 0 < x → g x = h x) :
    AEStronglyMeasurable g (volume.restrict (Ioi 0)) := by
  refine hh.aestronglyMeasurable.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  exact (heq x hx).symm

theorem recover_continuous (J : ℕ) (X H : ℝ) (z : Fin J → ℂ) : Continuous (recover J X H z) := by
  unfold recover coord
  fun_prop

theorem moment_congr {J : ℕ} {X H : ℝ} {g h : ℕ → ℂ} (hX : 0 ≤ X)
    (heq : ∀ p : ℕ, p.Prime → g p = h p) : moment J X H g = moment J X H h := by
  funext r
  unfold moment
  refine sum_congr rfl fun p hp => ?_
  rw [heq p ((mem_primesIn hX).mp hp).1]

namespace Data

variable (D : Data)

theorem R_congr {f g : ℝ → ℂ} (h : f =ᵐ[volume.restrict (Ioi 0)] g) : D.R f = D.R g := by
  unfold R
  exact recR_congr h

theorem blockSmall_congr {f g : ℝ → ℂ} (h : f =ᵐ[volume.restrict (Ioi 0)] g) (M : ℕ) :
    D.blockSmall M f = D.blockSmall M g := by
  unfold blockSmall
  rw [D.R_congr h]

theorem blockLarge_congr {f g : ℝ → ℂ} (h : f =ᵐ[volume.restrict (Ioi 0)] g) (M : ℕ) :
    D.blockLarge M f = D.blockLarge M g := by
  funext x
  unfold blockLarge
  rw [D.R_congr h]
  refine sum_congr rfl fun m _ => ?_
  rw [integral_congr_ae (show (fun t => (kap ((t / x - m) / blockB M) : ℂ) * f t) =ᵐ[volume.restrict (Ioi 0)]
    (fun t => (kap ((t / x - m) / blockB M) : ℂ) * g t) by filter_upwards [h] with y hy; rw [hy])]

theorem block_congr {f g : ℝ → ℂ} (h : f =ᵐ[volume.restrict (Ioi 0)] g) (Xr : ℝ) (M : ℕ) :
    D.block Xr M f = D.block Xr M g := by
  unfold block
  split_ifs
  · exact D.blockSmall_congr h M
  · exact D.blockLarge_congr h M

theorem E_congr {f g : ℝ → ℂ} (h : f =ᵐ[volume.restrict (Ioi 0)] g) : D.E f = D.E g := by
  have hb : ∀ Xr M, D.block Xr M f = D.block Xr M g := fun Xr M => D.block_congr h Xr M
  funext x
  unfold E
  simp_rw [hb]

theorem blockSmall_rep (hd : 3 ≤ D.d) (hL : 1 ≤ D.L) {M : ℕ} (hM : 1 ≤ M) {f : ℝ → ℂ}
    (hf : StronglyMeasurable f) :
    ∃ g : ℝ → ℂ, Measurable g ∧ ∀ x, 0 < x → D.blockSmall M f x = g x := by
  have hR := Rt_sm hd hL D.e D.w hf
  refine ⟨fun x => -∑ m ∈ Ico M (2 * M), D.A m * Rt D.d D.L D.e D.w f (m * x), ?_, ?_⟩
  · refine Measurable.neg (Finset.measurable_sum _ fun m _ => ?_)
    exact measurable_const.mul (hR.measurable.comp (measurable_const.mul measurable_id))
  · intro x hx
    unfold blockSmall
    congr 1
    refine sum_congr rfl fun m hm => ?_
    have hm1 : (0 : ℝ) < m := by
      have := (mem_Ico.mp hm).1
      exact_mod_cast (show 0 < m by omega)
    unfold R
    rw [R_eq_Rt (mul_pos hm1 hx)]

theorem blockLarge_rep (hd : 3 ≤ D.d) (hL : 1 ≤ D.L) {M : ℕ} (hM : 1 ≤ M) {f : ℝ → ℂ}
    (hf : StronglyMeasurable f) :
    ∃ g : ℝ → ℂ, Measurable g ∧ ∀ x, 0 < x → D.blockLarge M f x = g x := by
  have hR := Rt_sm hd hL D.e D.w hf
  obtain ⟨hB1, -⟩ := blockB_bounds M hM
  set B := blockB M
  have h1 : ∀ m : ℝ, StronglyMeasurable fun x : ℝ => ∫ t in Ioi 0, (kap ((t / x - m) / B) : ℂ) * f t := by
    intro m
    have : StronglyMeasurable (fun p : ℝ × ℝ => (kap ((p.2 / p.1 - m) / B) : ℂ) * f p.2) :=
      (Complex.continuous_ofReal.measurable.comp
        (kap_measurable.comp (by fun_prop))).stronglyMeasurable.mul
        (hf.comp_measurable measurable_snd)
    exact this.integral_prod_right' (ν := volume.restrict (Ioi 0))
  have h2 : ∀ m : ℝ, StronglyMeasurable fun x : ℝ =>
      ∫ z in Icc (0 : ℝ) 1, (kap z : ℂ) * Rt D.d D.L D.e D.w f ((m + B * z) * x) := by
    intro m
    have : StronglyMeasurable (fun p : ℝ × ℝ =>
        (kap p.2 : ℂ) * Rt D.d D.L D.e D.w f ((m + B * p.2) * p.1)) :=
      (Complex.continuous_ofReal.measurable.comp
        (kap_measurable.comp measurable_snd)).stronglyMeasurable.mul
        (hR.comp_measurable (by fun_prop))
    exact this.integral_prod_right' (ν := volume.restrict (Icc 0 1))
  refine ⟨fun x => ∑ m ∈ Ico M (2 * M), D.A m *
    ((∫ t in Ioi 0, (kap ((t / x - m) / B) : ℂ) * f t) / (B * x) +
      (∫ z in Icc (0 : ℝ) 1, (kap z : ℂ) * Rt D.d D.L D.e D.w f ((m + B * z) * x)) -
        Rt D.d D.L D.e D.w f (m * x)), ?_, ?_⟩
  · refine Finset.measurable_sum _ fun m _ => measurable_const.mul ?_
    refine (((h1 m).measurable.div (by fun_prop)).add (h2 m).measurable).sub ?_
    exact hR.measurable.comp (measurable_const.mul measurable_id)
  · intro x hx
    unfold blockLarge
    refine sum_congr rfl fun m hm => ?_
    have hm1 : (0 : ℝ) < m := by
      have := (mem_Ico.mp hm).1
      exact_mod_cast (show 0 < m by omega)
    unfold R
    rw [R_eq_Rt (mul_pos hm1 hx)]
    congr 3
    apply setIntegral_congr_fun measurableSet_Icc
    intro z hz
    simp only
    rw [R_eq_Rt (mul_pos (by nlinarith [hz.1]) hx)]

theorem block_rep (hd : 3 ≤ D.d) (hL : 1 ≤ D.L) (Xr : ℝ) {M : ℕ} (hM : 1 ≤ M) {f : ℝ → ℂ}
    (hf : StronglyMeasurable f) :
    ∃ g : ℝ → ℂ, Measurable g ∧ ∀ x, 0 < x → D.block Xr M f x = g x := by
  unfold block
  split_ifs
  · exact D.blockSmall_rep hd hL hM hf
  · exact D.blockLarge_rep hd hL hM hf

theorem localErr_rep {g g' : ℝ → ℂ} (hg' : Measurable g') (heq : ∀ x, 0 < x → g x = g' x)
    {I : Idx} (hX : 0 ≤ D.X I) :
    ∃ h : ℝ → ℂ, Measurable h ∧ ∀ x, 0 < x → D.localErr g I x = h x := by
  refine ⟨fun x => g' x - recover 2 (D.X I) (D.H I) (D.mom (fun p => g' p) I) x,
    hg'.sub (recover_continuous _ _ _ _).measurable, fun x hx => ?_⟩
  unfold localErr mom
  rw [heq x hx, moment_congr hX (fun p hp => heq p (by exact_mod_cast hp.pos))]

theorem scale_measurable : Measurable D.scale := by
  unfold scale Real.logb
  exact Measurable.nat_floor (by fun_prop)

theorem pieceSum_rep {F F' : Idx → ℝ → ℂ} (hF' : ∀ I, Measurable (F' I))
    (heq : ∀ I x, 0 < x → F I x = F' I x) :
    ∃ h : ℝ → ℂ, Measurable h ∧ ∀ x, 0 < x → D.pieceSum F x = h x := by
  refine ⟨D.pieceSum F', ?_, fun x hx => ?_⟩
  · have hG : ∀ a : ℕ, Measurable fun x : ℝ => ∑ ij ∈ D.retSet a,
        (mainLevels.piece (D.bigP a) ij.1 ij.2).indicator (F' (a, ij)) x := by
      intro a
      exact Finset.measurable_sum _ fun ij _ => (hF' _).indicator measurableSet_Ico
    have hG2 : Measurable fun p : ℝ × ℕ => ∑ ij ∈ D.retSet p.2,
        (mainLevels.piece (D.bigP p.2) ij.1 ij.2).indicator (F' (p.2, ij)) p.1 :=
      measurable_from_prod_countable_left hG
    have h3 := hG2.comp (measurable_id.prodMk D.scale_measurable)
    have h4 : Measurable fun x : ℝ => if x < (D.L : ℝ) then (0 : ℂ) else
        ∑ ij ∈ D.retSet (D.scale x),
          (mainLevels.piece (D.bigP (D.scale x)) ij.1 ij.2).indicator (F' (D.scale x, ij)) x :=
      Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const h3
    have h5 : D.pieceSum F' = fun x : ℝ => if x < (D.L : ℝ) then (0 : ℂ) else
        ∑ ij ∈ D.retSet (D.scale x),
          (mainLevels.piece (D.bigP (D.scale x)) ij.1 ij.2).indicator (F' (D.scale x, ij)) x := by
      funext x
      unfold pieceSum
      simp only [Set.indicator_apply]
    rw [h5]
    exact h4
  · unfold pieceSum
    split_ifs
    · rfl
    · refine sum_congr rfl fun ij _ => ?_
      split_ifs
      · exact heq _ x hx
      · rfl

theorem X_nonneg (hL : 1 ≤ D.L) (I : Idx) : 0 ≤ D.X I := by
  have hP : (0 : ℝ) < D.bigP I.1 := by
    unfold bigP
    have : (1 : ℝ) ≤ D.L := by exact_mod_cast hL
    positivity
  exact hP.le.trans (mainLevels.left_ge hP _ _)

theorem E_rep_sm (hd : 3 ≤ D.d) (hL : 1 ≤ D.L) {f : ℝ → ℂ} (hf : StronglyMeasurable f) :
    ∃ h : ℝ → ℂ, Measurable h ∧ ∀ x, 0 < x → D.E f x = h x := by
  choose g hg hgeq using fun (I : Idx) (j : ℕ) =>
    D.block_rep hd hL (D.X I) (Nat.one_le_two_pow (n := j)) hf
  choose k hk hkeq using fun (I : Idx) (j : ℕ) =>
    D.localErr_rep (hg I j) (hgeq I j) (D.X_nonneg hL I)
  obtain ⟨P, hP, hPeq⟩ := D.pieceSum_rep (F := fun I y => ∑' j, D.localErr (D.block (D.X I) (2 ^ j) f) I y)
    (F' := fun I y => ∑' j, k I j y) (fun I => Measurable.tsum fun j => hk I j)
    (fun I x hx => tsum_congr fun j => hkeq I j x hx)
  refine ⟨fun x => if x = 1 then ∑' j, D.block 1 (2 ^ j) f 1 else P x,
    Measurable.ite (measurableSet_singleton (1 : ℝ)) measurable_const hP, fun x hx => ?_⟩
  unfold E
  dsimp only
  split_ifs
  · rfl
  · exact hPeq x hx

theorem E_rep (hd : 3 ≤ D.d) (hL : 1 ≤ D.L) {f : ℝ → ℂ}
    (hfm : AEStronglyMeasurable f (volume.restrict (Ioi 0))) :
    ∃ h : ℝ → ℂ, Measurable h ∧ ∀ x, 0 < x → D.E f x = h x := by
  rw [D.E_congr hfm.ae_eq_mk]
  exact D.E_rep_sm hd hL hfm.stronglyMeasurable_mk

theorem U_rep (hd : 3 ≤ D.d) (hL : 1 ≤ D.L) {f : ℝ → ℂ}
    (hfm : AEStronglyMeasurable f (volume.restrict (Ioi 0))) :
    ∃ h : ℝ → ℂ, Measurable h ∧ ∀ x, 0 < x → D.U f x = h x := by
  obtain ⟨hE, hEm, hEeq⟩ := D.E_rep hd hL hfm
  have hR := Rt_sm hd hL D.e D.w hfm.stronglyMeasurable_mk
  refine ⟨fun x => if x < (D.L : ℝ) then -Rt D.d D.L D.e D.w (hfm.mk f) x
    else ∑' m : ℕ, D.b m * hE (m * x), ?_, fun x hx => ?_⟩
  · exact Measurable.ite (measurableSet_lt measurable_id measurable_const) hR.measurable.neg
      (Measurable.tsum fun m => measurable_const.mul (hEm.comp (measurable_const.mul measurable_id)))
  · unfold U
    dsimp only
    split_ifs
    · unfold R
      rw [recR_congr hfm.ae_eq_mk, R_eq_Rt hx]
    · refine tsum_congr fun m => ?_
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · simp
      · rw [hEeq _ (mul_pos (by exact_mod_cast hm) hx)]

end Data

end Selberg.Interpolation
