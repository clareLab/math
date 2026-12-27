module

public import SelbergOrthogonality.GapTwo.Operators
public import SelbergOrthogonality.GapTwo.SecondDifference
public import SelbergOrthogonality.GapTwo.FXMellin
public import SelbergOrthogonality.GapTwo.XTsum
public import SelbergOrthogonality.GapTwo.ErrBound
public import SelbergOrthogonality.GapTwo.RemovePole
public import SelbergOrthogonality.GapTwo.StandardTwist
public import SelbergOrthogonality.GapTwo.StdOffSpec

@[expose] public section

noncomputable section
open Real Complex Filter
open scoped ComplexConjugate Topology

namespace Selberg.GapTwo

def Hhalf : Set ℂ := {s | 1 / 2 < s.re}

def TwEven (a : Coeff) (f g : Phase) : Prop :=
  ∃ (n : ℕ) (W : Fin n → ℂ → ℂ) (μ : Fin n → ℝ) (G : ℂ → ℂ) (R : ℝ),
    (∀ i, 0 ≤ μ i) ∧ (∀ i, DifferentiableOn ℂ (W i) Hhalf) ∧ DifferentiableOn ℂ G Hhalf ∧
      ∀ s : ℂ, R < s.re → twist a f.eval s = ∑ i, W i s * twist a g.eval (s + μ i) + G s

def TransformHyp (a : Coeff) (d q : ℝ) : Prop :=
  ∀ f : Phase, f.Good d → ∃ (J : ℕ) (η : Fin (J + 1) → ℝ) (W : Fin (J + 1) → ℂ → ℂ) (G : ℂ → ℂ)
    (R : ℝ), η 0 = 0 ∧ (∀ j, 0 ≤ η j) ∧ (∀ j, DifferentiableOn ℂ (W j) {s | 0 < s.re}) ∧
      (∀ s : ℂ, 0 < s.re → W 0 s ≠ 0) ∧ DifferentiableOn ℂ G {s | 0 < s.re} ∧
      ∀ s : ℂ, R < s.re → twist a f.eval s =
        ∑ j, W j s * conj (twist a (Phase.T d q f).eval (conj (f.sStar d s + η j))) + G s

variable {a : Coeff} {d q : ℝ}

theorem diffOn_shift {F : ℂ → ℂ} {S : Set ℂ} (hF : DifferentiableOn ℂ F S) {c : ℂ} {U : Set ℂ}
    (hU : ∀ s ∈ U, s + c ∈ S) : DifferentiableOn ℂ (fun s => F (s + c)) U :=
  hF.comp (differentiableOn_id.add_const c) hU

theorem diffOn_conj {F : ℂ → ℂ} {S U : Set ℂ} (hS : IsOpen S) (hF : DifferentiableOn ℂ F S)
    {φ : ℂ → ℂ} (hφ : DifferentiableOn ℂ φ U) (hU : ∀ s ∈ U, conj (φ s) ∈ S) :
    DifferentiableOn ℂ (fun s => conj (F (conj (φ s)))) U := by
  intro s hs
  have h1 : DifferentiableAt ℂ (conj ∘ F ∘ conj) (φ s) :=
    differentiableAt_conj_conj_iff.2 (hF.differentiableAt (hS.mem_nhds (hU s hs)))
  exact (h1.comp_differentiableWithinAt s (hφ s hs) :)

theorem isOpen_re_gt (c : ℝ) : IsOpen {s : ℂ | c < s.re} :=
  isOpen_lt continuous_const Complex.continuous_re

theorem sStar_conj (f : Phase) (d : ℝ) (z : ℂ) : f.sStar d (conj z) = conj (f.sStar d z) := by
  unfold Phase.sStar
  simp [map_div₀, map_ofNat]

theorem sStar_re (f : Phase) (d : ℝ) (z : ℂ) :
    (f.sStar d z).re = (z.re + d * f.lexp / 2 - 1) / (d * f.lexp - 1) := by
  unfold Phase.sStar
  have : ((d : ℂ) * f.lexp / 2 - 1) = ((d * f.lexp / 2 - 1 : ℝ) : ℂ) := by push_cast; ring
  rw [show (z + d * f.lexp / 2 - 1) = z + ((d * f.lexp / 2 - 1 : ℝ) : ℂ) by push_cast; ring,
    show ((d : ℂ) * f.lexp - 1) = ((d * f.lexp - 1 : ℝ) : ℂ) by push_cast; ring,
    Complex.div_ofReal_re]
  simp
  ring

theorem sStar_half {f : Phase} (hdk : 1 < d * f.lexp) {z : ℂ} (hz : 1 / 2 < z.re) :
    1 / 2 < (f.sStar d z).re := by
  rw [sStar_re, lt_div_iff₀ (by linarith)]
  nlinarith

theorem sStar_sStar {h s : Phase} (hdk : 1 < d * h.lexp)
    (hs : s.lexp = h.lexp / (d * h.lexp - 1)) (z : ℂ) (c : ℝ) :
    s.sStar d (h.sStar d z + c) = z + c * (d * h.lexp - 1) := by
  unfold Phase.sStar
  rw [hs]
  have h1 : (d : ℂ) * h.lexp - 1 ≠ 0 := by
    rw [show (d : ℂ) * h.lexp - 1 = ((d * h.lexp - 1 : ℝ) : ℂ) by push_cast; ring]
    exact_mod_cast (by linarith : d * h.lexp - 1 ≠ 0)
  have h2 : (d : ℂ) * ((h.lexp / (d * h.lexp - 1) : ℝ) : ℂ) - 1 = 1 / (d * h.lexp - 1) := by
    push_cast
    field_simp
    ring
  rw [h2]
  push_cast
  field_simp
  ring

theorem TwEven.refl (f : Phase) : TwEven a f f :=
  ⟨1, fun _ _ => 1, fun _ => 0, fun _ => 0, 0, fun _ => le_rfl, fun _ => differentiableOn_const _,
    differentiableOn_const _, fun s _ => by simp⟩

theorem TwEven.S {f g : Phase} (h : TwEven a f g) (m : ℤ) : TwEven a f (g.S m) := by
  obtain ⟨n, W, μ, G, R, h1, h2, h3, h4⟩ := h
  exact ⟨n, W, μ, G, R, h1, h2, h3, fun s hs => by rw [twist_S]; exact h4 s hs⟩

theorem TwEven.trans {f g h : Phase} (h₁ : TwEven a f g) (h₂ : TwEven a g h) : TwEven a f h := by
  obtain ⟨n, W, μ, G, R, hμ, hW, hG, he⟩ := h₁
  obtain ⟨m, W', μ', G', R', hμ', hW', hG', he'⟩ := h₂
  let e := (finProdFinEquiv (m := n) (n := m)).symm
  refine ⟨n * m, fun r s => W (e r).1 s * W' (e r).2 (s + μ (e r).1),
    fun r => μ (e r).1 + μ' (e r).2, fun s => G s + ∑ i, W i s * G' (s + μ i), max R R',
    fun r => add_nonneg (hμ _) (hμ' _), fun r => ?_, ?_, fun s hs => ?_⟩
  · refine (hW _).mul (diffOn_shift (hW' _) fun s hs => ?_)
    show 1 / 2 < (s + (μ (e r).1 : ℂ)).re
    simp only [Complex.add_re, Complex.ofReal_re]
    have : (1:ℝ) / 2 < s.re := hs
    linarith [hμ (e r).1]
  · refine hG.add (DifferentiableOn.fun_sum fun i _ => (hW i).mul (diffOn_shift hG' fun s hs => ?_))
    show 1 / 2 < (s + (μ i : ℂ)).re
    simp only [Complex.add_re, Complex.ofReal_re]
    have : (1:ℝ) / 2 < s.re := hs
    linarith [hμ i]
  · rw [he s (lt_of_le_of_lt (le_max_left _ _) hs)]
    have hinner : ∀ i, twist a g.eval (s + μ i) =
        ∑ k, W' k (s + μ i) * twist a h.eval (s + μ i + μ' k) + G' (s + μ i) := fun i =>
      he' _ (by
        simp only [Complex.add_re, Complex.ofReal_re]
        linarith [le_max_right R R', hμ i])
    simp only [hinner, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    rw [← Equiv.sum_comp e.symm]
    simp only [Equiv.symm_symm, Equiv.symm_apply_apply, Fintype.sum_prod_type, e]
    push_cast
    simp only [add_assoc, mul_assoc]
    ring

theorem TwEven.X (hd1 : 1 < d) (hd2 : d < 2) (hq : 0 < q) (Htr : TransformHyp a d q) {h : Phase}
    (hh : Ok d h) (n : ℤ) : TwEven a h (Op.act d q (Op.Kind.X n) h) := by
  obtain ⟨hg, hl1⟩ := hh
  have hdk : 1 < d * h.lexp := hg.2.1
  have hk0 : 0 < d * h.lexp - 1 := by linarith
  set g := Phase.T d q h with hgdef
  have hgg : g.Good d := T_good hd1 hq hg
  have hgl : g.lexp = h.lexp / (d * h.lexp - 1) := T_lexp hd1 hq hg
  have hg1 : 1 < g.lexp := by rw [hgl]; exact lexpT_gt_one hd1 hd2 hl1 hdk
  obtain ⟨hsg, hsl, -⟩ := agree_good hgg ((T_pos hd1 hq hg).S n) hg1 (Agree.S_one n).symm
  set s0 := g.S n with hs0
  have hs0l : s0.lexp = h.lexp / (d * h.lexp - 1) := by rw [hsl, hgl]
  obtain ⟨J, η, W, G, R, -, hη, hW, -, hG, he⟩ := Htr h hg
  obtain ⟨J', η', W', G', R', -, hη', hW', -, hG', he'⟩ := Htr s0 hsg
  let e := (finProdFinEquiv (m := J + 1) (n := J' + 1)).symm
  have hHsub : Hhalf ⊆ {s : ℂ | 0 < s.re} := fun s hs => by
    have : (1:ℝ) / 2 < s.re := hs
    show 0 < s.re
    linarith
  have hφ : ∀ j : Fin (J + 1), DifferentiableOn ℂ (fun σ => h.sStar d σ + η j) Hhalf := by
    intro j
    unfold Phase.sStar
    fun_prop
  have hφmem : ∀ j : Fin (J + 1), ∀ σ ∈ Hhalf, conj (h.sStar d σ + η j) ∈ {s : ℂ | 0 < s.re} := by
    intro j σ hσ
    show 0 < (conj (h.sStar d σ + η j)).re
    rw [Complex.conj_re, Complex.add_re, Complex.ofReal_re]
    have := sStar_half (d := d) hdk (z := σ) hσ
    linarith [hη j]
  set R0 := R' * (d * h.lexp - 1) - d * h.lexp / 2 + 1 with hR0
  refine ⟨(J + 1) * (J' + 1), fun r σ => W (e r).1 σ * conj (W' (e r).2 (conj (h.sStar d σ + η (e r).1))),
    fun r => η (e r).1 * (d * h.lexp - 1) + η' (e r).2,
    fun σ => G σ + ∑ j, W j σ * conj (G' (conj (h.sStar d σ + η j))), max R R0,
    fun r => add_nonneg (mul_nonneg (hη _) hk0.le) (hη' _), fun r => ?_, ?_, fun σ hσ => ?_⟩
  · exact ((hW _).mono hHsub).mul (diffOn_conj (isOpen_re_gt 0) (hW' _) (hφ _) (hφmem _))
  · exact (hG.mono hHsub).add (DifferentiableOn.fun_sum fun j _ => ((hW j).mono hHsub).mul
      (diffOn_conj (isOpen_re_gt 0) hG' (hφ j) (hφmem j)))
  · rw [he σ (lt_of_le_of_lt (le_max_left _ _) hσ)]
    have hTg : twist a (Phase.T d q h).eval = twist a s0.eval := (twist_S a g n).symm
    have hinner : ∀ j : Fin (J + 1), conj (twist a (Phase.T d q h).eval (conj (h.sStar d σ + η j))) =
        ∑ k, conj (W' k (conj (h.sStar d σ + η j))) *
          twist a (Op.act d q (Op.Kind.X n) h).eval (σ + ((η j * (d * h.lexp - 1) + η' k : ℝ) : ℂ)) +
        conj (G' (conj (h.sStar d σ + η j))) := by
      intro j
      rw [hTg, he' _ (by
        rw [Complex.conj_re, Complex.add_re, Complex.ofReal_re, sStar_re]
        have h1 : R' < (σ.re + d * h.lexp / 2 - 1) / (d * h.lexp - 1) := by
          rw [lt_div_iff₀ hk0]
          have : R0 < σ.re := lt_of_le_of_lt (le_max_right _ _) hσ
          nlinarith
        linarith [hη j])]
      rw [map_add, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      have harg : conj (s0.sStar d (conj (h.sStar d σ + (η j : ℂ))) + (η' k : ℂ)) =
          σ + ((η j * (d * h.lexp - 1) + η' k : ℝ) : ℂ) := by
        rw [sStar_conj, map_add, Complex.conj_conj, Complex.conj_ofReal, sStar_sStar hdk hs0l]
        push_cast
        ring
      rw [map_mul, Complex.conj_conj, harg]
      rfl
    simp only [hinner, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    rw [← Equiv.sum_comp e.symm]
    simp only [Equiv.symm_symm, Equiv.symm_apply_apply, Fintype.sum_prod_type, e]
    simp only [mul_assoc]
    ring

theorem TwEven.word (hd1 : 1 < d) (hd2 : d < 2) (hq : 0 < q) (Htr : TransformHyp a d q) (lo : ℝ) :
    ∀ (w : List Op.Kind) (h : Phase), Clean d q lo w h → TwEven a h (runW d q w h)
  | [], h, _ => TwEven.refl h
  | Op.Kind.S r :: w, h, hc => by
    have := TwEven.word hd1 hd2 hq Htr lo w (h.S r) hc
    exact ((TwEven.refl h).S r).trans this
  | Op.Kind.X n :: w, h, ⟨hok, _, hc⟩ =>
    (TwEven.X hd1 hd2 hq Htr hok n).trans (TwEven.word hd1 hd2 hq Htr lo w _ hc)

theorem extend_eq {F Φ : ℂ → ℂ} {c : ℝ} (hc : c < 1) (hF : DifferentiableOn ℂ F {s | 1 < s.re})
    (hΦ : DifferentiableOn ℂ Φ {s | c < s.re}) {R : ℝ} (heq : ∀ s : ℂ, R < s.re → F s = Φ s) :
    ∀ s : ℂ, 1 < s.re → Φ s = F s := by
  have hU : IsOpen {s : ℂ | 1 < s.re} := isOpen_re_gt 1
  have hΦ' : DifferentiableOn ℂ Φ {s | 1 < s.re} := hΦ.mono fun s hs => by
    have : 1 < s.re := hs
    show c < s.re
    linarith
  set z₀ : ℂ := ((max R 1 + 1 : ℝ) : ℂ)
  have hz₀ : z₀ ∈ {s : ℂ | 1 < s.re} := by
    show 1 < (((max R 1 + 1 : ℝ)) : ℂ).re
    rw [Complex.ofReal_re]
    linarith [le_max_right R 1]
  have hev : F =ᶠ[𝓝 z₀] Φ := by
    filter_upwards [(isOpen_re_gt R).mem_nhds (show R < z₀.re by
      rw [Complex.ofReal_re]; linarith [le_max_left R 1])] with s hs
    exact heq s hs
  have := (hF.analyticOnNhd hU).eqOn_of_preconnected_of_eventuallyEq (hΦ'.analyticOnNhd hU)
    (convex_halfSpace_re_gt 1).isPreconnected hz₀ hev
  exact fun s hs => (this hs).symm

theorem no_entire_core {A : Archimedean} (hd1 : 1 < A.degree) (hd2 : A.degree < 2)
    (hq : 0 < qPar A) (hcond : 0 < cond A)
    (Htr : TransformHyp a A.degree (qPar A))
    (Hhol : ∀ f : ℝ → ℝ, DifferentiableOn ℂ (twist a f) {s | 1 < s.re})
    (Hoff : ∀ f : Phase, (∀ e ∈ f.support, 0 < e ∧ e ≤ 1 / A.degree) → 0 < f (1 / A.degree) →
      ¬ Spec a A (f (1 / A.degree)) → ∃ G : ℂ → ℂ, DifferentiableOn ℂ G {s | 0 < s.re} ∧
        ∀ s : ℂ, 1 < s.re → G s = twist a f.eval s)
    (Hpole : ∀ α : ℝ, 0 < α → Spec a A α → ∀ δ : ℝ, 0 < δ → ¬ ∃ G : ℂ → ℂ,
      DifferentiableOn ℂ G {s | (A.degree + 1) / (2 * A.degree) - δ < s.re} ∧
        ∀ s : ℂ, 1 < s.re → G s = twist a (stdPhase A.degree α).eval s)
    {α : ℝ} (hα : 0 < α) (hs : Spec a A α) : False := by
  set d := A.degree with hdd
  set q := qPar A with hqq
  have hd0 : 0 < d := by linarith
  set s0 := (d + 1) / (2 * d) with hs0
  have hs0a : s0 = 1 / 2 + 1 / (2 * d) := by rw [hs0]; field_simp
  have hs0b : s0 < 1 := by
    rw [hs0, div_lt_one (by positivity)]
    linarith
  obtain ⟨k, hk0, hk1, hC1, hC2⟩ := chain hd1 hd2 hq hα
  have contra : ∀ {δ : ℝ}, 0 < δ → ∀ {Φ : ℂ → ℂ}, DifferentiableOn ℂ Φ {s | s0 - δ < s.re} →
      ∀ {R : ℝ}, (∀ s : ℂ, R < s.re → twist a (stdPhase d α).eval s = Φ s) → False := by
    intro δ hδ Φ hΦ R heq
    have hδ' : 0 < min δ (1 / (2 * d)) := lt_min hδ (by positivity)
    apply Hpole α hα hs (min δ (1 / (2 * d))) hδ'
    refine ⟨Φ, hΦ.mono fun s hs => ?_, extend_eq (c := s0 - min δ (1 / (2 * d))) (by
      linarith [min_le_right δ (1 / (2 * d)), hδ']) (Hhol _) (hΦ.mono fun s hs => ?_) heq⟩
    · show s0 - δ < s.re
      have : s0 - min δ (1 / (2 * d)) < s.re := hs
      linarith [min_le_left δ (1 / (2 * d))]
    · show s0 - δ < s.re
      have : s0 - min δ (1 / (2 * d)) < s.re := hs
      linarith [min_le_left δ (1 / (2 * d))]
  rcases hk0.lt_or_eq with hlt | heq
  · obtain ⟨w, hc, hok, hlexp, -, -⟩ := hC1 hlt
    set f := runW d q w (stdPhase d α) with hf
    obtain ⟨n, W, μ, G, R, hμ, hW, hG, he⟩ := TwEven.word hd1 hd2 hq Htr (eseq d k) w _ hc
    obtain ⟨J, η, Wf, Gf, Rf, -, hη, hWf, -, hGf, hef⟩ := Htr f hok.1
    have hdk : 1 < d * f.lexp := hok.1.2.1
    have hk0' : 0 < d * f.lexp - 1 := by linarith
    have hde : d * f.lexp / 2 < s0 := by
      rw [hlexp]
      have h1 : d * eseq d k - 1 < 1 / d := hk1
      rw [hs0a]
      have : d * eseq d k < 1 + 1 / d := by linarith
      have : 1 / d = 2 * (1 / (2 * d)) := by field_simp
      linarith
    set δ := min (1 / (2 * d)) (s0 - d * f.lexp / 2) with hδ
    have hδ0 : 0 < δ := lt_min (by positivity) (by linarith)
    have hUhalf : ∀ s : ℂ, s0 - δ < s.re → 1 / 2 < s.re := fun s hs => by
      have : δ ≤ 1 / (2 * d) := min_le_left _ _
      linarith
    have hUde : ∀ s : ℂ, s0 - δ < s.re → d * f.lexp / 2 < s.re := fun s hs => by
      have : δ ≤ s0 - d * f.lexp / 2 := min_le_right _ _
      linarith
    refine contra hδ0 (Φ := fun s => ∑ i, W i s * (∑ j, Wf j (s + μ i) *
      conj (twist a (Phase.T d q f).eval (conj (f.sStar d (s + μ i) + η j))) + Gf (s + μ i)) + G s)
      ?_ (R := max R (Rf + 1)) ?_
    · refine DifferentiableOn.add (DifferentiableOn.fun_sum fun i _ => ?_) (hG.mono fun s hs => hUhalf s hs)
      refine ((hW i).mono fun s hs => hUhalf s hs).mul (DifferentiableOn.add
        (DifferentiableOn.fun_sum fun j _ => ?_) ?_)
      · refine (diffOn_shift (hWf j) fun s hs => ?_).mul (diffOn_conj (isOpen_re_gt 1) (Hhol _)
          (φ := fun s => f.sStar d (s + μ i) + η j) (by unfold Phase.sStar; fun_prop) fun s hs => ?_)
        · show 0 < (s + (μ i : ℂ)).re
          simp only [Complex.add_re, Complex.ofReal_re]
          linarith [hUhalf s hs, hμ i]
        · show 1 < (conj (f.sStar d (s + μ i) + η j)).re
          rw [Complex.conj_re, Complex.add_re, Complex.ofReal_re, sStar_re, Complex.add_re,
            Complex.ofReal_re]
          have h1 : 1 < (s.re + μ i + d * f.lexp / 2 - 1) / (d * f.lexp - 1) := by
            rw [lt_div_iff₀ hk0']
            linarith [hUde s hs, hμ i]
          linarith [hη j]
      · exact diffOn_shift hGf fun s hs => by
          show 0 < (s + (μ i : ℂ)).re
          simp only [Complex.add_re, Complex.ofReal_re]
          linarith [hUhalf s hs, hμ i]
    · intro s hs
      rw [he s (lt_of_le_of_lt (le_max_left _ _) hs)]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hef _ (by
        simp only [Complex.add_re, Complex.ofReal_re]
        linarith [le_max_right R (Rf + 1), hμ i])]
  · obtain ⟨F, A', B', hB, hF⟩ := hC2 heq.symm
    have hspec : ∀ n : ℤ, 0 < A' + B' * n → Spec a A (A' + B' * n) := by
      intro n hn
      by_contra hns
      obtain ⟨hc, hpos, hz, hcoef⟩ := hF n
      set fn := runW d q (F n) (stdPhase d α)
      have hsupp : ∀ e ∈ fn.support, 0 < e ∧ e ≤ 1 / d := fun e he => ⟨hpos e he, by
        by_contra hcon
        push Not at hcon
        exact (Finsupp.mem_support_iff.1 he) (hz e hcon)⟩
      rw [← hcoef] at hn hns
      obtain ⟨Gn, hGn, hGeq⟩ := Hoff fn hsupp hn hns
      obtain ⟨m, W, μ, G, R, hμ, hW, hG, he⟩ := TwEven.word hd1 hd2 hq Htr (eseq d k) (F n) _ hc
      have hUhalf : ∀ s : ℂ, s0 - 1 / (2 * d) < s.re → 1 / 2 < s.re := fun s hs => by linarith
      refine contra (δ := 1 / (2 * d)) (by positivity)
        (Φ := fun s => ∑ i, W i s * Gn (s + μ i) + G s) ?_ (R := max R 1) ?_
      · refine DifferentiableOn.add (DifferentiableOn.fun_sum fun i _ => ?_)
          (hG.mono fun s hs => hUhalf s hs)
        refine ((hW i).mono fun s hs => hUhalf s hs).mul (diffOn_shift hGn fun s hs => ?_)
        show 0 < (s + (μ i : ℂ)).re
        simp only [Complex.add_re, Complex.ofReal_re]
        linarith [hUhalf s hs, hμ i]
      · intro s hs
        rw [he s (lt_of_le_of_lt (le_max_left _ _) hs)]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hGeq _ (by
          simp only [Complex.add_re, Complex.ofReal_re]
          linarith [le_max_right R 1, hμ i])]
    set c := cond A * d ^ (-d) with hc
    have hcpos : 0 < c := mul_pos hcond (rpow_pos_of_pos hd0 _)
    set σ : ℤ := if 0 < B' then 1 else -1 with hσ
    have hσB : (σ : ℝ) * B' = |B'| := by
      rw [hσ]
      split_ifs with h
      · simp [abs_of_pos h]
      · push Not at h
        have : B' < 0 := lt_of_le_of_ne h hB
        simp [abs_of_neg this]
    have hBpos : 0 < |B'| := abs_pos.2 hB
    refine no_power_seq hd1 hd2 hcpos hBpos (a₀ := A') ?_
    have hlarge : ∀ᶠ m : ℕ in atTop, 0 < A' + |B'| * m := by
      have : Tendsto (fun m : ℕ => A' + |B'| * (m : ℝ)) atTop atTop :=
        tendsto_atTop_add_const_left _ _ (tendsto_natCast_atTop_atTop.const_mul_atTop hBpos)
      exact this.eventually (eventually_gt_atTop 0)
    filter_upwards [hlarge] with m hm
    have hval : A' + B' * ((σ * m : ℤ) : ℝ) = A' + |B'| * m := by
      push_cast
      rw [← hσB]
      ring
    have := hspec (σ * m) (by rw [hval]; exact hm)
    rw [hval] at this
    obtain ⟨N, hN, -⟩ := this
    exact ⟨N, by rw [hN, nAlpha]⟩

def TransformThm : Prop :=
  ∀ {a : Coeff} {A : Archimedean} {g : ℂ → ℂ}, Continuation a A 0 g → a 1 = 1 → theta A = 0 →
    1 < A.degree → A.degree < 2 → TransformHyp a A.degree (qPar A)

theorem exp_logB_qPar (A : Archimedean) (hd : 0 < A.degree) : Real.exp (-logB A) = qPar A := by
  have hb : 0 < beta A := Finset.prod_pos fun j _ => Real.rpow_pos_of_pos (A.hw j) _
  have hQ := A.hQ
  rw [Real.exp_neg, ← log_bpow A hd, Real.exp_log (by positivity), inv_div]
  unfold qPar cond beta
  rw [Real.mul_rpow (by positivity : 0 ≤ 2 * π) hd.le, Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
  field_simp

theorem Eu_star {A : Archimedean} {f : Phase} (hd : 1 < A.degree) (hf : f.Good A.degree)
    (hθ : theta A = 0) (ℓ : ℕ) (u : ℂ) :
    -Eu A.degree 0 f (wl A 0 ℓ) u = f.sStar A.degree (f.lexp * u) +
      ((ℓ : ℝ) * (f.lexp / (A.degree * f.lexp - 1)) : ℝ) := by
  have hd0 : (A.degree : ℂ) ≠ 0 := by exact_mod_cast (by linarith : A.degree ≠ 0)
  have hk : ((A.degree : ℂ) * f.lexp - 1) ≠ 0 := by
    exact_mod_cast (by linarith [hf.2.1] : A.degree * f.lexp - 1 ≠ 0)
  unfold Eu wl alphaL Dex Phase.sStar
  rw [hθ]
  push_cast
  field_simp
  ring

theorem conj_twist_term {a : Coeff} (f : Phase) (z : ℂ) {n : ℕ} (hn : n ≠ 0) :
    conj (LSeries.term (fun n => a n * cexp (-(2 * π * I) * (f.eval n : ℂ))) (conj z) n) =
      conj (a n) * cexp (2 * π * I * f.eval n) * (n : ℂ) ^ (-z) := by
  rw [LSeries.term_of_ne_zero hn, map_div₀, map_mul, ← Complex.exp_conj]
  have hn' : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have h := ofReal_cpow_conj hn' (conj z)
  simp only [Complex.conj_conj, Complex.ofReal_natCast] at h
  rw [← h, Complex.cpow_neg]
  simp [div_eq_mul_inv, map_ofNat]

theorem Setup.errsum {a : Coeff} {A : Archimedean} {g : ℂ → ℂ} {f : Phase} {c : ℝ}
    {cp cm : Fin 2 → ℂ} {δ C : ℝ} (h : Continuation a A 0 g) (S : Setup A f c 0 cp cm δ C)
    (P : Fin 2 → UPhase)
    (hb : ∀ {m M : ℝ}, 0 < m → ∃ n0 : ℕ, ∃ B β : ℝ, β < -1 ∧ ∀ n : ℕ, n0 ≤ n → ∀ u : ℂ,
      ‖u‖ ≤ M → m ≤ u.re → ‖Err A cp cm f c 0 P n u‖ ≤ B * (n : ℝ) ^ β) :
    (∀ u : ℂ, 0 < u.re → Summable (fun n : ℕ => conj (a n) * Err A cp cm f c 0 P n u)) ∧
    DifferentiableOn ℂ (fun u => ∑' n : ℕ, conj (a n) * Err A cp cm f c 0 P n u) {u | 0 < u.re} := by
  have hp : ∀ u : ℂ, 0 < u.re → ∃ v : ℕ → ℝ, Summable v ∧ ∀ n w, ‖w‖ ≤ ‖u‖ + 1 → u.re / 2 ≤ w.re →
      ‖conj (a n) * Err A cp cm f c 0 P n w‖ ≤ v n := fun u hu =>
    S.errsum_patch h P (show 0 < u.re / 2 by linarith) (hb (by linarith))
  refine ⟨fun u hu => ?_, fun u hu => ?_⟩
  · obtain ⟨v, hv, hbound⟩ := hp u hu
    exact Summable.of_norm_bounded hv fun n => hbound n u (by linarith) (by linarith)
  · have hu0 : 0 < u.re := hu
    obtain ⟨v, hv, hbound⟩ := hp u hu0
    let V : Set ℂ := {w | u.re / 2 < w.re} ∩ {w | ‖w‖ < ‖u‖ + 1}
    have hVo : IsOpen V := (isOpen_re_gt _).inter (isOpen_lt continuous_norm continuous_const)
    have huV : u ∈ V := ⟨by change u.re / 2 < u.re; linarith, by change ‖u‖ < ‖u‖ + 1; linarith⟩
    have hd : DifferentiableOn ℂ (fun w => ∑' n : ℕ, conj (a n) * Err A cp cm f c 0 P n w) V :=
      Complex.differentiableOn_tsum_of_summable_norm hv (fun n => ?_) hVo fun n w hw =>
        hbound n w hw.2.le hw.1.le
    · exact (hd.differentiableAt (hVo.mem_nhds huV)).differentiableWithinAt
    · rcases eq_or_ne n 0 with rfl | hn
      · simp only [ArithmeticFunction.map_zero, map_zero, zero_mul]
        exact differentiableOn_const _
      · exact ((S.Err_holo P hn).const_mul _).mono fun w hw => by change 0 < w.re; have hw1 : u.re / 2 < w.re := hw.1; linarith

theorem transform_proof : TransformThm := by
  classical
  intro a A g h ha hθ hd1 hd2 f hf
  have hd : 0 < A.degree := by linarith
  have hk : 0 < f.lexp := hf.lexp_pos
  have hk' : 0 < A.degree * f.lexp - 1 := by linarith [hf.2.1]
  obtain ⟨cp, cm, δ, C, hc0, _, hδ, hH⟩ := hfac_expand A hd1 hd2
  let c := -min (min f.lowexp δ) ((1 - A.degree / 2) / A.degree) / 2
  have hlow := hf.lowexp_pos
  have hmin : 0 < min (min f.lowexp δ) ((1 - A.degree / 2) / A.degree) :=
    lt_min (lt_min hlow hδ) (div_pos (by linarith) hd)
  have hc : -f.lowexp < c := by dsimp [c]; linarith [min_le_left (min f.lowexp δ) ((1 - A.degree / 2) / A.degree), min_le_left f.lowexp δ]
  have hc' : c < 0 := by dsimp [c]; linarith
  have hcδ : -δ ≤ 0 + c := by dsimp [c]; linarith [min_le_left (min f.lowexp δ) ((1 - A.degree / 2) / A.degree), min_le_right f.lowexp δ]
  have hc3 : A.degree * (1 / 2 - (0 + c)) - 2 < -1 := by
    have h1 : min (min f.lowexp δ) ((1 - A.degree / 2) / A.degree) ≤ (1 - A.degree / 2) / A.degree := min_le_right _ _
    have h2 := mul_le_mul_of_nonneg_left h1 hd.le
    have h3 : A.degree * ((1 - A.degree / 2) / A.degree) = 1 - A.degree / 2 := by field_simp
    rw [h3] at h2
    dsimp [c]
    nlinarith
  have hα : 0 < (A.degree + 1) / 2 - 1 - A.degree * (0 + c) := by nlinarith
  let S : Setup A f c 0 cp cm δ C := ⟨hd1, hd2, hf, hc, hc', le_rfl, by linarith, hα, hH, hcδ, hc3⟩
  let K := ((A.degree + 1) / 2 - A.degree * 0) / A.degree * Dex A.degree f + 2
  have hD : 0 < Dex A.degree f := by linarith [Dex_sub_one_pos hf]
  have hK : 0 < K := by dsimp [K]; simp only [mul_zero, sub_zero]; positivity
  choose P hPN hP0 hP using fun ℓ : Fin 2 => MT_expand hd1 hf (logB A) 0 (wl A 0 ℓ) hK
  have hb : ∀ {m M : ℝ}, 0 < m → ∃ n0 : ℕ, ∃ B β : ℝ, β < -1 ∧ ∀ n : ℕ, n0 ≤ n → ∀ u : ℂ,
      ‖u‖ ≤ M → m ≤ u.re → ‖Err A cp cm f c 0 P n u‖ ≤ B * (n : ℝ) ^ β := by
    intro m M hm
    exact S.Err_patch P (K := K) le_rfl hP hm (by positivity)
  obtain ⟨hEs, hEd⟩ := S.errsum h P hb
  obtain ⟨E, hE, hEm⟩ := fx_xmellin h hf 0
  obtain ⟨R, hR⟩ := xm_tsum h ha hd1 hf hc hc' (le_refl (0:ℝ)) (by linarith : 0 + c < 0) hα cp cm hH hcδ hc3
  let L : Finset ℝ := insert 0 ((P 0).support ∪ (P 1).support)
  have hL : ∀ ℓ : Fin 2, (P ℓ).support ⊆ L := by
    intro ℓ e he
    fin_cases ℓ
    · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ he)
    · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ he)
  have hL0 : (0:ℝ) ∈ L := Finset.mem_insert_self _ _
  have hLneg : ∀ e ∈ L, e ≤ 0 := by
    intro e he
    simp only [L, Finset.mem_insert, Finset.mem_union] at he
    rcases he with rfl | he | he
    · exact le_rfl
    · exact hPN 0 e he
    · exact hPN 1 e he
  let ι := Fin 2 × ↥L
  let i₀ : ι := (0, ⟨0, hL0⟩)
  let η : ι → ℝ := fun i => (i.1 : ℕ) * (f.lexp / (A.degree * f.lexp - 1)) - i.2.val
  let U : ℂ → ℂ := fun s => s / f.lexp
  let W : ι → ℂ → ℂ := fun i s => cp i.1 * KL A 0 * cK A.degree (logB A) f (wl A 0 i.1) (U s) * (P i.1 i.2.val).eval (U s) / (2 * π)
  let G : ℂ → ℂ := fun s => (E (U s) + g 0 / U s + (1 / (2 * π)) * ∑' n : ℕ, conj (a n) * Err A cp cm f c 0 P n (U s)) / Complex.Gamma (U s)
  have hU : Differentiable ℂ U := by unfold U; fun_prop
  have hUr (s : ℂ) : (U s).re = s.re / f.lexp := Complex.div_ofReal_re _ _
  have hUp (s : ℂ) (hs : 0 < s.re) : 0 < (U s).re := by rw [hUr]; positivity
  have hkC : (f.lexp : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hk.ne'
  have hUc (s : ℂ) : (f.lexp : ℂ) * U s = s := by unfold U; field_simp
  have hη0 : η i₀ = 0 := by simp [η, i₀]
  have hη : ∀ i, 0 ≤ η i := fun i => sub_nonneg.2 (le_trans (hLneg _ i.2.property) (by positivity))
  have hW : ∀ i, DifferentiableOn ℂ (W i) {s | 0 < s.re} := by
    intro i
    unfold W cK U
    apply Differentiable.differentiableOn
    fun_prop
  have hW0 : ∀ s : ℂ, 0 < s.re → W i₀ s ≠ 0 := by
    intro s _
    have he : (P 0 0).eval (U s) = 1 := hP0 0 _
    unfold W
    simp only [i₀, he, mul_one]
    unfold cK KL
    have hI : (1 - I : ℂ) ≠ 0 := by intro h; have := congrArg Complex.re h; simp at this
    have hπ : (2 * π : ℂ) ≠ 0 := mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.2 Real.pi_ne_zero)
    apply div_ne_zero _ hπ
    apply mul_ne_zero (mul_ne_zero hc0 ?_) (mul_ne_zero (mul_ne_zero hI (by exact_mod_cast Real.sqrt_ne_zero'.2 Real.pi_pos)) (Complex.exp_ne_zero _))
    exact mul_ne_zero (div_ne_zero hπ (by exact_mod_cast hd.ne')) (Complex.exp_ne_zero _)
  have hG : DifferentiableOn ℂ G {s | 0 < s.re} := by
    intro s hs
    have hu := hUp s hs
    have hu0 : U s ≠ 0 := by intro e; rw [e, Complex.zero_re] at hu; linarith
    have hΓ : DifferentiableAt ℂ Complex.Gamma (U s) := by
      refine Complex.differentiableAt_Gamma _ fun m hm => ?_
      have hr := congrArg Complex.re hm; simp at hr; linarith [Nat.cast_nonneg (α := ℝ) m]
    refine ((?_: DifferentiableAt ℂ G s)).differentiableWithinAt
    unfold G
    have hEs' := (hEd.differentiableAt ((isOpen_re_gt 0).mem_nhds hu)).comp s (hU s)
    exact (((hE.comp hU s).add ((differentiableAt_const _).div (hU s) hu0)).add (hEs'.const_mul _)).div
      (hΓ.comp s (hU s)) (Complex.Gamma_ne_zero_of_re_pos hu)
  let J := Fintype.card ι - 1
  have hcard : Fintype.card ι = J + 1 := by
    have : Nonempty ι := ⟨i₀⟩
    have := Fintype.card_pos_iff.mpr this
    dsimp [J]; omega
  let e₀ := Fintype.equivFinOfCardEq hcard
  let e : Fin (J + 1) ≃ ι := (Equiv.swap 0 (e₀ i₀)).trans e₀.symm
  have he₀ : e 0 = i₀ := by simp [e]
  let R' := max 1 (max (R * f.lexp) (A.degree * f.lexp))
  refine ⟨J, η ∘ e, fun j => W (e j), G, R', by simpa [he₀] using hη0, fun j => hη _,
    fun j => hW _, fun s hs => by simpa [he₀] using hW0 s hs, hG, fun s hs => ?_⟩
  have hs1 : 1 < s.re := lt_of_le_of_lt (le_max_left _ _) hs
  have hs0 : 0 < s.re := by linarith
  have hu := hUp s hs0
  have huR : R < (U s).re := by
    rw [hUr, lt_div_iff₀ hk]
    exact lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hs
  have hsD : A.degree * f.lexp < s.re := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hs
  have hstar : ∀ i : ι, 1 < (conj (f.sStar A.degree s + η i)).re := by
    intro i
    rw [Complex.conj_re, Complex.add_re, Complex.ofReal_re, sStar_re]
    have h0 : 1 < (s.re + A.degree * f.lexp / 2 - 1) / (A.degree * f.lexp - 1) := by
      rw [lt_div_iff₀ hk']; nlinarith [hf.2.1]
    linarith [hη i]
  simp only [Function.comp_apply]
  rw [e.sum_comp (fun i => W i s * conj (twist a (Phase.T A.degree (qPar A) f).eval (conj (f.sStar A.degree s + η i))))]
  let T := Phase.T A.degree (qPar A) f
  let Z : ι → ℂ := fun i => f.sStar A.degree s + η i
  let t : ι → ℕ → ℂ := fun i n => conj (LSeries.term (fun n => a n * cexp (-(2 * π * I) * (T.eval n : ℂ))) (conj (Z i)) n)
  have ht : ∀ i : ι, Summable (t i) := by
    intro i
    have hsum := twist_summable h T.eval (hstar i)
    exact Complex.summable_conj.2 hsum
  have htt : ∀ i : ι, ∑' n, t i n = conj (twist a T.eval (conj (Z i))) := by
    intro i
    rw [twist, LSeries, Complex.conj_tsum]
  have heq : ∀ n : ℕ, conj (a n) * XMn A cp cm f c 0 n (U s) = conj (a n) * Err A cp cm f c 0 P n (U s) +
      (Complex.Gamma (U s) * (2 * π)) * ∑ i : ι, W i s * t i n := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp [t]
    have hn0 : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hpart : ∀ ℓ : Fin 2, UPhase.ev (P ℓ) (U s) n = ∑ e ∈ L, (P ℓ e).eval (U s) * ((n : ℝ) ^ e : ℝ) := by
      intro ℓ
      unfold UPhase.ev Finsupp.sum
      apply Finset.sum_subset (hL ℓ)
      intro e _ he
      simp [Finsupp.notMem_support_iff.1 he]
    have htw : ∀ i : ι, t i n = conj (a n) * cexp (2 * π * I * T.eval n) * (n : ℂ) ^ (-Z i) := fun i => conj_twist_term T (Z i) hn
    have hpow : ∀ i : ι, cexp (Eu A.degree 0 f (wl A 0 i.1) (U s) * Real.log n) * ((n : ℝ) ^ i.2.val : ℝ) = (n : ℂ) ^ (-Z i) := by
      intro i
      have hEu := Eu_star hd1 hf hθ (i.1 : ℕ) (U s)
      rw [hUc] at hEu
      have hZ : -Z i = Eu A.degree 0 f (wl A 0 i.1) (U s) + (i.2.val : ℂ) := by
        unfold Z η
        push_cast at hEu ⊢
        linear_combination hEu
      rw [hZ, Complex.cpow_add _ _ (by exact_mod_cast hn), Complex.cpow_def_of_ne_zero (by exact_mod_cast hn),
        ← Complex.natCast_log, mul_comm ((Real.log (n : ℝ) : ℂ)) (Eu A.degree 0 f (wl A 0 i.1) (U s)), ← Complex.ofReal_natCast,
        ← Complex.ofReal_cpow hn0.le]
    have hpart' : ∀ ℓ : Fin 2, UPhase.ev (P ℓ) (U s) n = ∑ e : ↥L, (P ℓ e.val).eval (U s) * ((n : ℝ) ^ e.val : ℝ) := by
      intro ℓ
      rw [hpart]
      change _ = ∑ e ∈ L.attach, (P ℓ e.val).eval (U s) * ((n : ℝ) ^ e.val : ℝ)
      exact (Finset.sum_attach L (fun e : ℝ => (P ℓ e).eval (U s) * ((n : ℝ) ^ e : ℝ))).symm
    have hmain : conj (a n) * ∑ ℓ : Fin 2, cp ℓ * (KL A 0 * Main A f 0 (P ℓ) ℓ n (U s)) =
        (Complex.Gamma (U s) * (2 * π)) * ∑ i : ι, W i s * t i n := by
      rw [Finset.mul_sum, Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ℓ _ => ?_
      unfold Main
      rw [exp_logB_qPar A hd, hpart']
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [htw, ← hpow (ℓ,j)]
      dsimp [W, T]
      have hπ : (2 * π : ℂ) ≠ 0 := mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.2 Real.pi_ne_zero)
      field_simp
    unfold Err
    rw [← hmain]
    ring
  have hsum : (∑' n, conj (a n) * XMn A cp cm f c 0 n (U s)) =
      (∑' n : ℕ, conj (a n) * Err A cp cm f c 0 P n (U s)) +
      (Complex.Gamma (U s) * (2 * π)) * ∑ i : ι, W i s * conj (twist a T.eval (conj (Z i))) := by
    have hwt : ∀ i : ι, Summable fun n => W i s * t i n := fun i => (ht i).mul_left _
    rw [tsum_congr heq, (hEs _ hu).tsum_add ((summable_sum (s := Finset.univ) (fun i _ => hwt i)).mul_left _),
      tsum_mul_left, Summable.tsum_finsetSum (fun i _ => hwt i)]
    simp_rw [tsum_mul_left, htt]
  have hsU : 1 < 0 + f.lexp * (U s).re := by
    rw [zero_add, hUr, mul_div_cancel₀ _ hk.ne']
    exact hs1
  have hv := hEm (U s) hu hsU
  simp only [Complex.ofReal_zero, zero_add] at hv
  have hvR := hR _ huR
  simp only [Complex.ofReal_zero] at hvR
  rw [hUc, hvR, hsum] at hv
  have hΓ := Complex.Gamma_ne_zero_of_re_pos hu
  have hπ : (2 * π : ℂ) ≠ 0 := mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.2 Real.pi_ne_zero)
  change twist a f.eval s = (∑ i : ι, W i s * conj (twist a T.eval (conj (Z i)))) + G s
  unfold G
  apply (mul_right_cancel₀ hΓ)
  rw [add_mul, div_mul_cancel₀ _ hΓ]
  rw [mul_comm (twist a f.eval s), hv]
  field_simp
  ring

def OffSpecThm : Prop :=
  ∀ {a : Coeff} {A : Archimedean} {g : ℂ → ℂ}, Continuation a A 0 g → a 1 = 1 → theta A = 0 →
    1 < A.degree → A.degree < 2 → ∀ f : Phase, (∀ e ∈ f.support, 0 < e ∧ e ≤ 1 / A.degree) →
      0 < f (1 / A.degree) → ¬ Spec a A (f (1 / A.degree)) → ∃ G : ℂ → ℂ,
        DifferentiableOn ℂ G {s | 0 < s.re} ∧ ∀ s : ℂ, 1 < s.re → G s = twist a f.eval s

def StdPoleThm : Prop :=
  ∀ {a : Coeff} {A : Archimedean} {g : ℂ → ℂ}, Continuation a A 0 g → a 1 = 1 → theta A = 0 →
    1 < A.degree → A.degree < 2 → ∀ α : ℝ, 0 < α → Spec a A α → ∀ δ : ℝ, 0 < δ →
      ¬ ∃ G : ℂ → ℂ, DifferentiableOn ℂ G {s | (A.degree + 1) / (2 * A.degree) - δ < s.re} ∧
        ∀ s : ℂ, 1 < s.re → G s = twist a (stdPhase A.degree α).eval s

theorem cond_pos (A : Archimedean) : 0 < cond A := by
  unfold cond
  have h1 : 0 < ∏ j, A.weight j ^ (2 * A.weight j) :=
    Finset.prod_pos fun j _ => rpow_pos_of_pos (A.hw j) _
  have := A.hQ
  positivity

theorem no_entire_of (Ht : TransformThm) (Ho : OffSpecThm) (Hp : StdPoleThm) {a : Coeff}
    {A : Archimedean} {g : ℂ → ℂ} (h : Continuation a A 0 g) (ha : a 1 = 1)
    (hd1 : 1 < A.degree) (hd2 : A.degree < 2) : False := by
  have hd0 : 0 < A.degree := by linarith
  set τ := -theta A / A.degree with hτ
  set A' := vshiftA A τ with hA'
  set a' := vshiftCoeff a τ with ha'def
  have h' := Continuation.vshift h τ
  have hθ : theta A' = 0 := by
    rw [hA', theta_vshiftA, hτ]
    field_simp
    ring
  have hdeg : A'.degree = A.degree := degree_vshiftA A τ
  have ha' : a' 1 = 1 := by
    show a 1 * ((1 : ℕ) : ℂ) ^ (-(τ * I)) = 1
    simp [ha]
  have hcond : 0 < cond A' := cond_pos A'
  have hq : 0 < qPar A' := by
    unfold qPar
    exact mul_pos hcond (rpow_pos_of_pos (mul_pos (by positivity : (0:ℝ) < 2 * π)
      (hdeg ▸ hd0 : 0 < A'.degree)) (-A'.degree))
  rw [← hdeg] at hd1 hd2
  set c := cond A' * A'.degree ^ (-A'.degree) with hc
  have hcpos : 0 < c := mul_pos hcond (rpow_pos_of_pos (by linarith) _)
  set α := c ^ (-(1 / A'.degree)) with hα
  have hαpos : 0 < α := rpow_pos_of_pos hcpos _
  have hspec : Spec a' A' α := by
    refine ⟨1, ?_, by rw [ha']; exact one_ne_zero⟩
    unfold nAlpha
    rw [← hc, hα, ← rpow_mul hcpos.le]
    have : -(1 / A'.degree) * A'.degree = -1 := by field_simp
    rw [this, rpow_neg_one]
    field_simp
    simp
  exact no_entire_core hd1 hd2 hq hcond (Ht h' ha' hθ hd1 hd2) (fun f => twist_differentiableOn h' f)
    (Ho h' ha' hθ hd1 hd2) (fun α hα hs δ hδ => Hp h' ha' hθ hd1 hd2 α hα hs δ hδ) hαpos hspec

theorem gap_two_from_off_spec (Ho : OffSpecThm) {a : Coeff} {A : Archimedean} {m : ℕ} {g : ℂ → ℂ}
    (h : Continuation a A m g) (ha : a 1 = 1) : ¬ (1 < A.degree ∧ A.degree < 2) := by
  rintro ⟨hd1, hd2⟩
  obtain ⟨b, B, G, hb, hb1, hB⟩ := exists_entire h ha
  exact no_entire_of transform_proof Ho (fun h' ha' hθ hd1' hd2' α hα hspec δ hδ => std_pole h' ha' hθ hd1' hd2' hα hspec hδ)
    hb hb1 (by rw [hB]; exact hd1) (by rw [hB]; exact hd2)

theorem gap_two {a : Coeff} {A : Archimedean} {m : ℕ} {g : ℂ → ℂ} (h : Continuation a A m g)
    (ha : a 1 = 1) : ¬ (1 < A.degree ∧ A.degree < 2) := by
  exact gap_two_from_off_spec (fun h' ha' hθ hd1 hd2 f hf hα hs => off_spec h' ha' hθ hd1 hd2 f hf hα hs) h ha

end Selberg.GapTwo
