module

public import SelbergOrthogonality.Recovery.MainTermStrip
public import SelbergOrthogonality.ComplexStirlingVertical

@[expose] public section

noncomputable section

open MeasureTheory Real Set Filter Finset
open scoped ComplexConjugate

namespace Selberg

theorem stirLog_add (h₁ κ₁ h₂ κ₂ c σ t : ℝ) :
    stirLog h₁ κ₁ c σ t + stirLog h₂ κ₂ c σ t = stirLog (h₁ + h₂) (κ₁ + κ₂) c σ t := by
  unfold stirLog
  push_cast
  ring

theorem stirLog_zero (c σ t : ℝ) : stirLog 0 0 c σ t = 0 := by
  simp [stirLog]

theorem GammaShape.congr_params {G : ℂ → ℂ} {h κ c h' κ' : ℝ} (hG : GammaShape G h κ c)
    (hh : h = h') (hκ : κ = κ') : GammaShape G h' κ' c := by
  subst hh hκ; exact hG

theorem GammaShape.congr_fun {G G' : ℂ → ℂ} {h κ c : ℝ} (hG : GammaShape G h κ c)
    (hGG : ∀ s, G s = G' s) : GammaShape G' h κ c := by
  rw [show G' = G from funext fun s => (hGG s).symm]; exact hG

theorem gammaShape_one (c : ℝ) : GammaShape (fun _ => 1) 0 0 c where
  diff := differentiableOn_const _
  ne_zero := fun _ _ => one_ne_zero
  conj_symm := fun _ _ => by simp
  stirling := ⟨1, 1, 0, one_pos, le_rfl, fun σ _ t _ => ⟨0, by simp, by simp [stirLog_zero]⟩⟩

theorem GammaShape.mul {G₁ G₂ : ℂ → ℂ} {h₁ κ₁ h₂ κ₂ c : ℝ} (h₁G : GammaShape G₁ h₁ κ₁ c)
    (h₂G : GammaShape G₂ h₂ κ₂ c) :
    GammaShape (fun s => G₁ s * G₂ s) (h₁ + h₂) (κ₁ + κ₂) c where
  diff := h₁G.diff.mul h₂G.diff
  ne_zero := fun s hs => mul_ne_zero (h₁G.ne_zero s hs) (h₂G.ne_zero s hs)
  conj_symm := fun s hs => by rw [map_mul, h₁G.conj_symm s hs, h₂G.conj_symm s hs]
  stirling := by
    obtain ⟨A₁, T₁, C₁, hA₁, hT₁, hs₁⟩ := h₁G.stirling
    obtain ⟨A₂, T₂, C₂, hA₂, hT₂, hs₂⟩ := h₂G.stirling
    refine ⟨A₁ * A₂, max T₁ T₂, C₁ + C₂, mul_pos hA₁ hA₂, hT₁.trans (le_max_left _ _),
      fun σ hσ t ht => ?_⟩
    obtain ⟨E₁, hE₁, hG₁⟩ := hs₁ σ hσ t ((le_max_left _ _).trans ht)
    obtain ⟨E₂, hE₂, hG₂⟩ := hs₂ σ hσ t ((le_max_right _ _).trans ht)
    refine ⟨E₁ + E₂, (norm_add_le _ _).trans (by rw [add_div]; exact add_le_add hE₁ hE₂), ?_⟩
    show G₁ (line σ t) * G₂ (line σ t) = _
    have hexp : Complex.exp (stirLog h₁ κ₁ c σ t + E₁) * Complex.exp (stirLog h₂ κ₂ c σ t + E₂) =
        Complex.exp (stirLog (h₁ + h₂) (κ₁ + κ₂) c σ t + (E₁ + E₂)) := by
      rw [← Complex.exp_add, ← stirLog_add]; congr 1; ring
    rw [hG₁, hG₂, Complex.ofReal_mul]
    linear_combination (A₁ : ℂ) * A₂ * hexp

theorem GammaShape.const_mul {G : ℂ → ℂ} {h κ c a : ℝ} (hG : GammaShape G h κ c) (ha : 0 < a) :
    GammaShape (fun s => (a : ℂ) * G s) h κ c where
  diff := (differentiableOn_const _).mul hG.diff
  ne_zero := fun s hs => mul_ne_zero (Complex.ofReal_ne_zero.mpr ha.ne') (hG.ne_zero s hs)
  conj_symm := fun s hs => by rw [map_mul, hG.conj_symm s hs, Complex.conj_ofReal]
  stirling := by
    obtain ⟨A, T, C, hA, hT, hs⟩ := hG.stirling
    refine ⟨a * A, T, C, mul_pos ha hA, hT, fun σ hσ t ht => ?_⟩
    obtain ⟨E, hE, hGE⟩ := hs σ hσ t ht
    exact ⟨E, hE, by show (a : ℂ) * G (line σ t) = _; rw [hGE, Complex.ofReal_mul]; ring⟩

theorem GammaShape.prod {ι : Type*} (s : Finset ι) {G : ι → ℂ → ℂ} {h κ : ι → ℝ} {c : ℝ}
    (hG : ∀ i ∈ s, GammaShape (G i) (h i) (κ i) c) :
    GammaShape (fun z => ∏ i ∈ s, G i z) (∑ i ∈ s, h i) (∑ i ∈ s, κ i) c := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using gammaShape_one c
  | insert j s hj ih =>
    have h1 := (hG j (mem_insert_self j s)).mul (ih fun i hi => hG i (mem_insert_of_mem hi))
    refine (h1.congr_fun fun z => ?_).congr_params ?_ ?_
    · rw [prod_insert hj]
    · rw [sum_insert hj]
    · rw [sum_insert hj]

theorem GammaShape.pow {G : ℂ → ℂ} {h κ c : ℝ} (hG : GammaShape G h κ c) (n : ℕ) :
    GammaShape (fun s => G s ^ n) (n * h) (n * κ) c := by
  have := GammaShape.prod (Finset.range n) (G := fun _ => G) (h := fun _ => h) (κ := fun _ => κ)
    (c := c) (fun _ _ => hG)
  refine (this.congr_fun fun z => ?_).congr_params ?_ ?_
  · simp
  · simp
  · simp

theorem block_stirLog {k b q σ t : ℝ} (hk : 0 < k) (hq : 0 < q) (ht : 0 < t) :
    (Real.log q : ℂ) * -(((k * σ + b : ℝ) : ℂ) + ((k * t : ℝ) : ℂ) * Complex.I) +
        stirlingVerticalLog (k * σ + b) (k * t) =
      ((-b * Real.log q + (b - 1 / 2) * Real.log k : ℝ) : ℂ) + stirLog k (b - 1 / 2) (q / k) σ t := by
  have h1 : Real.log (k * t) = Real.log k + Real.log t := Real.log_mul hk.ne' ht.ne'
  have h2 : Real.log (t / (q / k)) = Real.log t - Real.log q + Real.log k := by
    rw [Real.log_div ht.ne' (div_pos hq hk).ne', Real.log_div hq.ne' hk.ne']; ring
  have h3 : Real.log (q / k) = Real.log q - Real.log k := Real.log_div hq.ne' hk.ne'
  apply Complex.ext
  · simp [stirlingVerticalLog, stirLog, Complex.mul_re, h1, h2, h3]
    ring
  · simp [stirlingVerticalLog, stirLog, Complex.mul_im, h1, h2]
    ring

def gammaBlock (k b q : ℝ) (s : ℂ) : ℂ :=
  (q : ℂ) ^ (-((k : ℂ) * s + b)) * Complex.Gamma ((k : ℂ) * s + b)

theorem gammaBlock_arg_re {k b : ℝ} (s : ℂ) : ((k : ℂ) * s + b).re = k * s.re + b := by
  simp [Complex.mul_re]

theorem gammaShape_block {k b q : ℝ} (hk : 0 < k) (hb : 0 ≤ b) (hq : 0 < q) :
    GammaShape (gammaBlock k b q) k (b - 1 / 2) (q / k) where
  diff := by
    intro s hs
    have hre : 0 < ((k : ℂ) * s + b).re := by
      rw [gammaBlock_arg_re]; have : 0 < s.re := hs; positivity
    have hlin : DifferentiableAt ℂ (fun s : ℂ => (k : ℂ) * s + b) s := by fun_prop
    have hΓ : DifferentiableAt ℂ (fun s : ℂ => Complex.Gamma ((k : ℂ) * s + b)) s := by
      refine (Complex.differentiableAt_Gamma _ fun m hm => ?_).comp s hlin
      have := congrArg Complex.re hm
      simp only [Complex.neg_re, Complex.natCast_re] at this
      linarith [Nat.cast_nonneg (α := ℝ) m]
    exact ((hlin.neg.const_cpow (Or.inl (by exact_mod_cast hq.ne'))).mul hΓ).differentiableWithinAt
  ne_zero := fun s hs => by
    have hre : 0 < ((k : ℂ) * s + b).re := by
      rw [gammaBlock_arg_re]; positivity
    exact mul_ne_zero ((Complex.cpow_ne_zero_iff_of_exponent_ne_zero (by
      intro h0; have := congrArg Complex.re h0; simp only [Complex.neg_re, Complex.zero_re] at this
      linarith)).mpr (by exact_mod_cast hq.ne')) (Complex.Gamma_ne_zero_of_re_pos hre)
  conj_symm := fun s _ => by
    unfold gammaBlock
    have harg : (k : ℂ) * conj s + b = conj ((k : ℂ) * s + b) := by simp
    have hq' : (q : ℂ).arg ≠ π := by
      rw [Complex.arg_ofReal_of_nonneg hq.le]; exact pi_pos.ne
    rw [harg, ← map_neg, Complex.cpow_conj _ _ hq', Complex.conj_ofReal, Complex.Gamma_conj, map_mul]
  stirling := by
    obtain ⟨C0, hC0, hΓ⟩ := complexStirling_vertical
    set B := (3 / 2) * k + b + 1 with hB
    set K := 4 * B ^ 2 + 2 * B + 8 with hK
    refine ⟨C0 * Real.exp (-b * Real.log q + (b - 1 / 2) * Real.log k), max 1 (2 * B / k), K / k,
      by positivity, le_max_left _ _, fun σ hσ t ht => ?_⟩
    have ht1 : 1 ≤ t := (le_max_left _ _).trans ht
    have ht0 : 0 < t := by linarith
    have hkt : 2 * B ≤ k * t := by
      have := (le_max_right _ _).trans ht
      rw [div_le_iff₀ hk] at this; linarith
    have ha : -1 < k * σ + b := by have := hσ.1; nlinarith
    have haB : |k * σ + b| + 1 ≤ B := by
      rw [abs_of_nonneg (by have := hσ.1; positivity)]
      have := hσ.2; nlinarith
    obtain ⟨E, hE, hG⟩ := hΓ (k * σ + b) (k * t) B ha haB hkt
    refine ⟨E, hE.trans_eq (by rw [div_div, mul_comm k t]), ?_⟩
    have harg : (k : ℂ) * line σ t + b = (((k * σ + b : ℝ) : ℂ) + ((k * t : ℝ) : ℂ) * Complex.I) := by
      unfold line; push_cast; ring
    unfold gammaBlock
    rw [harg, hG, Complex.cpow_def_of_ne_zero (by exact_mod_cast hq.ne'), ← Complex.ofReal_log hq.le]
    have key := block_stirLog (b := b) (σ := σ) hk hq ht0
    generalize (Real.log q : ℂ) * -(((k * σ + b : ℝ) : ℂ) + ((k * t : ℝ) : ℂ) * Complex.I) = L at key ⊢
    have hexp : Complex.exp L * Complex.exp (stirlingVerticalLog (k * σ + b) (k * t) + E) =
        Complex.exp ((-b * Real.log q + (b - 1 / 2) * Real.log k : ℝ) : ℂ) *
          Complex.exp (stirLog k (b - 1 / 2) (q / k) σ t + E) := by
      rw [← Complex.exp_add, ← Complex.exp_add, ← add_assoc, key, add_assoc]
    rw [Complex.ofReal_mul C0, Complex.ofReal_exp]
    linear_combination (C0 : ℂ) * hexp

theorem mainTermGamma_twist {d : ℕ} (hd : 3 ≤ d) (L e : ℕ) :
    MainTermGamma (twistGamma d L e) ((d : ℝ) / 2) (twistOscillationShift d L e) (2 * π) := by
  have hR : GammaShape (fun s => Complex.Gammaℝ (s + e)) (1 / 2) ((e : ℝ) / 2 - 1 / 2) (2 * π) := by
    have h := gammaShape_block (k := 1 / 2) (b := (e : ℝ) / 2) (q := π) (by norm_num) (by positivity)
      pi_pos
    rw [show π / (1 / 2) = 2 * π by ring] at h
    refine h.congr_fun fun s => ?_
    unfold gammaBlock
    rw [Complex.Gammaℝ_def]
    congr 2 <;> push_cast <;> ring
  have hC (j : Fin (d / 2)) : GammaShape (fun s => Complex.Gammaℂ (s + (twistDiscreteShift d L j : ℂ)))
      1 (twistDiscreteShift d L j - 1 / 2) (2 * π) := by
    have h := (gammaShape_block (k := 1) (b := twistDiscreteShift d L j) (q := 2 * π) one_pos
      (twistDiscreteShift_nonneg d L j) (by positivity)).const_mul (a := 2) two_pos
    rw [div_one] at h
    refine h.congr_fun fun s => ?_
    unfold gammaBlock
    rw [Complex.Gammaℂ_def]
    push_cast
    ring_nf
  have hP := (hR.pow (d % 2)).mul (GammaShape.prod Finset.univ fun j _ => hC j)
  have hd2 : (((d % 2 : ℕ) : ℝ) * (1 / 2) + ∑ _j : Fin (d / 2), (1 : ℝ)) = (d : ℝ) / 2 := by
    have h : (2 : ℝ) * ((d / 2 : ℕ) : ℝ) + ((d % 2 : ℕ) : ℝ) = d := by
      exact_mod_cast (show 2 * (d / 2) + d % 2 = d by omega)
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    linarith
  have hκ : (((d % 2 : ℕ) : ℝ) * ((e : ℝ) / 2 - 1 / 2) + ∑ j : Fin (d / 2),
      (twistDiscreteShift d L j - 1 / 2)) = twistOscillationShift d L e := by
    unfold twistOscillationShift; ring
  exact { toGammaShape := (hP.congr_fun fun s => by simp [twistGamma]).congr_params hd2 hκ,
          h_gt := by
            have : (3 : ℝ) ≤ d := by exact_mod_cast hd
            linarith
          c_pos := by positivity }

theorem mainTermGamma_realPow {d : ℕ} (hd : 3 ≤ d) :
    MainTermGamma (fun s => Complex.Gammaℝ s ^ d) ((d : ℝ) / 2) (-((d : ℝ) / 2)) (2 * π) := by
  have hR : GammaShape (fun s => Complex.Gammaℝ s) (1 / 2) (-(1 / 2)) (2 * π) := by
    have h := gammaShape_block (k := 1 / 2) (b := 0) (q := π) (by norm_num) le_rfl pi_pos
    rw [show π / (1 / 2) = 2 * π by ring] at h
    refine (h.congr_fun fun s => ?_).congr_params rfl (by norm_num)
    unfold gammaBlock
    rw [Complex.Gammaℝ_def]
    congr 2 <;> push_cast <;> ring
  exact { toGammaShape := (hR.pow d).congr_params (by ring) (by ring),
          h_gt := by
            have : (3 : ℝ) ≤ d := by exact_mod_cast hd
            linarith
          c_pos := by positivity }

end Selberg
