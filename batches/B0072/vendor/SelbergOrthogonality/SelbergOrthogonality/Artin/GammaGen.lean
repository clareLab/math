module

public import SelbergOrthogonality.PowerRH.ArchGamma

@[expose] public section

noncomputable section

open Complex MeasureTheory Filter Set Topology
open scoped ComplexConjugate

namespace Selberg.Artin

open Reflection PowerRH

def EfG {ι : Type*} (X : Chars ι) (G : ι → ℂ → ℂ) (P : Params) (L : ℝ) (i : ι) (t : ℝ) : ℝ :=
  Real.exp (2 * P.θ * P.r * Real.log (X.q i * (L + |t|))) *
    ‖G i (1 / 2 + pt (-P.θ) t)‖ / ‖G i (1 / 2 + pt P.θ t)‖

private theorem summable_log_weights {ι : Type*} (X : Chars ι) {a A η : ℝ} (hA : A < a)
    (hX : ∀ v : ℝ, A < v → Summable (fun i => X.q i ^ (-v))) :
    Summable (fun i => X.q i ^ (-a) * (2 * Real.log (X.q i) ^ 2 + 2 / η ^ 2)) := by
  set e := (a - A) / 4 with he
  have he0 : 0 < e := by rw [he]; linarith
  have hq0 : ∀ i, 0 < X.q i := fun i => by linarith [X.q_ge i]
  set g : ι → ℝ := fun i => X.q i ^ (-a) * (2 * Real.log (X.q i) ^ 2 + 2 / η ^ 2)
  have hg0 : ∀ i, 0 ≤ g i := fun i =>
    mul_nonneg (Real.rpow_nonneg (hq0 i).le _) (by positivity)
  have h1 := hX a hA
  have h2 := hX ((a + A) / 2) (by linarith)
  refine Summable.of_nonneg_of_le hg0 (fun i => ?_)
    ((h2.mul_left (2 / e ^ 2)).add (h1.mul_left (2 / η ^ 2)))
  have hq := X.q_ge i
  have hl0 : 0 ≤ Real.log (X.q i) := Real.log_nonneg hq
  have hl : Real.log (X.q i) ≤ X.q i ^ e / e := Real.log_le_rpow_div (hq0 i).le he0
  have hl2 : Real.log (X.q i) ^ 2 ≤ X.q i ^ (2 * e) / e ^ 2 := by
    have h3 := pow_le_pow_left₀ hl0 hl 2
    have e2 : (X.q i ^ e) ^ 2 = X.q i ^ (2 * e) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (hq0 i).le]
      push_cast
      ring_nf
    rwa [div_pow, e2] at h3
  have hqa : 0 ≤ X.q i ^ (-a) := Real.rpow_nonneg (hq0 i).le _
  have hmul : X.q i ^ (-a) * X.q i ^ (2 * e) = X.q i ^ (-((a + A) / 2)) := by
    rw [← Real.rpow_add (hq0 i)]
    congr 1
    rw [he]
    ring
  have h4 : X.q i ^ (-a) * Real.log (X.q i) ^ 2 ≤ X.q i ^ (-((a + A) / 2)) / e ^ 2 := by
    calc _ ≤ X.q i ^ (-a) * (X.q i ^ (2 * e) / e ^ 2) := mul_le_mul_of_nonneg_left hl2 hqa
      _ = _ := by rw [← hmul]; ring
  show X.q i ^ (-a) * (2 * Real.log (X.q i) ^ 2 + 2 / η ^ 2) ≤
    2 / e ^ 2 * X.q i ^ (-((a + A) / 2)) + 2 / η ^ 2 * X.q i ^ (-a)
  have h5 : 2 / e ^ 2 * X.q i ^ (-((a + A) / 2)) = 2 * (X.q i ^ (-((a + A) / 2)) / e ^ 2) := by
    ring
  rw [h5]
  nlinarith

private theorem height_decay {L : ℕ} (hL2 : (2 : ℝ) ≤ L) {b η : ℝ} (hη0 : 0 < η)
    (hηb : η ≤ b / 8) (t : ℝ) :
    ((L : ℝ) + |t|) ^ (-(b - 2 * η)) ≤
      (L : ℝ) ^ (-η) * (2 + |t|) ^ (-(b - 3 * η)) := by
  have hL0 : (0 : ℝ) < L := by linarith
  have hY0 : (0 : ℝ) < L + |t| := by positivity
  have h1 : ((L : ℝ) + |t|) ^ (-(b - 2 * η)) =
      ((L : ℝ) + |t|) ^ (-η) * ((L : ℝ) + |t|) ^ (-(b - 3 * η)) := by
    rw [← Real.rpow_add hY0]
    congr 1
    ring
  rw [h1]
  exact mul_le_mul
    (Real.rpow_le_rpow_of_nonpos hL0 (by linarith [abs_nonneg t]) (by linarith))
    (Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith))
    (Real.rpow_nonneg hY0.le _) (Real.rpow_nonneg hL0.le _)

private theorem height_decay_unweighted {L : ℕ} (hL2 : (2 : ℝ) ≤ L) {b η : ℝ}
    (hη0 : 0 < η) (hηb : η ≤ b / 8) (t : ℝ) :
    ((L : ℝ) + |t|) ^ (-b) ≤ (L : ℝ) ^ (-η) * (2 + |t|) ^ (-(b - 3 * η)) :=
  (Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg t]) (by linarith)).trans
    (height_decay hL2 hη0 hηb t)

private theorem EfG_log_sq_le {ι : Type*} (X : Chars ι) (G : ι → ℂ → ℂ) (P : Params)
    {L : ℕ} (hL2 : (2 : ℝ) ≤ L) {a b c c' η M : ℝ}
    (hη0 : 0 < η) (hηb : η ≤ b / 8) (hc' : c + (b - 3 * η) = c') (hM0 : 0 < M)
    (hE : ∀ i t, EfG X G P L i t ≤ M * X.q i ^ (-a) * (L + |t|) ^ (-b) * (2 + |t|) ^ (-c))
    (i : ι) (t : ℝ) :
    EfG X G P L i t * Real.log (X.q i * (L + |t|)) ^ 2 ≤
      M * (L : ℝ) ^ (-η) * (X.q i ^ (-a) * (2 * Real.log (X.q i) ^ 2 + 2 / η ^ 2)) *
        (2 + |t|) ^ (-c') := by
  have hL1 : (1 : ℝ) ≤ L := by linarith
  have hq0 : 0 < X.q i := by linarith [X.q_ge i]
  have hY0 : (0 : ℝ) < L + |t| := by linarith [abs_nonneg t]
  have hℓ := Real.log_mul hq0.ne' hY0.ne'
  have hcc : (2 + |t|) ^ (-c) * (2 + |t|) ^ (-(b - 3 * η)) = (2 + |t|) ^ (-c') := by
    rw [← Real.rpow_add (by positivity)]
    congr 1
    linarith
  have hY1 : (1 : ℝ) ≤ L + |t| := by linarith [abs_nonneg t]
  have hlY := Real.log_nonneg hY1
  have hlY2 : ((L : ℝ) + |t|) ^ (-b) * Real.log (L + |t|) ^ 2 ≤
      1 / η ^ 2 * ((L : ℝ) ^ (-η) * (2 + |t|) ^ (-(b - 3 * η))) := by
    have hl : Real.log (L + |t|) ≤ ((L : ℝ) + |t|) ^ η / η :=
      Real.log_le_rpow_div hY0.le hη0
    have h2 : Real.log (L + |t|) ^ 2 ≤ ((L : ℝ) + |t|) ^ (2 * η) / η ^ 2 := by
      have h1 := pow_le_pow_left₀ hlY hl 2
      have e2 : (((L : ℝ) + |t|) ^ η) ^ 2 = ((L : ℝ) + |t|) ^ (2 * η) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hY0.le]
        push_cast
        ring_nf
      rwa [div_pow, e2] at h1
    have h3 : ((L : ℝ) + |t|) ^ (-b) * ((L : ℝ) + |t|) ^ (2 * η) =
        ((L : ℝ) + |t|) ^ (-(b - 2 * η)) := by
      rw [← Real.rpow_add hY0]
      congr 1
      ring
    calc ((L : ℝ) + |t|) ^ (-b) * Real.log (L + |t|) ^ 2 ≤
          ((L : ℝ) + |t|) ^ (-b) * (((L : ℝ) + |t|) ^ (2 * η) / η ^ 2) :=
          mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hY0.le _)
      _ = 1 / η ^ 2 * ((L : ℝ) + |t|) ^ (-(b - 2 * η)) := by
          rw [← h3]
          field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (height_decay hL2 hη0 hηb t) (by positivity)
  have hl2 : Real.log (X.q i * (L + |t|)) ^ 2 ≤ 2 * Real.log (X.q i) ^ 2 + 2 * Real.log (L + |t|) ^ 2 := by
    rw [hℓ]
    nlinarith [sq_nonneg (Real.log (X.q i) - Real.log (L + |t|))]
  have hqa : 0 ≤ X.q i ^ (-a) := Real.rpow_nonneg hq0.le _
  have hTc : 0 ≤ (2 + |t|) ^ (-c) := Real.rpow_nonneg (by positivity) _
  have hMqT : 0 ≤ M * X.q i ^ (-a) * (2 + |t|) ^ (-c) := mul_nonneg (mul_nonneg hM0.le hqa) hTc
  calc EfG X G P L i t * Real.log (X.q i * (L + |t|)) ^ 2 ≤
        (M * X.q i ^ (-a) * (L + |t|) ^ (-b) * (2 + |t|) ^ (-c)) *
          (2 * Real.log (X.q i) ^ 2 + 2 * Real.log (L + |t|) ^ 2) :=
        mul_le_mul (hE i t) hl2 (sq_nonneg _) (by positivity)
    _ = M * X.q i ^ (-a) * (2 + |t|) ^ (-c) * (2 * Real.log (X.q i) ^ 2 * ((L : ℝ) + |t|) ^ (-b) +
          2 * (((L : ℝ) + |t|) ^ (-b) * Real.log (L + |t|) ^ 2)) := by ring
    _ ≤ M * X.q i ^ (-a) * (2 + |t|) ^ (-c) *
          (2 * Real.log (X.q i) ^ 2 * ((L : ℝ) ^ (-η) * (2 + |t|) ^ (-(b - 3 * η))) +
          2 * (1 / η ^ 2 * ((L : ℝ) ^ (-η) * (2 + |t|) ^ (-(b - 3 * η))))) :=
        mul_le_mul_of_nonneg_left (add_le_add
          (mul_le_mul_of_nonneg_left (height_decay_unweighted hL2 hη0 hηb t) (by positivity))
          (mul_le_mul_of_nonneg_left hlY2 (by norm_num))) hMqT
    _ = M * (L : ℝ) ^ (-η) * (X.q i ^ (-a) * (2 * Real.log (X.q i) ^ 2 + 2 / η ^ 2)) *
          ((2 + |t|) ^ (-c) * (2 + |t|) ^ (-(b - 3 * η))) := by ring
    _ = M * (L : ℝ) ^ (-η) * (X.q i ^ (-a) * (2 * Real.log (X.q i) ^ 2 + 2 / η ^ 2)) * (2 + |t|) ^ (-c') := by rw [hcc]

private theorem EfG_half_le {ι : Type*} (X : Chars ι) (G : ι → ℂ → ℂ) (P : Params)
    {L : ℕ} (hL2 : (2 : ℝ) ≤ L) {a b c η M : ℝ} (ha : 1 < a) (hc0 : 0 ≤ c)
    (hη0 : 0 < η) (hηb : η ≤ b / 8) (hM0 : 0 < M)
    (hLδ : (L : ℝ) ^ (-η) ≤ 1 / (2 * (M + 1)))
    (hE : ∀ i t, EfG X G P L i t ≤ M * X.q i ^ (-a) * (L + |t|) ^ (-b) * (2 + |t|) ^ (-c))
    (i : ι) (t : ℝ) : EfG X G P L i t ≤ 1 / 2 := by
  have hL0 : (0 : ℝ) < L := by linarith
  have hY0 : (0 : ℝ) < L + |t| := by positivity
  have hq1' : X.q i ^ (-a) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (X.q_ge i) (by linarith)
  have hTc0 : 0 ≤ (2 + |t|) ^ (-c) := Real.rpow_nonneg (by positivity) _
  have hT1 : (2 + |t|) ^ (-c) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith [abs_nonneg t]) (by linarith)
  have hYb0 : 0 ≤ ((L : ℝ) + |t|) ^ (-b) := Real.rpow_nonneg hY0.le _
  have h1 : X.q i ^ (-a) * (2 + |t|) ^ (-c) ≤ 1 := (mul_le_of_le_one_left hTc0 hq1').trans hT1
  have h2 : M * ((L : ℝ) + |t|) ^ (-b) * (X.q i ^ (-a) * (2 + |t|) ^ (-c)) ≤
      M * ((L : ℝ) + |t|) ^ (-b) * 1 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hM0.le hYb0)
  have h3 : M * ((L : ℝ) + |t|) ^ (-b) ≤ M * (L : ℝ) ^ (-η) := by
    refine mul_le_mul_of_nonneg_left ((height_decay_unweighted hL2 hη0 hηb t).trans ?_) hM0.le
    have := Real.rpow_le_one_of_one_le_of_nonpos (x := 2 + |t|) (z := -(b - 3 * η))
      (by linarith [abs_nonneg t]) (by linarith)
    have h0 := Real.rpow_nonneg hL0.le (-η)
    nlinarith
  have h4 : M * (L : ℝ) ^ (-η) ≤ M * (1 / (2 * (M + 1))) :=
    mul_le_mul_of_nonneg_left hLδ hM0.le
  have h5 : M * (1 / (2 * (M + 1))) ≤ 1 / 2 := by
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have := hE i t
  nlinarith

theorem gammaGen (P : Params) (hr : P.r < 1 / 2) {D A : ℝ} (ha : 1 < (D - 2 * P.r) * P.θ)
    (hA : A < (D - 2 * P.r) * P.θ) {C : ℝ} (_hC : 0 ≤ C) {ι : Type*} (X : Chars ι)
    (hqb : ∀ i, X.q (X.bar i) = X.q i)
    (hX : ∀ a : ℝ, A < a → Summable (fun i => X.q i ^ (-a)))
    {ε : ℝ} (hε : 0 < ε) (ℓ0 : ℝ) :
    ∀ᶠ L : ℕ in atTop, ∀ (ω : ι → ℂ), (∀ i, ‖ω i‖ = 1) → (∀ i, ω (X.bar i) = conj (ω i)) →
      ∀ G : ι → ℂ → ℂ,
      (∀ i s, 0 < s.re → DifferentiableAt ℂ (G i) s ∧ G i s ≠ 0) →
      (∀ i, G (X.bar i) = G i) → (∀ i s, conj (G i (conj s)) = G i s) →
      (∀ i (s : ℂ), 1 / 4 ≤ s.re → s.re ≤ 3 / 4 →
        D / 2 * Real.log (X.q i) + Real.log (L + |s.im|) + (D / 2 - 1) * Real.log (2 + |s.im|) - C ≤
          (logDeriv (G i) s).re) →
      ∃ Γ : GammaData P X, (∀ i s, Γ.G i s = G i s) ∧ (∀ i, Γ.ω i = ω i) ∧
        (∀ i t, Γ.ℓ i t = Real.log (X.q i * (L + |t|))) ∧
        (∀ i t, Γ.E i t = EfG X G P L i t) ∧ (∀ i t, ℓ0 ≤ Γ.ℓ i t) ∧ Γ.η ≤ ε ∧
        ∀ i t, Γ.E i t ≤ Real.exp (2 * P.θ * C) * (2 + |t|) ^ (-((D - 2 * P.r) * P.θ)) := by
  have hθ0 := P.θ_pos
  have hθ : P.θ < 1 / 4 := P.θ_lt
  have hr0 := P.r_pos
  have hD4 : 4 < D := by
    by_contra h
    have : (D - 2 * P.r) * P.θ ≤ 4 * P.θ :=
      mul_le_mul_of_nonneg_right (by linarith [not_lt.mp h]) hθ0.le
    linarith
  set a := (D - 2 * P.r) * P.θ with ha_def
  set b := 2 * (1 - P.r) * P.θ with hb_def
  set c := (D - 2) * P.θ with hc_def
  have hb : 0 < b := by
    rw [hb_def]
    have : 0 < 1 - P.r := by linarith
    positivity
  have hc0 : 0 ≤ c := by rw [hc_def]; nlinarith
  have hcb : c + b = a := by rw [hc_def, hb_def, ha_def]; ring
  set η := min ((a - 1) / 8) (b / 8) with hη_def
  have hη0 : 0 < η := lt_min (by linarith) (by linarith)
  have hηa : η ≤ (a - 1) / 8 := min_le_left _ _
  have hηb : η ≤ b / 8 := min_le_right _ _
  set c' := a - 3 * η with hc'_def
  have hc' : 1 < c' := by rw [hc'_def]; linarith
  set M := Real.exp (2 * P.θ * C) with hM
  have hM0 : 0 < M := Real.exp_pos _
  have hq0 : ∀ i, 0 < X.q i := fun i => by linarith [X.q_ge i]
  set g : ι → ℝ := fun i => X.q i ^ (-a) * (2 * Real.log (X.q i) ^ 2 + 2 / η ^ 2)
  have hg0 : ∀ i, 0 ≤ g i := fun i =>
    mul_nonneg (Real.rpow_nonneg (hq0 i).le _) (by positivity)
  have hgs : Summable g := summable_log_weights X hA hX
  set Ic := ∫ t : ℝ, (2 + |t|) ^ (-c') with hIc
  have hIc0 : 0 ≤ Ic := integral_nonneg fun t => (Real.rpow_pos_of_pos (by positivity) _).le
  set S := ∑' i, g i with hS
  have hS0 : 0 ≤ S := tsum_nonneg hg0
  set δ := min (1 / (2 * (M + 1))) (ε / ((M + 1) * (Ic * S + 1))) with hδ
  have hδ0 : 0 < δ := lt_min (by positivity) (by positivity)
  set m := max 1 (max ℓ0 (C / (1 / 2 - P.r))) with hm
  have hev : ∀ᶠ x : ℝ in atTop, x ^ (-η) ≤ δ ∧ max 2 (Real.exp m) ≤ x :=
    ((tendsto_rpow_neg_atTop hη0).eventually (Iic_mem_nhds hδ0)).and (eventually_ge_atTop _)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hev] with L hL
  obtain ⟨hLδ, hLm⟩ := hL
  intro ω hω hωb G hdG hbG hcG hlowG
  have hL2 : (2 : ℝ) ≤ L := (le_max_left _ _).trans hLm
  have hL0 : (0 : ℝ) < L := by linarith
  have hlogL : m ≤ Real.log L := (Real.le_log_iff_exp_le hL0).2 ((le_max_right _ _).trans hLm)
  have hlog1 : 1 ≤ Real.log L := (le_max_left _ _).trans hlogL
  have hlogℓ0 : ℓ0 ≤ Real.log L := ((le_max_left _ _).trans (le_max_right _ _)).trans hlogL
  have hlogC : C ≤ (1 / 2 - P.r) * Real.log L := by
    have h := ((le_max_right _ _).trans (le_max_right _ _)).trans hlogL
    rw [div_le_iff₀ (by linarith)] at h
    linarith
  have hY : ∀ t : ℝ, 0 < (L : ℝ) + |t| := fun t => by positivity
  have hℓ : ∀ i t, Real.log (X.q i * (L + |t|)) = Real.log (X.q i) + Real.log (L + |t|) :=
    fun i t => Real.log_mul (hq0 i).ne' (hY t).ne'
  have hre : ∀ x t : ℝ, |x| ≤ P.θ → 0 < (1 / 2 + pt x t).re := fun x t hx => by
    simp only [pt, add_re, div_ofNat_re, one_re, ofReal_re, mul_re, ofReal_im, I_re, I_im]
    linarith [(abs_le.1 hx).1]
  have hlow : ∀ i x t, |x| ≤ P.θ →
      D / 2 * Real.log (X.q i) + Real.log (L + |t|) + (D / 2 - 1) * Real.log (2 + |t|) -
        C ≤ (logDeriv (G i) (1 / 2 + pt x t)).re := by
    intro i x t hx
    have hx1 := (abs_le.1 hx).1
    have hx2 := (abs_le.1 hx).2
    have h := hlowG i (1 / 2 + pt x t) (by
      simp only [pt, add_re, div_ofNat_re, one_re, ofReal_re, mul_re, ofReal_im, I_re, I_im]
      linarith) (by
      simp only [pt, add_re, div_ofNat_re, one_re, ofReal_re, mul_re, ofReal_im, I_re, I_im]
      linarith)
    have him : (1 / 2 + pt x t).im = t := by simp [pt]
    rw [him] at h
    exact h
  have hd : ∀ i x t, |x| ≤ P.θ → DifferentiableAt ℂ (G i) (1 / 2 + pt x t) ∧
      G i (1 / 2 + pt x t) ≠ 0 := fun i x t hx => hdG i _ (hre x t hx)
  have hθabs : |P.θ| ≤ P.θ := (abs_of_pos hθ0).le
  have hθabs' : |-P.θ| ≤ P.θ := by rw [abs_neg]; exact hθabs
  have hE0 : ∀ i t, 0 ≤ EfG X G P L i t := fun i t => by unfold EfG; positivity
  have hE : ∀ i t, EfG X G P L i t ≤ M * X.q i ^ (-a) * (L + |t|) ^ (-b) * (2 + |t|) ^ (-c) := by
    intro i t
    have hR := ratio_le hθ0 (fun x hx => (hd i x t hx).1) (fun x hx => (hd i x t hx).2)
      (fun x hx => hlow i x t hx)
    have hp1 := norm_pos_iff.mpr (hd i P.θ t hθabs).2
    unfold EfG
    rw [div_le_iff₀ hp1]
    have hexp : Real.exp (2 * P.θ * P.r * Real.log (X.q i * (L + |t|))) *
        Real.exp (-(2 * P.θ * (D / 2 * Real.log (X.q i) + Real.log (L + |t|) +
          (D / 2 - 1) * Real.log (2 + |t|) - C))) =
        M * X.q i ^ (-a) * (L + |t|) ^ (-b) * (2 + |t|) ^ (-c) := by
      rw [Real.rpow_def_of_pos (hq0 i), Real.rpow_def_of_pos (hY t),
        Real.rpow_def_of_pos (by positivity : (0 : ℝ) < 2 + |t|), hM]
      simp only [← Real.exp_add]
      congr 1
      rw [hℓ, ha_def, hb_def, hc_def]
      ring
    calc _ ≤ Real.exp (2 * P.θ * P.r * Real.log (X.q i * (L + |t|))) *
          (Real.exp (-(2 * P.θ * (D / 2 * Real.log (X.q i) + Real.log (L + |t|) +
            (D / 2 - 1) * Real.log (2 + |t|) - C))) *
              ‖G i (1 / 2 + pt P.θ t)‖) :=
          mul_le_mul_of_nonneg_left hR (Real.exp_pos _).le
      _ = _ := by rw [← mul_assoc, hexp]
  have hEℓ : ∀ i t, EfG X G P L i t * Real.log (X.q i * (L + |t|)) ^ 2 ≤
      M * (L : ℝ) ^ (-η) * g i * (2 + |t|) ^ (-c') :=
    EfG_log_sq_le X G P hL2 hη0 hηb (by rw [hc'_def, ← hcb]; ring) hM0 hE
  have hGc : ∀ i (x : ℝ), |x| ≤ P.θ → Continuous (fun t : ℝ => G i (1 / 2 + pt x t)) := by
    intro i x hx
    have hp : Continuous (fun t : ℝ => 1 / 2 + pt x t) := by unfold pt; fun_prop
    refine continuous_iff_continuousAt.2 fun t => ?_
    exact ((hd i x t hx).1.continuousAt).comp (f := fun t : ℝ => 1 / 2 + pt x t) hp.continuousAt
  have hℓc : ∀ i, Continuous (fun t : ℝ => Real.log (X.q i * (L + |t|))) := fun i =>
    (continuous_const.mul (continuous_const.add continuous_abs)).log fun t =>
      (mul_pos (hq0 i) (hY t)).ne'
  have hEc : ∀ i, Continuous (EfG X G P L i) := fun i =>
    ((Real.continuous_exp.comp (continuous_const.mul (hℓc i))).mul
      (hGc i (-P.θ) hθabs').norm).div (hGc i P.θ hθabs).norm
      fun t => norm_ne_zero_iff.2 (hd i P.θ t hθabs).2
  have hint : ∀ i, Integrable (fun t => EfG X G P L i t * Real.log (X.q i * (L + |t|)) ^ 2) :=
    fun i => ((integrable_two_add_rpow hc').const_mul (M * (L : ℝ) ^ (-η) * g i)).mono'
      ((hEc i).mul ((hℓc i).pow 2)).aestronglyMeasurable (ae_of_all _ fun t => by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hE0 i t) (sq_nonneg _))]
        exact hEℓ i t)
  have hIb : ∀ i, ∫ t, EfG X G P L i t * Real.log (X.q i * (L + |t|)) ^ 2 ≤
      M * (L : ℝ) ^ (-η) * Ic * g i := by
    intro i
    calc _ ≤ ∫ t, M * (L : ℝ) ^ (-η) * g i * (2 + |t|) ^ (-c') :=
          integral_mono (hint i) ((integrable_two_add_rpow hc').const_mul _) (hEℓ i)
      _ = _ := by rw [integral_const_mul]; ring
  have hsumm : Summable (fun i => ∫ t, EfG X G P L i t * Real.log (X.q i * (L + |t|)) ^ 2) :=
    Summable.of_nonneg_of_le (fun i => integral_nonneg fun t => mul_nonneg (hE0 i t) (sq_nonneg _))
      hIb (hgs.mul_left _)
  have hη : ∑' i, ∫ t, EfG X G P L i t * Real.log (X.q i * (L + |t|)) ^ 2 ≤ ε := by
    calc _ ≤ ∑' i, M * (L : ℝ) ^ (-η) * Ic * g i :=
          Summable.tsum_le_tsum hIb hsumm (hgs.mul_left _)
      _ = M * (L : ℝ) ^ (-η) * Ic * S := tsum_mul_left
      _ ≤ ε := by
          have h1 : (L : ℝ) ^ (-η) ≤ ε / ((M + 1) * (Ic * S + 1)) := hLδ.trans (min_le_right _ _)
          rw [le_div_iff₀ (by positivity)] at h1
          have h2 : 0 ≤ (L : ℝ) ^ (-η) := Real.rpow_nonneg hL0.le _
          have h3 : M * (Ic * S) ≤ (M + 1) * (Ic * S + 1) := by nlinarith [mul_nonneg hIc0 hS0]
          calc M * (L : ℝ) ^ (-η) * Ic * S = (L : ℝ) ^ (-η) * (M * (Ic * S)) := by ring
            _ ≤ (L : ℝ) ^ (-η) * ((M + 1) * (Ic * S + 1)) := mul_le_mul_of_nonneg_left h3 h2
            _ ≤ ε := h1
  have hEh := EfG_half_le X G P hL2 ha hc0 hη0 hηb hM0 (hLδ.trans (min_le_left _ _)) hE
  have hG3 : ∀ i x t, |x| ≤ P.θ → (1 / 2 + P.r) * Real.log (X.q i * (L + |t|)) ≤
      (deriv (G i) (1 / 2 + pt x t) / G i (1 / 2 + pt x t)).re := by
    intro i x t hx
    have h := hlow i x t hx
    rw [logDeriv_apply] at h
    rw [hℓ]
    have hlq := Real.log_nonneg (X.q_ge i)
    have hlT : 0 ≤ Real.log (2 + |t|) := Real.log_nonneg (by linarith [abs_nonneg t])
    have hlY : Real.log L ≤ Real.log (L + |t|) := Real.log_le_log hL0 (by linarith [abs_nonneg t])
    have h1 : 0 ≤ (D / 2 - 1 / 2 - P.r) * Real.log (X.q i) := mul_nonneg (by linarith) hlq
    have h2 : 0 ≤ (D / 2 - 1) * Real.log (2 + |t|) := mul_nonneg (by linarith) hlT
    have h3 : (1 / 2 - P.r) * Real.log L ≤ (1 / 2 - P.r) * Real.log (L + |t|) :=
      mul_le_mul_of_nonneg_left hlY (by linarith)
    linarith
  have hG4 : ∀ i t, Real.exp (2 * P.θ * P.r * Real.log (X.q i * (L + |t|))) *
      ‖G i (1 / 2 + pt (-P.θ) t)‖ ≤
        EfG X G P L i t * ‖G i (1 / 2 + pt P.θ t)‖ := fun i t => by
    unfold EfG
    rw [div_mul_cancel₀ _ (norm_ne_zero_iff.2 (hd i P.θ t hθabs).2)]
  have hℓY : ∀ i t, Real.log L ≤ Real.log (X.q i * (L + |t|)) := fun i t => by
    rw [hℓ]
    have := Real.log_nonneg (X.q_ge i)
    have : Real.log L ≤ Real.log (L + |t|) := Real.log_le_log hL0 (by linarith [abs_nonneg t])
    linarith
  have hEd : ∀ i t, EfG X G P L i t ≤ M * (2 + |t|) ^ (-a) := by
    intro i t
    have hT0 : (0 : ℝ) < 2 + |t| := by positivity
    have hq1' : X.q i ^ (-a) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (X.q_ge i) (by linarith)
    have hLb : ((L : ℝ) + |t|) ^ (-b) ≤ (2 + |t|) ^ (-b) :=
      Real.rpow_le_rpow_of_nonpos hT0 (by linarith) (by linarith)
    have h1 : X.q i ^ (-a) * ((L : ℝ) + |t|) ^ (-b) ≤ 1 * (2 + |t|) ^ (-b) :=
      mul_le_mul hq1' hLb (Real.rpow_nonneg (hY t).le _) zero_le_one
    have hsplit : (2 + |t|) ^ (-a) = (2 + |t|) ^ (-b) * (2 + |t|) ^ (-c) := by
      rw [← Real.rpow_add hT0]
      congr 1
      linarith
    calc EfG X G P L i t ≤ M * X.q i ^ (-a) * (L + |t|) ^ (-b) * (2 + |t|) ^ (-c) := hE i t
      _ = M * (X.q i ^ (-a) * ((L : ℝ) + |t|) ^ (-b)) * (2 + |t|) ^ (-c) := by ring
      _ ≤ M * (1 * (2 + |t|) ^ (-b)) * (2 + |t|) ^ (-c) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hM0.le)
            (Real.rpow_nonneg hT0.le _)
      _ = M * (2 + |t|) ^ (-a) := by rw [hsplit]; ring
  have hsθ : ∀ s : ℂ, 1 / 2 - P.θ ≤ s.re → 0 < s.re := fun s hs => by linarith
  have hU : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const continuous_re
  refine ⟨{
    G := G
    ω := ω
    ℓ := fun i t => Real.log (X.q i * (L + |t|))
    E := EfG X G P L
    G_an := fun i s hs => DifferentiableOn.analyticAt
      (fun z hz => (hdG i z hz).1.differentiableWithinAt) (hU.mem_nhds (hsθ s hs))
    G_ne := fun i s hs => (hdG i s (hsθ s hs)).2
    G_bar := fun i s _ => by
      rw [hbG]
      exact (hcG i s).symm
    ω_norm := hω
    ω_bar := hωb
    ℓ_cont := hℓc
    ℓ_one := fun i t => hlog1.trans (hℓY i t)
    ℓ_bar := fun i t => by simp only [hqb]
    ℓ_even := fun i t => by simp only [abs_neg]
    ℓ_log := fun i t => Real.log_le_log (mul_pos (hq0 i) (by positivity))
      (mul_le_mul_of_nonneg_left (by linarith) (hq0 i).le)
    E_nonneg := hE0
    E_half := hEh
    E_bar := fun i t => by unfold EfG; rw [hbG, hqb]
    G3 := hG3
    G4 := hG4
    int := hint
    summ := hsumm }, fun i s => rfl, fun i => rfl, fun i t => rfl, fun i t => rfl,
    fun i t => hlogℓ0.trans (hℓY i t), hη, hEd⟩

end Selberg.Artin
