module

public import B0197.Heis.SmoothLipschitz
public import B0197.Heis.MetricSpace

@[expose] public section

namespace B0197

open Statements

noncomputable section

variable {k : ℕ}

theorem norm_coord_mul_sub_le (hk : 0 < k) (g h : Heis k) (hh : heisDist 1 h ≤ 1) :
    ‖coordEquiv k (g * h) - coordEquiv k g‖ ≤
      (1 + √(2 * k) * ‖coordEquiv k g‖) * heisDist 1 h := by
  set δ := heisDist 1 h
  have hδ : 0 ≤ δ := heisDist_nonneg 1 h
  have hv : horizNorm (h.x, h.y) ≤ δ := horizNorm_le_heisDist hk h
  have ht : 4 * |h.t| ≤ δ ^ 2 := four_abs_t_le_heisDist_sq hk h
  have hg := horizNorm_le_norm_coord g
  have hs : |symp g.x g.y h.x h.y| ≤ horizNorm (g.x, g.y) * horizNorm (h.x, h.y) :=
    abs_symp_le (g.x, g.y) (h.x, h.y)
  have hc : 0 ≤ √(2 * k) * ‖coordEquiv k g‖ := by positivity
  have e : coordEquiv k (g * h) - coordEquiv k g =
      ((h.x, h.y), h.t + symp g.x g.y h.x h.y / 2) := by
    refine Prod.ext (Prod.ext ?_ ?_) ?_
    · show (g * h).x - g.x = h.x
      rw [Heis.mul_x, add_sub_cancel_left]
    · show (g * h).y - g.y = h.y
      rw [Heis.mul_y, add_sub_cancel_left]
    · show (g * h).t - g.t = _
      rw [Heis.mul_t]
      ring
  rw [e, Prod.norm_def, Prod.norm_def]
  refine max_le (max_le ?_ ?_) ?_
  · refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
    rw [Real.norm_eq_abs]
    have := abs_fst_le_horizNorm (h.x, h.y) i
    nlinarith
  · refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
    rw [Real.norm_eq_abs]
    have := abs_snd_le_horizNorm (h.x, h.y) i
    nlinarith
  · rw [Real.norm_eq_abs]
    have h1 : |h.t| ≤ δ / 4 := by nlinarith
    have h2 : |symp g.x g.y h.x h.y| ≤ √(2 * k) * ‖coordEquiv k g‖ * δ :=
      hs.trans (mul_le_mul hg hv (horizNorm_nonneg _) hc)
    calc |h.t + symp g.x g.y h.x h.y / 2| ≤ |h.t| + |symp g.x g.y h.x h.y / 2| :=
          abs_add_le _ _
      _ = |h.t| + |symp g.x g.y h.x h.y| / 2 := by rw [abs_div, abs_two]
      _ ≤ (1 + √(2 * k) * ‖coordEquiv k g‖) * δ := by nlinarith

theorem abs_mul_sub_mul_le (hk : 0 < k) {f h : Heis k → ℝ} {Lf Bf Ah Bh R : ℝ}
    (hLf : 0 ≤ Lf) (hAh : 0 ≤ Ah) (hR : 0 ≤ R)
    (hf : ∀ g g', |f g' - f g| ≤ Lf * heisDist g g') (hfB : ∀ g, |f g| ≤ Bf)
    (hfs : ∀ g, f g ≠ 0 → ‖coordEquiv k g‖ ≤ R)
    (hh : ∀ g g', |h g' - h g| ≤ Ah * ‖coordEquiv k g' - coordEquiv k g‖)
    (hhB : ∀ g, |h g| ≤ Bh) :
    ∀ g g', |f g' * h g' - f g * h g| ≤
      (Lf * Bh + Bf * (Ah * (1 + √(2 * k) * R) + 2 * Bh)) * heisDist g g' := by
  have hBf : 0 ≤ Bf := (abs_nonneg _).trans (hfB 1)
  have hBh : 0 ≤ Bh := (abs_nonneg _).trans (hhB 1)
  set A := Ah * (1 + √(2 * k) * R)
  have hA : 0 ≤ A := by positivity
  intro g g'
  set δ := heisDist g g'
  have hδ : 0 ≤ δ := heisDist_nonneg g g'
  have e : f g' * h g' - f g * h g = (f g' - f g) * h g' + f g * (h g' - h g) := by ring
  have h1 : |(f g' - f g) * h g'| ≤ Lf * Bh * δ := by
    rw [abs_mul]
    calc |f g' - f g| * |h g'| ≤ (Lf * δ) * Bh :=
          mul_le_mul (hf g g') (hhB g') (abs_nonneg _) (by positivity)
      _ = Lf * Bh * δ := by ring
  have h2 : |f g * (h g' - h g)| ≤ Bf * (A + 2 * Bh) * δ := by
    by_cases hfg : f g = 0
    · rw [hfg, zero_mul, abs_zero]
      positivity
    have hcg := hfs g hfg
    rw [abs_mul]
    by_cases hd : δ ≤ 1
    · have hD : heisDist 1 (g⁻¹ * g') = δ := (heisDist_eq_one_left g g').symm
      have hc := norm_coord_mul_sub_le hk g (g⁻¹ * g') (by rw [hD]; exact hd)
      rw [mul_inv_cancel_left, hD] at hc
      have hq : 1 + √(2 * k) * ‖coordEquiv k g‖ ≤ 1 + √(2 * k) * R := by
        have := Real.sqrt_nonneg (2 * k)
        nlinarith
      have h3 : |h g' - h g| ≤ A * δ := by
        calc |h g' - h g| ≤ Ah * ‖coordEquiv k g' - coordEquiv k g‖ := hh g g'
          _ ≤ Ah * ((1 + √(2 * k) * ‖coordEquiv k g‖) * δ) := mul_le_mul_of_nonneg_left hc hAh
          _ ≤ Ah * ((1 + √(2 * k) * R) * δ) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hq hδ) hAh
          _ = A * δ := by ring
      calc |f g| * |h g' - h g| ≤ Bf * (A * δ) := mul_le_mul (hfB g) h3 (abs_nonneg _) hBf
        _ ≤ Bf * (A + 2 * Bh) * δ := by nlinarith [mul_nonneg hBf (mul_nonneg hBh hδ)]
    · rw [not_le] at hd
      have h3 : |h g' - h g| ≤ 2 * Bh := by
        obtain ⟨a1, a2⟩ := abs_le.1 (hhB g)
        obtain ⟨b1, b2⟩ := abs_le.1 (hhB g')
        exact abs_le.2 ⟨by linarith, by linarith⟩
      calc |f g| * |h g' - h g| ≤ Bf * (2 * Bh) := mul_le_mul (hfB g) h3 (abs_nonneg _) hBf
        _ ≤ Bf * (A + 2 * Bh) * δ := by
            nlinarith [mul_nonneg hBf hA, mul_nonneg hBf hBh, mul_nonneg (mul_nonneg hBf hA) hδ]
  rw [e]
  calc |(f g' - f g) * h g' + f g * (h g' - h g)| ≤
        |(f g' - f g) * h g'| + |f g * (h g' - h g)| := abs_add_le _ _
    _ ≤ Lf * Bh * δ + Bf * (A + 2 * Bh) * δ := add_le_add h1 h2
    _ = (Lf * Bh + Bf * (A + 2 * Bh)) * δ := by ring

def clampRamp (s : ℝ) : ℝ := min (max s 0) 2

theorem clampRamp_nonneg (s : ℝ) : 0 ≤ clampRamp s :=
  le_min (le_max_right _ _) zero_le_two

theorem abs_clampRamp_le (s : ℝ) : |clampRamp s| ≤ 2 := by
  rw [abs_of_nonneg (clampRamp_nonneg s)]
  exact min_le_right _ _

theorem abs_clampRamp_sub_le (a b : ℝ) : |clampRamp a - clampRamp b| ≤ |a - b| := by
  refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le (abs_max_sub_max_le_abs a b 0) ?_)
  rw [sub_self, abs_zero]
  exact abs_nonneg _

theorem clampRamp_eq {s : ℝ} (hs : s ≤ 2) : clampRamp s = max s 0 :=
  min_eq_left (max_le hs zero_le_two)

theorem clampRamp_pos {s : ℝ} (hs : 0 < s) : 0 < clampRamp s :=
  lt_min (lt_max_of_lt_left hs) two_pos

theorem continuous_clampRamp : Continuous clampRamp :=
  (continuous_id.max continuous_const).min continuous_const

theorem abs_prod_sub_prod_le {ι : Type*} (s : Finset ι) {f g : ι → ℝ} {B : ℝ} (hB : 1 ≤ B)
    (hf : ∀ i, |f i| ≤ B) (hg : ∀ i, |g i| ≤ B) :
    |∏ i ∈ s, f i - ∏ i ∈ s, g i| ≤ B ^ s.card * ∑ i ∈ s, |f i - g i| := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha,
      Finset.card_insert_of_notMem ha]
    have hpg : |∏ i ∈ s, g i| ≤ B ^ s.card := by
      rw [Finset.abs_prod]
      calc ∏ i ∈ s, |g i| ≤ ∏ _i ∈ s, B :=
            Finset.prod_le_prod₀ (fun i _ => abs_nonneg _) fun i _ => hg i
        _ = B ^ s.card := Finset.prod_const B
    have hS : 0 ≤ ∑ i ∈ s, |f i - g i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hp1 : B ^ s.card ≤ B ^ (s.card + 1) := pow_le_pow_right₀ hB (Nat.le_succ _)
    have hp0 : 0 ≤ B ^ s.card := by positivity
    have e : f a * ∏ i ∈ s, f i - g a * ∏ i ∈ s, g i =
        f a * (∏ i ∈ s, f i - ∏ i ∈ s, g i) + (f a - g a) * ∏ i ∈ s, g i := by ring
    rw [e]
    calc |f a * (∏ i ∈ s, f i - ∏ i ∈ s, g i) + (f a - g a) * ∏ i ∈ s, g i| ≤
          |f a| * |∏ i ∈ s, f i - ∏ i ∈ s, g i| + |f a - g a| * |∏ i ∈ s, g i| := by
          rw [← abs_mul, ← abs_mul]
          exact abs_add_le _ _
      _ ≤ B * (B ^ s.card * ∑ i ∈ s, |f i - g i|) + |f a - g a| * B ^ s.card :=
          add_le_add (mul_le_mul (hf a) ih (abs_nonneg _) (by linarith))
            (mul_le_mul_of_nonneg_left hpg (abs_nonneg _))
      _ ≤ B ^ (s.card + 1) * (|f a - g a| + ∑ i ∈ s, |f i - g i|) := by
          rw [pow_succ]
          nlinarith [mul_nonneg (mul_nonneg hp0 (abs_nonneg (f a - g a))) (sub_nonneg.2 hB)]

abbrev CoordinateIndex (k : ℕ) := (Fin k ⊕ Fin k) ⊕ Unit

abbrev CoordinateSpace (k : ℕ) := CoordinateIndex k → ℝ

def rampProduct (u : CoordinateSpace k) : ℝ := ∏ i, clampRamp (u i)

theorem abs_rampProduct_le (u : CoordinateSpace k) :
    |rampProduct u| ≤ 2 ^ Fintype.card (CoordinateIndex k) := by
  rw [rampProduct, Finset.abs_prod]
  calc ∏ i, |clampRamp (u i)| ≤ ∏ _i : CoordinateIndex k, (2 : ℝ) :=
        Finset.prod_le_prod₀ (fun i _ => abs_nonneg _) fun i _ => abs_clampRamp_le _
    _ = 2 ^ Fintype.card (CoordinateIndex k) := by
        rw [Finset.prod_const, Finset.card_univ]

theorem abs_rampProduct_sub_le (u u' : CoordinateSpace k) :
    |rampProduct u' - rampProduct u| ≤
      2 ^ Fintype.card (CoordinateIndex k) * Fintype.card (CoordinateIndex k) * ‖u' - u‖ := by
  have h := abs_prod_sub_prod_le Finset.univ (f := fun i => clampRamp (u' i))
    (g := fun i => clampRamp (u i)) one_le_two (fun i => abs_clampRamp_le _)
    (fun i => abs_clampRamp_le _)
  rw [Finset.card_univ] at h
  refine h.trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc ∑ i, |clampRamp (u' i) - clampRamp (u i)| ≤ ∑ _i : CoordinateIndex k, ‖u' - u‖ :=
        Finset.sum_le_sum fun i _ => (abs_clampRamp_sub_le _ _).trans (by
          rw [← Real.norm_eq_abs, ← Pi.sub_apply]
          exact norm_le_pi_norm (u' - u) i)
    _ = Fintype.card (CoordinateIndex k) * ‖u' - u‖ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem rampProduct_pos {u : CoordinateSpace k} (hu : ∀ i, 0 < u i) : 0 < rampProduct u :=
  Finset.prod_pos fun i _ => clampRamp_pos (hu i)

theorem continuous_rampProduct : Continuous (rampProduct (k := k)) :=
  continuous_finsetProd _ fun i _ => continuous_clampRamp.comp (continuous_apply i)

def coordVector (g : Heis k) : CoordinateSpace k
  | Sum.inl (Sum.inl i) => g.x i
  | Sum.inl (Sum.inr i) => g.y i
  | Sum.inr _ => g.t

theorem continuous_coordVector : Continuous (coordVector (k := k)) := by
  refine continuous_pi fun i => ?_
  rcases i with (i | i) | _
  · exact (continuous_apply i).comp continuous_x
  · exact (continuous_apply i).comp continuous_y
  · exact continuous_t

theorem coordVector_one : coordVector (1 : Heis k) = 0 := by
  funext i
  rcases i with (i | i) | _ <;> rfl

theorem norm_coordVector_sub_le (g g' : Heis k) :
    ‖coordVector g' - coordVector g‖ ≤ ‖coordEquiv k g' - coordEquiv k g‖ := by
  set p : (Fin k → ℝ) × (Fin k → ℝ) := (g'.x - g.x, g'.y - g.y)
  set q : ((Fin k → ℝ) × (Fin k → ℝ)) × ℝ := (p, g'.t - g.t)
  have e : coordEquiv k g' - coordEquiv k g = q := rfl
  have h1 : ‖p‖ ≤ ‖q‖ := norm_fst_le q
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_
  rw [e]
  rcases i with (i | i) | _
  · exact (norm_le_pi_norm (g'.x - g.x) i).trans ((norm_fst_le p).trans h1)
  · exact (norm_le_pi_norm (g'.y - g.y) i).trans ((norm_snd_le p).trans h1)
  · exact norm_snd_le q

theorem norm_coordVector_le (g : Heis k) : ‖coordVector g‖ ≤ ‖coordEquiv k g‖ := by
  have h := norm_coordVector_sub_le 1 g
  rwa [coordVector_one, sub_zero, show coordEquiv k (1 : Heis k) = 0 from rfl, sub_zero] at h

end

end B0197
