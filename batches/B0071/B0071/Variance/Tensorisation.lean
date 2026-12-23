module

public import B0071.Variance.HalfNormal

@[expose] public section

namespace B0071

open MeasureTheory ProbabilityTheory Real Set Filter Topology

noncomputable def coordVariance {N : ℕ} (f : (Fin N → ℝ) → ℝ) (i : Fin N) (x : Fin N → ℝ) : ℝ :=
  ∫ t, f (Function.update x i t) ^ 2 ∂gaussianReal 0 1 -
    (∫ t, f (Function.update x i t) ∂gaussianReal 0 1) ^ 2

theorem integrable_one_add_sq_pow (j : ℕ) :
    Integrable (fun t : ℝ ↦ (1 + t ^ 2) ^ j) (gaussianReal 0 1) :=
  integrable_of_abs_le_gaussianReal (by fun_prop) 1 j fun t ↦ by
    rw [one_mul, abs_of_nonneg (by positivity)]

theorem sq_integral_le {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    {u : α → ℝ} (hu : Integrable u μ) (hu2 : Integrable (fun x ↦ u x ^ 2) μ) :
    (∫ x, u x ∂μ) ^ 2 ≤ ∫ x, u x ^ 2 ∂μ := by
  have h := sq_integral_mul_le (v := fun _ ↦ (1 : ℝ)) hu2 (by simp)
    (by simpa using hu)
  simpa using h

theorem sum_update_sq_le {N : ℕ} (y : Fin N → ℝ) (j : Fin N) (s : ℝ) :
    ∑ l, Function.update y j s l ^ 2 ≤ s ^ 2 + ∑ l, y l ^ 2 := by
  have h : ∀ l, Function.update y j s l ^ 2 ≤ (if l = j then s ^ 2 else 0) + y l ^ 2 := by
    intro l
    by_cases hl : l = j
    · subst hl
      simp only [Function.update_self, ite_true]
      nlinarith [sq_nonneg (y l)]
    · simp only [Function.update_of_ne hl, hl, ite_false, zero_add, le_refl]
  calc ∑ l, Function.update y j s l ^ 2 ≤ ∑ l, ((if l = j then s ^ 2 else 0) + y l ^ 2) :=
        Finset.sum_le_sum fun l _ ↦ h l
    _ = s ^ 2 + ∑ l, y l ^ 2 := by
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
        simp

theorem abs_update_le {N : ℕ} {f : (Fin N → ℝ) → ℝ} {C : ℝ}
    (hC : ∀ x, |f x| ≤ C * (1 + ∑ i, x i ^ 2)) (hC0 : 0 ≤ C) (x : Fin N → ℝ) (i : Fin N)
    (t : ℝ) : |f (Function.update x i t)| ≤ C * (1 + ∑ l, x l ^ 2) * (1 + t ^ 2) := by
  refine (hC _).trans ?_
  have h1 := sum_update_sq_le x i t
  have h2 : 0 ≤ ∑ l, x l ^ 2 := sum_sq_nonneg _
  have h3 : 1 + ∑ l, Function.update x i t l ^ 2 ≤ (1 + ∑ l, x l ^ 2) * (1 + t ^ 2) := by
    nlinarith [sq_nonneg t]
  calc C * (1 + ∑ l, Function.update x i t l ^ 2) ≤ C * ((1 + ∑ l, x l ^ 2) * (1 + t ^ 2)) :=
        mul_le_mul_of_nonneg_left h3 hC0
    _ = C * (1 + ∑ l, x l ^ 2) * (1 + t ^ 2) := by ring

theorem integrable_update {N : ℕ} {f : (Fin N → ℝ) → ℝ} (hf : Measurable f) {C : ℝ}
    (hC : ∀ x, |f x| ≤ C * (1 + ∑ i, x i ^ 2)) (hC0 : 0 ≤ C) (x : Fin N → ℝ) (i : Fin N) :
    Integrable (fun t ↦ f (Function.update x i t)) (gaussianReal 0 1) ∧
      Integrable (fun t ↦ f (Function.update x i t) ^ 2) (gaussianReal 0 1) := by
  have hm : Measurable fun t ↦ f (Function.update x i t) :=
    hf.comp (measurable_update x)
  constructor
  · exact integrable_of_abs_le_gaussianReal hm.aestronglyMeasurable (C * (1 + ∑ l, x l ^ 2)) 1
      fun t ↦ by simpa using abs_update_le hC hC0 x i t
  · refine integrable_of_abs_le_gaussianReal (hm.pow_const 2).aestronglyMeasurable
      ((C * (1 + ∑ l, x l ^ 2)) ^ 2) 2 fun t ↦ ?_
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs, ← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_update_le hC hC0 x i t) 2

theorem coordVariance_nonneg {N : ℕ} {f : (Fin N → ℝ) → ℝ} (hf : Measurable f) {C : ℝ}
    (hC : ∀ x, |f x| ≤ C * (1 + ∑ i, x i ^ 2)) (hC0 : 0 ≤ C) (i : Fin N) (x : Fin N → ℝ) :
    0 ≤ coordVariance f i x := by
  obtain ⟨h1, h2⟩ := integrable_update hf hC hC0 x i
  exact sub_nonneg.2 (sq_integral_le h1 h2)

theorem integral_one_add_sq : ∫ t, (1 + t ^ 2) ∂gaussianReal 0 1 = 2 := by
  have h : Integrable (fun t : ℝ ↦ t ^ 2) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal' (μ := 0) (v := 1) 2 (by simp)).integrable_sq
  rw [integral_add (integrable_const 1) h, integral_const, integral_sq_gaussianReal]
  simp
  norm_num

theorem variance_integral_le {F : ℝ → ℝ → ℝ} (hF : Measurable (Function.uncurry F)) {K : ℝ}
    (hK : ∀ t s, |F t s| ≤ K * ((1 + t ^ 2) * (1 + s ^ 2))) :
    ∫ s, (∫ t, F t s ∂gaussianReal 0 1) ^ 2 ∂gaussianReal 0 1 -
        (∫ s, ∫ t, F t s ∂gaussianReal 0 1 ∂gaussianReal 0 1) ^ 2 ≤
      ∫ t, (∫ s, F t s ^ 2 ∂gaussianReal 0 1 - (∫ s, F t s ∂gaussianReal 0 1) ^ 2)
        ∂gaussianReal 0 1 := by
  set γ := gaussianReal 0 1
  have hK0 : 0 ≤ K := by
    have := hK 0 0
    norm_num at this
    linarith [abs_nonneg (F 0 0)]
  have hP : Integrable (fun t : ℝ ↦ 1 + t ^ 2) γ := by simpa using integrable_one_add_sq_pow 1
  have hP2 : Integrable (fun t : ℝ ↦ (1 + t ^ 2) ^ 2) γ := integrable_one_add_sq_pow 2
  have hFm : ∀ t, Measurable fun s ↦ F t s := fun t ↦
    hF.comp (measurable_const.prodMk measurable_id)
  have hFm' : ∀ s, Measurable fun t ↦ F t s := fun s ↦
    hF.comp (measurable_id.prodMk measurable_const)
  have hI : Integrable (Function.uncurry F) (γ.prod γ) := by
    refine ((hP.mul_prod hP).const_mul K).mono' hF.aestronglyMeasurable
      (ae_of_all _ fun p ↦ ?_)
    rw [Real.norm_eq_abs]
    exact hK p.1 p.2
  have hs1 : ∀ t, Integrable (fun s ↦ F t s) γ := fun t ↦
    (hP.const_mul (K * (1 + t ^ 2))).mono' (hFm t).aestronglyMeasurable
      (ae_of_all _ fun s ↦ by rw [Real.norm_eq_abs, mul_assoc]; exact hK t s)
  have ht1 : ∀ s, Integrable (fun t ↦ F t s) γ := fun s ↦
    (hP.mul_const (K * (1 + s ^ 2))).mono' (hFm' s).aestronglyMeasurable
      (ae_of_all _ fun t ↦ by
        rw [Real.norm_eq_abs]
        calc |F t s| ≤ K * ((1 + t ^ 2) * (1 + s ^ 2)) := hK t s
          _ = (1 + t ^ 2) * (K * (1 + s ^ 2)) := by ring)
  have hs2 : ∀ t, Integrable (fun s ↦ F t s ^ 2) γ := fun t ↦
    (hP2.const_mul ((K * (1 + t ^ 2)) ^ 2)).mono' ((hFm t).pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun s ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs, ← mul_pow]
        refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
        rw [mul_assoc]
        exact hK t s)
  set b : ℝ → ℝ := fun t ↦ ∫ s, F t s ∂γ with hbdef
  set a : ℝ → ℝ := fun s ↦ ∫ t, F t s ∂γ with hadef
  have hbm : Measurable b := (hF.stronglyMeasurable.integral_prod_right).measurable
  have ham : Measurable a := (hF.stronglyMeasurable.integral_prod_left (μ := γ)).measurable
  have hb_le : ∀ t, |b t| ≤ 2 * K * (1 + t ^ 2) := fun t ↦ by
    refine (abs_integral_le_integral_abs).trans ?_
    calc ∫ s, |F t s| ∂γ ≤ ∫ s, K * (1 + t ^ 2) * (1 + s ^ 2) ∂γ :=
          integral_mono (hs1 t).abs (hP.const_mul _) fun s ↦ by
            have := hK t s
            rw [← mul_assoc] at this
            exact this
      _ = 2 * K * (1 + t ^ 2) := by rw [integral_const_mul, integral_one_add_sq]; ring
  have ha_le : ∀ s, |a s| ≤ 2 * K * (1 + s ^ 2) := fun s ↦ by
    refine (abs_integral_le_integral_abs).trans ?_
    calc ∫ t, |F t s| ∂γ ≤ ∫ t, K * (1 + s ^ 2) * (1 + t ^ 2) ∂γ :=
          integral_mono (ht1 s).abs (hP.const_mul _) fun t ↦ by
            have := hK t s
            calc |F t s| ≤ K * ((1 + t ^ 2) * (1 + s ^ 2)) := this
              _ = K * (1 + s ^ 2) * (1 + t ^ 2) := by ring
      _ = 2 * K * (1 + s ^ 2) := by rw [integral_const_mul, integral_one_add_sq]; ring
  have hbi : Integrable b γ := (hP.const_mul (2 * K)).mono' hbm.aestronglyMeasurable
    (ae_of_all _ fun t ↦ by rw [Real.norm_eq_abs]; exact hb_le t)
  have hai : Integrable a γ := (hP.const_mul (2 * K)).mono' ham.aestronglyMeasurable
    (ae_of_all _ fun s ↦ by rw [Real.norm_eq_abs]; exact ha_le s)
  have hb2i : Integrable (fun t ↦ b t ^ 2) γ :=
    (hP2.const_mul ((2 * K) ^ 2)).mono' (hbm.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun t ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs, ← mul_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (by linarith [hb_le t]) 2)
  have ha2i : Integrable (fun s ↦ a s ^ 2) γ :=
    (hP2.const_mul ((2 * K) ^ 2)).mono' (ham.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun s ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs, ← mul_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (by linarith [ha_le s]) 2)
  have he : ∫ s, a s ∂γ = ∫ t, b t ∂γ := (integral_integral_swap hI).symm
  set e := ∫ t, b t ∂γ
  set G : ℝ → ℝ → ℝ := fun t s ↦ (F t s - b t) ^ 2 with hGdef
  have hG_le : ∀ t s, |G t s| ≤ 10 * K ^ 2 * ((1 + t ^ 2) ^ 2 * (1 + s ^ 2) ^ 2) := by
    intro t s
    have h1 := hK t s
    have h2 := hb_le t
    have h3 : 1 ≤ (1 + s ^ 2) ^ 2 := by nlinarith [sq_nonneg s]
    have h4 : 0 ≤ (1 + t ^ 2) ^ 2 := by positivity
    rw [abs_of_nonneg (sq_nonneg _)]
    have hF2 : F t s ^ 2 ≤ K ^ 2 * ((1 + t ^ 2) ^ 2 * (1 + s ^ 2) ^ 2) := by
      rw [← sq_abs]
      calc |F t s| ^ 2 ≤ (K * ((1 + t ^ 2) * (1 + s ^ 2))) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) h1 2
        _ = K ^ 2 * ((1 + t ^ 2) ^ 2 * (1 + s ^ 2) ^ 2) := by ring
    have hb2 : b t ^ 2 ≤ 4 * K ^ 2 * (1 + t ^ 2) ^ 2 := by
      rw [← sq_abs]
      calc |b t| ^ 2 ≤ (2 * K * (1 + t ^ 2)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h2 2
        _ = 4 * K ^ 2 * (1 + t ^ 2) ^ 2 := by ring
    have hb3 : 4 * K ^ 2 * (1 + t ^ 2) ^ 2 ≤ 4 * K ^ 2 * ((1 + t ^ 2) ^ 2 * (1 + s ^ 2) ^ 2) :=
      mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
    nlinarith [sq_nonneg (F t s + b t)]
  have hGm : Measurable (Function.uncurry G) :=
    (hF.sub (hbm.comp measurable_fst)).pow_const 2
  have hGi : Integrable (Function.uncurry G) (γ.prod γ) := by
    refine ((hP2.mul_prod hP2).const_mul (10 * K ^ 2)).mono' hGm.aestronglyMeasurable
      (ae_of_all _ fun p ↦ ?_)
    rw [Real.norm_eq_abs]
    exact hG_le p.1 p.2
  have hG1 : ∀ s, Integrable (fun t ↦ G t s) γ := fun s ↦
    (hP2.mul_const (10 * K ^ 2 * (1 + s ^ 2) ^ 2)).mono'
      (hGm.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
      (ae_of_all _ fun t ↦ by
        rw [Real.norm_eq_abs]
        calc |G t s| ≤ 10 * K ^ 2 * ((1 + t ^ 2) ^ 2 * (1 + s ^ 2) ^ 2) := hG_le t s
          _ = (1 + t ^ 2) ^ 2 * (10 * K ^ 2 * (1 + s ^ 2) ^ 2) := by ring)
  have h1 : ∀ s, (a s - e) ^ 2 ≤ ∫ t, G t s ∂γ := fun s ↦ by
    have ea : a s - e = ∫ t, (F t s - b t) ∂γ := (integral_sub (ht1 s) hbi).symm
    rw [ea]
    exact sq_integral_le ((ht1 s).sub hbi) (hG1 s)
  have h2 : ∫ s, (a s - e) ^ 2 ∂γ = ∫ s, a s ^ 2 ∂γ - e ^ 2 := by
    have ex : ∀ s, (a s - e) ^ 2 = a s ^ 2 - 2 * e * a s + e ^ 2 := fun s ↦ by ring
    simp_rw [ex]
    have i1 : Integrable (fun s ↦ a s ^ 2 - 2 * e * a s) γ := ha2i.sub (hai.const_mul _)
    have i2 : Integrable (fun s ↦ 2 * e * a s) γ := hai.const_mul _
    rw [integral_add i1 (integrable_const _), integral_sub ha2i i2, integral_const_mul,
      integral_const, he]
    simp
    ring
  have h3 : ∫ s, ∫ t, G t s ∂γ ∂γ = ∫ t, (∫ s, F t s ^ 2 ∂γ - b t ^ 2) ∂γ := by
    rw [← integral_integral_swap hGi]
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    have ex : ∀ s, G t s = F t s ^ 2 - 2 * b t * F t s + b t ^ 2 := fun s ↦ by
      simp only [G]
      ring
    simp only [ex]
    have i1 : Integrable (fun s ↦ F t s ^ 2 - 2 * b t * F t s) γ :=
      (hs2 t).sub ((hs1 t).const_mul _)
    have i2 : Integrable (fun s ↦ 2 * b t * F t s) γ := (hs1 t).const_mul _
    rw [integral_add i1 (integrable_const _), integral_sub (hs2 t) i2, integral_const_mul,
      integral_const]
    simp only [probReal_univ, smul_eq_mul, one_mul, hbdef]
    ring
  have h4 : ∫ s, (a s - e) ^ 2 ∂γ ≤ ∫ s, ∫ t, G t s ∂γ ∂γ := by
    refine integral_mono ?_ hGi.integral_prod_right h1
    exact (ha2i.sub (hai.const_mul (2 * e))).add (integrable_const (e ^ 2)) |>.congr
      (ae_of_all _ fun s ↦ by simp only [Pi.add_apply, Pi.sub_apply]; ring)
  calc ∫ s, a s ^ 2 ∂γ - (∫ s, a s ∂γ) ^ 2 = ∫ s, (a s - e) ^ 2 ∂γ := by rw [h2, he]
    _ ≤ ∫ s, ∫ t, G t s ∂γ ∂γ := h4
    _ = _ := h3

theorem measurable_cons_pair (N : ℕ) :
    Measurable fun p : ℝ × (Fin N → ℝ) ↦ (Fin.cons p.1 p.2 : Fin (N + 1) → ℝ) := by
  refine measurable_pi_iff.2 fun i ↦ ?_
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · simpa using measurable_fst
  · simp only [Fin.cons_succ]
    exact (measurable_pi_apply j).comp measurable_snd

theorem measurePreserving_cons (N : ℕ) :
    MeasurePreserving (fun p : ℝ × (Fin N → ℝ) ↦ (Fin.cons p.1 p.2 : Fin (N + 1) → ℝ))
      ((gaussianReal 0 1).prod (gaussianPi N)) (gaussianPi (N + 1)) := by
  refine ⟨measurable_cons_pair N, ?_⟩
  rw [← (measurePreserving_cons_split N).map_eq, Measure.map_map (measurable_cons_pair N)
    (measurePreserving_cons_split N).measurable]
  have e : ((fun p : ℝ × (Fin N → ℝ) ↦ (Fin.cons p.1 p.2 : Fin (N + 1) → ℝ)) ∘
      fun x : Fin (N + 1) → ℝ ↦ (x 0, Fin.tail x)) = id := by
    funext x
    simp [Fin.cons_self_tail]
  rw [e, Measure.map_id]

theorem integral_cons {N : ℕ} {h : (Fin (N + 1) → ℝ) → ℝ} (hm : Measurable h)
    (hi : Integrable h (gaussianPi (N + 1))) :
    ∫ x, h x ∂gaussianPi (N + 1) =
      ∫ y, ∫ t, h (Fin.cons t y) ∂gaussianReal 0 1 ∂gaussianPi N := by
  have hi' : Integrable (fun x : Fin (N + 1) → ℝ ↦
      (fun p : ℝ × (Fin N → ℝ) ↦ h (Fin.cons p.1 p.2)) (x 0, Fin.tail x)) (gaussianPi (N + 1)) :=
    hi.congr (ae_of_all _ fun x ↦ by simp [Fin.cons_self_tail])
  have := integral_cons_split (hm.comp (measurable_cons_pair N)) hi'
  simpa [Fin.cons_self_tail] using this

theorem variance_le_sum_coordVariance : ∀ (N : ℕ) (f : (Fin N → ℝ) → ℝ) (C : ℝ), Measurable f →
    (∀ x, |f x| ≤ C * (1 + ∑ i, x i ^ 2)) → ∀ B : Fin N → (Fin N → ℝ) → ℝ,
    (∀ i, Measurable (B i)) → (∀ i, Integrable (B i) (gaussianPi N)) →
    (∀ i, ∀ᵐ x ∂gaussianPi N, coordVariance f i x ≤ B i x) →
    ∫ x, f x ^ 2 ∂gaussianPi N - (∫ x, f x ∂gaussianPi N) ^ 2 ≤
      ∑ i, ∫ x, B i x ∂gaussianPi N
  | 0, f, _, _, _, _, _, _, _ => by
    have hc : ∀ x : Fin 0 → ℝ, f x = f 0 := fun x ↦ by rw [Subsingleton.elim x 0]
    simp [hc]
  | N + 1, f, C, hf, hC, B, hBm, hBi, hB => by
    set γ := gaussianReal 0 1
    have hC0 : 0 ≤ C := by
      have := hC 0
      simp at this
      linarith [abs_nonneg (f 0)]
    have hcm := measurable_cons_pair N
    have hP : Integrable (fun t : ℝ ↦ 1 + t ^ 2) γ := by simpa using integrable_one_add_sq_pow 1
    have hsum : ∀ (t : ℝ) (y : Fin N → ℝ),
        ∑ i, (Fin.cons t y : Fin (N + 1) → ℝ) i ^ 2 = t ^ 2 + ∑ j, y j ^ 2 := fun t y ↦ by
      simp [Fin.sum_univ_succ]
    have hF : Measurable fun p : ℝ × (Fin N → ℝ) ↦ f (Fin.cons p.1 p.2) := hf.comp hcm
    have hfC' : ∀ t y, |f (Fin.cons t y)| ≤ C * (1 + ∑ j, y j ^ 2) * (1 + t ^ 2) := by
      intro t y
      refine (hC _).trans ?_
      rw [hsum]
      have hS : 0 ≤ ∑ j, y j ^ 2 := sum_sq_nonneg _
      have : 1 + (t ^ 2 + ∑ j, y j ^ 2) ≤ (1 + ∑ j, y j ^ 2) * (1 + t ^ 2) := by
        nlinarith [sq_nonneg t]
      calc C * (1 + (t ^ 2 + ∑ j, y j ^ 2)) ≤ C * ((1 + ∑ j, y j ^ 2) * (1 + t ^ 2)) :=
            mul_le_mul_of_nonneg_left this hC0
        _ = C * (1 + ∑ j, y j ^ 2) * (1 + t ^ 2) := by ring
    set g : (Fin N → ℝ) → ℝ := fun y ↦ ∫ t, f (Fin.cons t y) ∂γ with hgdef
    have hgm : Measurable g := (hF.stronglyMeasurable.integral_prod_left' (μ := γ)).measurable
    have hgC : ∀ y, |g y| ≤ 2 * C * (1 + ∑ j, y j ^ 2) := fun y ↦ by
      have hm : Measurable fun t ↦ f (Fin.cons t y) :=
        hF.comp (measurable_id.prodMk measurable_const)
      refine (abs_integral_le_integral_abs).trans ?_
      calc ∫ t, |f (Fin.cons t y)| ∂γ ≤ ∫ t, C * (1 + ∑ j, y j ^ 2) * (1 + t ^ 2) ∂γ :=
            integral_mono ((hP.const_mul _).mono' hm.aestronglyMeasurable
              (ae_of_all _ fun t ↦ by rw [Real.norm_eq_abs]; exact hfC' t y)).abs
              (hP.const_mul _) fun t ↦ hfC' t y
        _ = 2 * C * (1 + ∑ j, y j ^ 2) := by
            rw [integral_const_mul, integral_one_add_sq]
            ring
    set B' : Fin N → (Fin N → ℝ) → ℝ := fun j y ↦ ∫ t, B j.succ (Fin.cons t y) ∂γ
    have hBc : ∀ i, Integrable (fun p : ℝ × (Fin N → ℝ) ↦ B i (Fin.cons p.1 p.2))
        (γ.prod (gaussianPi N)) := fun i ↦
      (measurePreserving_cons N).integrable_comp_of_integrable (hBi i)
    have hB'm : ∀ j, Measurable (B' j) := fun j ↦
      ((((hBm j.succ).comp hcm).stronglyMeasurable.integral_prod_left' (μ := γ))).measurable
    have hB'i : ∀ j, Integrable (B' j) (gaussianPi N) := fun j ↦ (hBc j.succ).integral_prod_right
    have hB' : ∀ j, ∀ᵐ y ∂gaussianPi N, coordVariance g j y ≤ B' j y := by
      intro j
      have h1 : ∀ᵐ p ∂γ.prod (gaussianPi N), coordVariance f j.succ (Fin.cons p.1 p.2) ≤
          B j.succ (Fin.cons p.1 p.2) :=
        (measurePreserving_cons N).quasiMeasurePreserving.ae (hB j.succ)
      have h2 : ∀ᵐ q ∂(gaussianPi N).prod γ, coordVariance f j.succ (Fin.cons q.2 q.1) ≤
          B j.succ (Fin.cons q.2 q.1) :=
        (Measure.measurePreserving_swap (μ := gaussianPi N) (ν := γ)).quasiMeasurePreserving.ae h1
      filter_upwards [Measure.ae_ae_of_ae_prod h2, (hBc j.succ).prod_left_ae] with y hy hyi
      have hFm : Measurable (Function.uncurry fun t s ↦ f (Fin.cons t (Function.update y j s))) :=
        hf.comp (hcm.comp (measurable_fst.prodMk ((measurable_update y).comp measurable_snd)))
      have hK : ∀ t s, |f (Fin.cons t (Function.update y j s))| ≤
          C * (1 + ∑ l, y l ^ 2) * ((1 + t ^ 2) * (1 + s ^ 2)) := by
        intro t s
        refine (hC _).trans ?_
        rw [hsum]
        have h3 := sum_update_sq_le y j s
        have hS : 0 ≤ ∑ l, y l ^ 2 := sum_sq_nonneg _
        have h4 : 1 + (t ^ 2 + ∑ l, Function.update y j s l ^ 2) ≤
            (1 + ∑ l, y l ^ 2) * ((1 + t ^ 2) * (1 + s ^ 2)) := by
          nlinarith [sq_nonneg t, sq_nonneg s, mul_nonneg (sq_nonneg t) (sq_nonneg s),
            mul_nonneg hS (sq_nonneg t), mul_nonneg hS (sq_nonneg s),
            mul_nonneg hS (mul_nonneg (sq_nonneg t) (sq_nonneg s))]
        calc C * (1 + (t ^ 2 + ∑ l, Function.update y j s l ^ 2)) ≤
            C * ((1 + ∑ l, y l ^ 2) * ((1 + t ^ 2) * (1 + s ^ 2))) :=
              mul_le_mul_of_nonneg_left h4 hC0
          _ = C * (1 + ∑ l, y l ^ 2) * ((1 + t ^ 2) * (1 + s ^ 2)) := by ring
      have hv := variance_integral_le hFm hK
      have e2 : ∀ t, coordVariance f j.succ (Fin.cons t y) =
          ∫ s, f (Fin.cons t (Function.update y j s)) ^ 2 ∂γ -
            (∫ s, f (Fin.cons t (Function.update y j s)) ∂γ) ^ 2 := fun t ↦ by
        simp only [coordVariance, Fin.cons_update]
        rfl
      calc coordVariance g j y ≤ ∫ t, coordVariance f j.succ (Fin.cons t y) ∂γ := by
            simp_rw [e2]
            exact hv
        _ ≤ B' j y := integral_mono_of_nonneg
            (ae_of_all _ fun t ↦ coordVariance_nonneg hf hC hC0 _ _) hyi hy
    have hIH := variance_le_sum_coordVariance N g (2 * C) hgm hgC B' hB'm hB'i hB'
    have hf1 : Integrable f (gaussianPi (N + 1)) :=
      integrable_of_abs_le hf.aestronglyMeasurable C 1 (by simpa using hC)
    have hf2 : Integrable (fun x ↦ f x ^ 2) (gaussianPi (N + 1)) :=
      integrable_of_abs_le (hf.pow_const 2).aestronglyMeasurable (C ^ 2) 2 fun x ↦ by
        rw [abs_of_nonneg (sq_nonneg _), ← sq_abs, ← mul_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (hC x) 2
    have hsq1 : ∫ x, f x ^ 2 ∂gaussianPi (N + 1) =
        ∫ y, (∫ t, f (Fin.cons t y) ^ 2 ∂γ) ∂gaussianPi N := integral_cons (hf.pow_const 2) hf2
    have hsq2 : ∫ x, f x ∂gaussianPi (N + 1) = ∫ y, g y ∂gaussianPi N := integral_cons hf hf1
    have hc2 : Integrable (fun p : ℝ × (Fin N → ℝ) ↦ f (Fin.cons p.1 p.2) ^ 2)
        (γ.prod (gaussianPi N)) :=
      (measurePreserving_cons N).integrable_comp_of_integrable hf2
    have hQi1 : Integrable (fun y ↦ ∫ t, f (Fin.cons t y) ^ 2 ∂γ) (gaussianPi N) :=
      hc2.integral_prod_right
    have hg2i : Integrable (fun y ↦ g y ^ 2) (gaussianPi N) :=
      integrable_of_abs_le (hgm.pow_const 2).aestronglyMeasurable ((2 * C) ^ 2) 2 fun y ↦ by
        rw [abs_of_nonneg (sq_nonneg _), ← sq_abs, ← mul_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (hgC y) 2
    have hQ : ∀ x : Fin (N + 1) → ℝ, coordVariance f 0 x =
        (fun y ↦ ∫ t, f (Fin.cons t y) ^ 2 ∂γ - g y ^ 2) (Fin.tail x) := fun x ↦ by
      have hu : ∀ t, Function.update x 0 t = Fin.cons t (Fin.tail x) := fun t ↦ by
        conv_lhs => rw [← Fin.cons_self_tail x]
        rw [Fin.update_cons_zero]
      simp only [coordVariance, hu]
      rfl
    have hint0 : ∫ x, coordVariance f 0 x ∂gaussianPi (N + 1) =
        ∫ y, (∫ t, f (Fin.cons t y) ^ 2 ∂γ) ∂gaussianPi N - ∫ y, g y ^ 2 ∂gaussianPi N := by
      simp_rw [hQ]
      rw [integral_comp_of_measurePreserving (measurePreserving_tail N)
        (g := fun y ↦ ∫ t, f (Fin.cons t y) ^ 2 ∂γ - g y ^ 2)
        (hQi1.sub hg2i).aestronglyMeasurable, integral_sub hQi1 hg2i]
    have h0 : ∫ x, coordVariance f 0 x ∂gaussianPi (N + 1) ≤ ∫ x, B 0 x ∂gaussianPi (N + 1) :=
      integral_mono_of_nonneg (ae_of_all _ fun x ↦ coordVariance_nonneg hf hC hC0 0 x)
        (hBi 0) (hB 0)
    have hB'eq : ∀ j, ∫ y, B' j y ∂gaussianPi N = ∫ x, B j.succ x ∂gaussianPi (N + 1) :=
      fun j ↦ (integral_cons (hBm j.succ) (hBi j.succ)).symm
    rw [Fin.sum_univ_succ, hsq1, hsq2]
    simp only [← hB'eq]
    linarith [h0, hIH, hint0]

end B0071
