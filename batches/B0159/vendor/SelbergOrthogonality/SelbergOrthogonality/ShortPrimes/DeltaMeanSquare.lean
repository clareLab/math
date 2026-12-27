module

public import SelbergOrthogonality.ShortPrimes.ZeroSum
public import SelbergOrthogonality.ShortPrimes.ContinuousSchur

@[expose] public section

noncomputable section

open Complex MeasureTheory Finset

namespace Selberg.ShortPrimes

theorem sum_sum_mul_le {ι : Type*} (s : Finset ι) (u w : ι → ℝ) (K : ι → ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hK : ∀ i ∈ s, ∀ j ∈ s, 0 ≤ K i j) (hsym : ∀ i j, K i j = K j i) :
    ∑ i ∈ s, ∑ j ∈ s, w i * w j * (u i * u j) * K i j ≤
      ∑ i ∈ s, w i * u i ^ 2 * ∑ j ∈ s, w j * K i j := by
  have h1 : ∀ i ∈ s, ∀ j ∈ s, w i * w j * (u i * u j) * K i j ≤
      (w i * w j * u i ^ 2 * K i j + w i * w j * u j ^ 2 * K i j) / 2 := by
    intro i hi j hj
    have hc : 0 ≤ w i * w j * K i j := mul_nonneg (mul_nonneg (hw i hi) (hw j hj)) (hK i hi j hj)
    have := mul_le_mul_of_nonneg_left (two_mul_le_add_sq (u i) (u j)) hc
    nlinarith
  have hswap : ∑ i ∈ s, ∑ j ∈ s, w i * w j * u j ^ 2 * K i j =
      ∑ i ∈ s, ∑ j ∈ s, w i * w j * u i ^ 2 * K i j := by
    rw [Finset.sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [hsym]
    ring
  calc _ ≤ ∑ i ∈ s, ∑ j ∈ s, (w i * w j * u i ^ 2 * K i j + w i * w j * u j ^ 2 * K i j) / 2 :=
        sum_le_sum fun i hi => sum_le_sum fun j hj => h1 i hi j hj
    _ = (∑ i ∈ s, ∑ j ∈ s, w i * w j * u i ^ 2 * K i j +
          ∑ i ∈ s, ∑ j ∈ s, w i * w j * u j ^ 2 * K i j) / 2 := by
        rw [← sum_add_distrib, sum_div]
        refine sum_congr rfl fun i _ => ?_
        rw [← sum_add_distrib, sum_div]
    _ = ∑ i ∈ s, ∑ j ∈ s, w i * w j * u i ^ 2 * K i j := by rw [hswap]; ring
    _ = _ := by
        refine sum_congr rfl fun i _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun j _ => ?_
        ring

theorem integral_zeroSum_sq_le {W : Multiset ℂ} {N : ℝ}
    (hN : ∀ τ : ℝ, ((W.filter fun ρ => |ρ.im - τ| ≤ 1 / 2).card : ℝ) ≤ N)
    (hre : ∀ ρ ∈ W, ρ.re = 1 / 2) {A B : ℝ} (hA : 0 < A) (hAB : A ≤ B) (a : ℂ → ℂ) :
    ∫ x in A..B, ‖(W.map fun ρ => a ρ * (x : ℂ) ^ ρ).sum‖ ^ 2 ≤
      8 * B * B * (18 * N) * (W.map fun ρ => ‖a ρ‖ ^ 2).sum := by
  classical
  have hN0 : 0 ≤ N := le_trans (Nat.cast_nonneg _) (hN 0)
  set s := W.toFinset with hs
  set c : ℂ → ℂ := fun ρ => (W.count ρ : ℂ) * a ρ with hc
  have hρ : ∀ ρ ∈ s, ρ = ((1 / 2 : ℝ) : ℂ) + (ρ.im : ℂ) * I := by
    intro ρ hρ
    apply Complex.ext <;> simp [hre ρ (Multiset.mem_toFinset.mp hρ)]
  have hsum : ∀ x : ℝ, (W.map fun ρ => a ρ * (x : ℂ) ^ ρ).sum =
      ∑ ρ ∈ s, c ρ * (x : ℂ) ^ (((1 / 2 : ℝ) : ℂ) + (ρ.im : ℂ) * I) := by
    intro x
    rw [Finset.sum_multiset_map_count]
    refine sum_congr rfl fun ρ hρs => ?_
    rw [nsmul_eq_mul, ← hρ ρ hρs, hc]
    ring
  simp_rw [hsum]
  refine (integral_normSq_sum_le hA hAB (by norm_num : (0 : ℝ) ≤ 1 / 2) s c
    (fun ρ => ρ.im)).trans ?_
  have hB1 : B ^ (2 * (1 / 2 : ℝ)) = B := by norm_num
  rw [hB1]
  have hB : 0 ≤ 8 * B * B := by nlinarith
  have hcn : ∀ ρ, ‖c ρ‖ = (W.count ρ : ℝ) * ‖a ρ‖ := fun ρ => by
    rw [hc, norm_mul, Complex.norm_natCast]
  have e1 : ∑ j ∈ s, ∑ k ∈ s, ‖c j‖ * ‖c k‖ / (1 + (j.im - k.im) ^ 2) =
      ∑ j ∈ s, ∑ k ∈ s, (W.count j : ℝ) * (W.count k : ℝ) * (‖a j‖ * ‖a k‖) *
        (1 + (j.im - k.im) ^ 2)⁻¹ := by
    refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
    rw [hcn, hcn, div_eq_mul_inv]
    ring
  have e2 := sum_sum_mul_le s (fun ρ => ‖a ρ‖) (fun ρ => (W.count ρ : ℝ))
    (fun j k : ℂ => (1 + (j.im - k.im) ^ 2)⁻¹) (fun _ _ => Nat.cast_nonneg _)
    (fun _ _ _ _ => by positivity) (fun j k => by ring_nf)
  have e3 : ∀ j : ℂ, ∑ k ∈ s, (W.count k : ℝ) * (1 + (j.im - k.im) ^ 2)⁻¹ ≤ 18 * N := by
    intro j
    have := sum_kern_window_le hN j.im
    rw [Finset.sum_multiset_map_count] at this
    simpa [nsmul_eq_mul] using this
  have e4 : ∑ j ∈ s, (W.count j : ℝ) * ‖a j‖ ^ 2 *
      ∑ k ∈ s, (W.count k : ℝ) * (1 + (j.im - k.im) ^ 2)⁻¹ ≤
      ∑ j ∈ s, (W.count j : ℝ) * ‖a j‖ ^ 2 * (18 * N) :=
    sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (e3 j) (by positivity)
  have e5 : ∑ j ∈ s, (W.count j : ℝ) * ‖a j‖ ^ 2 * (18 * N) =
      18 * N * (W.map fun ρ => ‖a ρ‖ ^ 2).sum := by
    rw [Finset.sum_multiset_map_count, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [nsmul_eq_mul]
    ring
  rw [e1]
  calc 8 * B * B * ∑ j ∈ s, ∑ k ∈ s, (W.count j : ℝ) * (W.count k : ℝ) * (‖a j‖ * ‖a k‖) *
        (1 + (j.im - k.im) ^ 2)⁻¹
      ≤ 8 * B * B * (18 * N * (W.map fun ρ => ‖a ρ‖ ^ 2).sum) :=
        mul_le_mul_of_nonneg_left (e2.trans (e4.trans e5.le)) hB
    _ = _ := by ring

theorem min_sq_le_two_div {δ t r : ℝ} (hδ : 0 < δ) (hr : 0 < r) (htr : |t| ≤ r) :
    min δ r⁻¹ ^ 2 ≤ 2 * δ ^ 2 / (1 + δ ^ 2 * t ^ 2) := by
  set m := min δ r⁻¹ with hm
  have hm0 : 0 ≤ m := le_min hδ.le (inv_nonneg.mpr hr.le)
  have h1 : m ≤ δ := min_le_left _ _
  have h2 : m * r ≤ 1 := by
    calc m * r ≤ r⁻¹ * r := mul_le_mul_of_nonneg_right (min_le_right _ _) hr.le
      _ = 1 := inv_mul_cancel₀ hr.ne'
  have h3 : m * |t| ≤ 1 := (mul_le_mul_of_nonneg_left htr hm0).trans h2
  have h4 : m ^ 2 * t ^ 2 ≤ 1 := by
    have := pow_le_pow_left₀ (by positivity) h3 2
    rw [mul_pow, sq_abs] at this
    linarith
  rw [le_div_iff₀ (by positivity)]
  have h5 : m ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ hm0 h1 2
  nlinarith

theorem integral_two_div_le {δ T : ℝ} (hδ : 0 < δ) :
    ∫ t in -T..T, 2 * δ ^ 2 / (1 + δ ^ 2 * t ^ 2) ≤ 2 * Real.pi * δ := by
  have e : ∀ t : ℝ, 2 * δ ^ 2 / (1 + δ ^ 2 * t ^ 2) = 2 * δ ^ 2 * (1 + (δ * t) ^ 2)⁻¹ := by
    intro t
    rw [div_eq_mul_inv, mul_pow]
  simp_rw [e]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left (fun u => (1 + u ^ 2)⁻¹) hδ.ne',
    integral_inv_one_add_sq, smul_eq_mul]
  have h1 := Real.arctan_lt_pi_div_two (δ * T)
  have h2 := Real.neg_pi_div_two_lt_arctan (δ * -T)
  have h3 : Real.arctan (δ * T) - Real.arctan (δ * -T) ≤ Real.pi := by linarith
  calc 2 * δ ^ 2 * (δ⁻¹ * (Real.arctan (δ * T) - Real.arctan (δ * -T)))
      = 2 * δ * (Real.arctan (δ * T) - Real.arctan (δ * -T)) := by
        field_simp
    _ ≤ 2 * δ * Real.pi := by gcongr
    _ = 2 * Real.pi * δ := by ring

theorem norm_quarter_pos (t : ℝ) : 0 < ‖((1 / 4 : ℝ) : ℂ) + t * I‖ := by
  refine norm_pos_iff.mpr fun h => ?_
  have := congrArg Complex.re h
  simp at this

theorem abs_le_norm_quarter (t : ℝ) : |t| ≤ ‖((1 / 4 : ℝ) : ℂ) + t * I‖ := by
  have := abs_im_le_norm (((1 / 4 : ℝ) : ℂ) + t * I)
  simpa using this

theorem norm_mul_cpow_sub_one_le {δ D C : ℝ} (hδ : 0 < δ) (hδD : δ ≤ D) {s z : ℂ}
    (hs0 : 0 ≤ s.re) (hs1 : s.re ≤ 1) (hr : 0 < ‖s‖) (hz : ‖z‖ ≤ C / ‖s‖) :
    ‖z * (((1 + δ : ℝ) : ℂ) ^ s - 1)‖ ≤ C * (2 + D) * min δ ‖s‖⁻¹ := by
  have hC : 0 ≤ C := by
    by_contra h
    push Not at h
    have : C / ‖s‖ < 0 := div_neg_of_neg_of_pos h hr
    linarith [norm_nonneg z]
  have hcp := norm_cpow_sub_one_le hδ.le hs0 hs1
  rw [norm_mul]
  have hmin : min (‖s‖ * δ) 1 / ‖s‖ = min δ ‖s‖⁻¹ := by
    rw [← min_div_div_right hr.le, mul_div_cancel_left₀ _ hr.ne', one_div]
  calc ‖z‖ * ‖((1 + δ : ℝ) : ℂ) ^ s - 1‖ ≤ C / ‖s‖ * ((2 + δ) * min (‖s‖ * δ) 1) :=
        mul_le_mul hz hcp (norm_nonneg _) (by positivity)
    _ = C * (2 + δ) * (min (‖s‖ * δ) 1 / ‖s‖) := by ring
    _ ≤ C * (2 + D) * (min (‖s‖ * δ) 1 / ‖s‖) := by
        gcongr
    _ = C * (2 + D) * min δ ‖s‖⁻¹ := by rw [hmin]

theorem integral_line_sq_le {T δ D Cg : ℝ} (hT : 0 ≤ T) (hδ : 0 < δ) (hδD : δ ≤ D)
    {g : ℝ → ℂ} (hgc : Continuous g)
    (hg : ∀ t ∈ Set.Icc (-T) T, ‖g t‖ ≤ Cg / ‖((1 / 4 : ℝ) : ℂ) + t * I‖) :
    ∫ t in -T..T, ‖g t * (((1 + δ : ℝ) : ℂ) ^ (((1 / 4 : ℝ) : ℂ) + t * I) - 1)‖ ^ 2 ≤
      Cg ^ 2 * (2 + D) ^ 2 * (2 * Real.pi * δ) := by
  have hy : (0 : ℝ) < 1 + δ := by linarith
  have hcont : Continuous fun t : ℝ =>
      ‖g t * (((1 + δ : ℝ) : ℂ) ^ (((1 / 4 : ℝ) : ℂ) + t * I) - 1)‖ ^ 2 :=
    ((hgc.mul ((Continuous.const_cpow (continuous_const.add
      ((continuous_ofReal).mul continuous_const))
      (Or.inl (ofReal_ne_zero.mpr hy.ne'))).sub continuous_const)).norm).pow 2
  have hmaj : Continuous fun t : ℝ => Cg ^ 2 * (2 + D) ^ 2 * (2 * δ ^ 2 / (1 + δ ^ 2 * t ^ 2)) :=
    continuous_const.mul (continuous_const.div (continuous_const.add
      (continuous_const.mul (continuous_id.pow 2))) fun t => by positivity)
  have hTT : -T ≤ T := by linarith
  calc _ ≤ ∫ t in -T..T, Cg ^ 2 * (2 + D) ^ 2 * (2 * δ ^ 2 / (1 + δ ^ 2 * t ^ 2)) := by
        refine intervalIntegral.integral_mono_on hTT (hcont.intervalIntegrable _ _)
          (hmaj.intervalIntegrable _ _) fun t ht => ?_
        have hs0 : (0 : ℝ) ≤ (((1 / 4 : ℝ) : ℂ) + t * I).re := by norm_num
        have hs1 : (((1 / 4 : ℝ) : ℂ) + t * I).re ≤ 1 := by norm_num
        have h1 := norm_mul_cpow_sub_one_le hδ hδD hs0 hs1 (norm_quarter_pos t) (hg t ht)
        have h2 := min_sq_le_two_div hδ (norm_quarter_pos t) (abs_le_norm_quarter t)
        have h3 := pow_le_pow_left₀ (norm_nonneg _) h1 2
        calc _ ≤ (Cg * (2 + D) * min δ ‖((1 / 4 : ℝ) : ℂ) + t * I‖⁻¹) ^ 2 := h3
          _ = Cg ^ 2 * (2 + D) ^ 2 * min δ ‖((1 / 4 : ℝ) : ℂ) + t * I‖⁻¹ ^ 2 := by ring
          _ ≤ _ := by gcongr
    _ = Cg ^ 2 * (2 + D) ^ 2 * ∫ t in -T..T, 2 * δ ^ 2 / (1 + δ ^ 2 * t ^ 2) :=
        intervalIntegral.integral_const_mul _ _
    _ ≤ _ := by gcongr; exact integral_two_div_le hδ

theorem continuousOn_integral_cpow {G : ℝ → ℂ} (hG : Continuous G) (T σ : ℝ) {a : ℝ}
    (ha : 0 < a) :
    ContinuousOn (fun x : ℝ => ∫ t in -T..T, G t * (x : ℂ) ^ ((σ : ℂ) + t * I)) (Set.Ici a) := by
  have hc : Continuous fun x : ℝ =>
      ∫ t in -T..T, G t * ((max x a : ℝ) : ℂ) ^ ((σ : ℂ) + t * I) := by
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun x t => G t * ((max x a : ℝ) : ℂ) ^ ((σ : ℂ) + t * I)) ?_ _ _
    refine (hG.comp continuous_snd).mul (Continuous.cpow ?_ ?_ ?_)
    · exact continuous_ofReal.comp (continuous_fst.max continuous_const)
    · exact continuous_const.add ((continuous_ofReal.comp continuous_snd).mul continuous_const)
    · exact fun p => ofReal_mem_slitPlane.mpr (lt_max_of_lt_right ha)
  refine hc.continuousOn.congr fun x hx => ?_
  simp only
  rw [max_eq_left (Set.mem_Ici.mp hx)]

theorem continuousOn_zeroSum (W : Multiset ℂ) (b : ℂ → ℂ) :
    ContinuousOn (fun x : ℝ => (W.map fun ρ => b ρ * (x : ℂ) ^ ρ).sum) (Set.Ioi 0) := by
  induction W using Multiset.induction_on with
  | empty => simpa using continuousOn_const
  | cons ρ W ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons]
    refine ContinuousOn.add (fun x hx => ?_) ih
    exact (continuousAt_const.mul (continuousAt_ofReal_cpow_const x ρ
      (Or.inr (Set.mem_Ioi.mp hx).ne'))).continuousWithinAt

theorem norm_add_three_sq_le (u v w : ℂ) : ‖u + v + w‖ ^ 2 ≤ 3 * ‖u‖ ^ 2 + 3 * ‖v‖ ^ 2 + 3 * ‖w‖ ^ 2 := by
  have h1 := norm_add_le (u + v) w
  have h2 := norm_add_le u v
  have h3 : ‖u + v + w‖ ≤ ‖u‖ + ‖v‖ + ‖w‖ := by linarith
  have h4 := pow_le_pow_left₀ (norm_nonneg _) h3 2
  nlinarith [sq_nonneg (‖u‖ - ‖v‖), sq_nonneg (‖v‖ - ‖w‖), sq_nonneg (‖u‖ - ‖w‖)]

theorem integral_delta_sq_le {E : ℝ → ℝ} {a b D δ T N Cz Cg Cr : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hδ : 0 < δ) (hδD : δ ≤ D) (hT : 0 ≤ T) {W : Multiset ℂ}
    (hN : ∀ τ : ℝ, ((W.filter fun ρ => |ρ.im - τ| ≤ 1 / 2).card : ℝ) ≤ N)
    (hre : ∀ ρ ∈ W, ρ.re = 1 / 2) {m : ℂ → ℂ} (hm : ∀ ρ ∈ W, ‖m ρ‖ ≤ Cz / ‖ρ‖)
    {g : ℝ → ℂ} (hgc : Continuous g)
    (hg : ∀ t ∈ Set.Icc (-T) T, ‖g t‖ ≤ Cg / ‖((1 / 4 : ℝ) : ℂ) + t * I‖)
    {R : ℝ → ℂ} (hR : ∀ x ∈ Set.Icc a ((1 + D) * b), ‖R x‖ ≤ Cr)
    (hdec : ∀ x ∈ Set.Icc a ((1 + D) * b), (E x : ℂ) =
      (W.map fun ρ => m ρ * (x : ℂ) ^ ρ).sum +
        (∫ t in -T..T, g t * (x : ℂ) ^ (((1 / 4 : ℝ) : ℂ) + t * I)) + R x)
    (hint : IntervalIntegrable (fun x => (E ((1 + δ) * x) - E x) ^ 2) volume a b) :
    ∫ x in a..b, (E ((1 + δ) * x) - E x) ^ 2 ≤
      3 * (8 * b * b * (18 * N) * (Cz ^ 2 * (2 + D) ^ 2 * (2 * N * (9 * δ + δ ^ 2)))) +
      3 * (8 * b ^ (2 * (1 / 4 : ℝ)) * b * Real.pi * (Cg ^ 2 * (2 + D) ^ 2 * (2 * Real.pi * δ))) +
      3 * ((b - a) * (2 * Cr) ^ 2) := by
  have hy : (0 : ℝ) < 1 + δ := by linarith
  have hy0 : (((1 + δ : ℝ)) : ℂ) ≠ 0 := ofReal_ne_zero.mpr hy.ne'
  set am : ℂ → ℂ := fun ρ => m ρ * (((1 + δ : ℝ) : ℂ) ^ ρ - 1) with ham
  set G : ℝ → ℂ := fun t => g t * (((1 + δ : ℝ) : ℂ) ^ (((1 / 4 : ℝ) : ℂ) + t * I) - 1) with hG
  have hexp : Continuous fun t : ℝ => ((1 / 4 : ℝ) : ℂ) + t * I :=
    continuous_const.add (continuous_ofReal.mul continuous_const)
  have hGc : Continuous G :=
    hgc.mul ((Continuous.const_cpow hexp (Or.inl hy0)).sub continuous_const)
  set Zd : ℝ → ℂ := fun x => (W.map fun ρ => am ρ * (x : ℂ) ^ ρ).sum with hZd
  set Vd : ℝ → ℂ := fun x => ∫ t in -T..T, G t * (x : ℂ) ^ (((1 / 4 : ℝ) : ℂ) + t * I) with hVd
  have hpt : ∀ x ∈ Set.Icc a b, (E ((1 + δ) * x) - E x) ^ 2 ≤
      3 * ‖Zd x‖ ^ 2 + 3 * ‖Vd x‖ ^ 2 + 3 * (2 * Cr) ^ 2 := by
    intro x hx
    have hx0 : 0 < x := ha.trans_le hx.1
    have hD : 0 ≤ D := hδ.le.trans hδD
    have hxb : x ≤ (1 + D) * b := by nlinarith [hx.2]
    have hm1 : x ∈ Set.Icc a ((1 + D) * b) := ⟨hx.1, hxb⟩
    have hm2 : (1 + δ) * x ∈ Set.Icc a ((1 + D) * b) := by
      constructor
      · nlinarith [hx.1]
      · have : (1 + δ) * x ≤ (1 + D) * x := by nlinarith
        nlinarith [hx.2]
    have hZ : (W.map fun ρ => m ρ * (((1 + δ) * x : ℝ) : ℂ) ^ ρ).sum -
        (W.map fun ρ => m ρ * (x : ℂ) ^ ρ).sum = Zd x := by
      rw [← Multiset.sum_map_sub, hZd]
      congr 1
      refine Multiset.map_congr rfl fun ρ _ => ?_
      rw [ofReal_mul, mul_cpow_ofReal_nonneg hy.le hx0.le, ham]
      ring
    have hc1 : Continuous fun t : ℝ =>
        g t * (((1 + δ) * x : ℝ) : ℂ) ^ (((1 / 4 : ℝ) : ℂ) + t * I) :=
      hgc.mul (Continuous.const_cpow hexp (Or.inl (ofReal_ne_zero.mpr (by positivity))))
    have hc2 : Continuous fun t : ℝ => g t * (x : ℂ) ^ (((1 / 4 : ℝ) : ℂ) + t * I) :=
      hgc.mul (Continuous.const_cpow hexp (Or.inl (ofReal_ne_zero.mpr hx0.ne')))
    have hV : (∫ t in -T..T, g t * (((1 + δ) * x : ℝ) : ℂ) ^ (((1 / 4 : ℝ) : ℂ) + t * I)) -
        (∫ t in -T..T, g t * (x : ℂ) ^ (((1 / 4 : ℝ) : ℂ) + t * I)) = Vd x := by
      rw [← intervalIntegral.integral_sub (hc1.intervalIntegrable _ _)
        (hc2.intervalIntegrable _ _), hVd]
      refine intervalIntegral.integral_congr fun t _ => ?_
      simp only [hG]
      rw [ofReal_mul, mul_cpow_ofReal_nonneg hy.le hx0.le]
      ring
    have hdiff : ((E ((1 + δ) * x) - E x : ℝ) : ℂ) = Zd x + Vd x + (R ((1 + δ) * x) - R x) := by
      push_cast
      rw [hdec _ hm2, hdec _ hm1, ← hZ, ← hV]
      ring
    have hRd : ‖R ((1 + δ) * x) - R x‖ ≤ 2 * Cr := by
      have := norm_sub_le (R ((1 + δ) * x)) (R x)
      linarith [hR _ hm1, hR _ hm2]
    have hsq : (E ((1 + δ) * x) - E x) ^ 2 = ‖((E ((1 + δ) * x) - E x : ℝ) : ℂ)‖ ^ 2 := by
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [hsq, hdiff]
    refine (norm_add_three_sq_le _ _ _).trans ?_
    have := pow_le_pow_left₀ (norm_nonneg _) hRd 2
    linarith
  have hZc : ContinuousOn Zd (Set.uIcc a b) := by
    refine (continuousOn_zeroSum W am).mono fun x hx => ?_
    rw [Set.uIcc_of_le hab] at hx
    exact Set.mem_Ioi.mpr (ha.trans_le hx.1)
  have hVc : ContinuousOn Vd (Set.uIcc a b) := by
    refine (continuousOn_integral_cpow hGc T (1 / 4) ha).mono fun x hx => ?_
    rw [Set.uIcc_of_le hab] at hx
    exact hx.1
  have hZi : IntervalIntegrable (fun x => ‖Zd x‖ ^ 2) volume a b :=
    (hZc.norm.pow 2).intervalIntegrable
  have hVi : IntervalIntegrable (fun x => ‖Vd x‖ ^ 2) volume a b :=
    (hVc.norm.pow 2).intervalIntegrable
  have hmono := intervalIntegral.integral_mono_on hab hint
    (((hZi.const_mul 3).add (hVi.const_mul 3)).add intervalIntegrable_const) hpt
  rw [intervalIntegral.integral_add ((hZi.const_mul 3).add (hVi.const_mul 3))
    intervalIntegrable_const, intervalIntegral.integral_add (hZi.const_mul 3) (hVi.const_mul 3),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, smul_eq_mul] at hmono
  have hZb : ∫ x in a..b, ‖Zd x‖ ^ 2 ≤ 8 * b * b * (18 * N) * (W.map fun ρ => ‖am ρ‖ ^ 2).sum :=
    integral_zeroSum_sq_le hN hre ha hab am
  have hsumb : (W.map fun ρ => ‖am ρ‖ ^ 2).sum ≤
      Cz ^ 2 * (2 + D) ^ 2 * (2 * N * (9 * δ + δ ^ 2)) := by
    have h1 : (W.map fun ρ => ‖am ρ‖ ^ 2).sum ≤
        (W.map fun ρ => Cz ^ 2 * (2 + D) ^ 2 * min (δ ^ 2) (‖ρ‖ ^ 2)⁻¹).sum := by
      refine Multiset.sum_map_le_sum_map _ _ fun ρ hρ => ?_
      have hr : 0 < ‖ρ‖ := norm_pos_iff.mpr fun h => by
        have := hre ρ hρ
        rw [h, zero_re] at this
        norm_num at this
      have hs0 : 0 ≤ ρ.re := by rw [hre ρ hρ]; norm_num
      have hs1 : ρ.re ≤ 1 := by rw [hre ρ hρ]; norm_num
      have h2 := norm_mul_cpow_sub_one_le hδ hδD hs0 hs1 hr (hm ρ hρ)
      have h3 := pow_le_pow_left₀ (norm_nonneg _) h2 2
      have h4 : min δ ‖ρ‖⁻¹ ^ 2 ≤ min (δ ^ 2) (‖ρ‖ ^ 2)⁻¹ := by
        have hm0 : 0 ≤ min δ ‖ρ‖⁻¹ := le_min hδ.le (inv_nonneg.mpr hr.le)
        refine le_min (pow_le_pow_left₀ hm0 (min_le_left _ _) 2) ?_
        rw [← inv_pow]
        exact pow_le_pow_left₀ hm0 (min_le_right _ _) 2
      calc ‖am ρ‖ ^ 2 ≤ (Cz * (2 + D) * min δ ‖ρ‖⁻¹) ^ 2 := h3
        _ = Cz ^ 2 * (2 + D) ^ 2 * min δ ‖ρ‖⁻¹ ^ 2 := by ring
        _ ≤ _ := by gcongr
    rw [Multiset.sum_map_mul_left] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left (sum_min_window_le hN hδ) (by positivity))
  have hVb : ∫ x in a..b, ‖Vd x‖ ^ 2 ≤
      8 * b ^ (2 * (1 / 4 : ℝ)) * b * Real.pi * ∫ t in -T..T, ‖G t‖ ^ 2 :=
    integral_norm_integral_cpow_sq_le ha hab hT (by norm_num) hGc
  have hGb : ∫ t in -T..T, ‖G t‖ ^ 2 ≤ Cg ^ 2 * (2 + D) ^ 2 * (2 * Real.pi * δ) :=
    integral_line_sq_le hT hδ hδD hgc hg
  have hN0 : 0 ≤ N := le_trans (Nat.cast_nonneg _) (hN 0)
  have hb0 : 0 ≤ 8 * b * b * (18 * N) := by
    have : 0 ≤ b := ha.le.trans hab
    positivity
  have hb1 : 0 ≤ 8 * b ^ (2 * (1 / 4 : ℝ)) * b * Real.pi := by
    have : 0 ≤ b := ha.le.trans hab
    have : 0 ≤ b ^ (2 * (1 / 4 : ℝ)) := Real.rpow_nonneg this _
    positivity
  have e1 := hZb.trans (mul_le_mul_of_nonneg_left hsumb hb0)
  have e2 := hVb.trans (mul_le_mul_of_nonneg_left hGb hb1)
  linarith

end Selberg.ShortPrimes
