-- Changed for B0159: continuations with any pole order m (it was 0).
module

public import SelbergOrthogonality.TwistPrimitive.MovingMeasure

@[expose] public section

noncomputable section

open MeasureTheory Filter Set

namespace Selberg.Explicit.Moving

variable {ι : Type*} (H : Moving ι)

lemma ε₀_le_eighth : H.ε₀ ≤ 1 / 8 := by
  have h := H.ε₀_le
  have := Lam_nonneg 0
  by_contra hc
  push Not at hc
  nlinarith

lemma exists_high {y : ι → ℝ} (hy : y ∈ cube ι) {R : ℝ} (hR : 0 ≤ R) : ∃ n : ℤ, R < H.γ y n := by
  have hC := H.C_pos
  have hpi := Real.pi_pos
  have hlog : 0 ≤ Real.log (2 + R) := Real.log_nonneg (by linarith)
  obtain ⟨n, hn⟩ := exists_nat_gt ((H.C * Real.log (2 + R) * R + H.C + |H.c₀|) / Real.pi)
  rw [div_lt_iff₀ hpi] at hn
  refine ⟨n, ?_⟩
  by_contra h
  push Not at h
  have hpos : 0 < H.γ y n := by
    by_contra h0
    push Not at h0
    have h1 := H.Φ_mono hy h0
    rw [H.phase y hy n] at h1
    have h2 := (abs_le.mp (H.origin y hy)).2
    have h3 : 0 ≤ H.C * Real.log (2 + R) * R := by positivity
    have h4 := le_abs_self H.c₀
    have h5 := neg_abs_le H.c₀
    push_cast at h1
    linarith
  have hb := H.n_le hy n hR (by rw [abs_of_pos hpos]; exact h)
  push_cast at hb
  rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ))] at hb
  linarith

lemma null_hit [Countable ι] [DecidableEq ι] {T : ℕ} (hT : 1 ≤ T)
    (hrs : ∀ (M : ℕ) (Y σ : Fin M → ℝ) (y : ι → ℝ), y ∈ cube ι →
      y + dirSum (fun k => H.v T (Y k)) σ ∈ cube ι → (∀ k, Y k ∈ Icc (T : ℝ) (2 * T)) →
      (∀ k, |σ k| ≤ 2 * (T : ℝ) ^ (-(2 * H.K + 3))) →
      ∀ t ∈ Icc ((T : ℝ) / 4) (4 * T),
        |H.Φ (y + dirSum (fun k => H.v T (Y k)) σ) t - H.Φ y t -
          ∑ k, σ k * H.φ ((t - Y k) * Real.log T)| ≤ (T : ℝ) ^ (-H.ρ) * ∑ k, |σ k|)
    (htw : ∀ y ∈ cube ι, ∀ a : ℤ, H.γ y a ∈ Icc ((T : ℝ) - 1) (2 * T + 1) →
      ∀ x, |x - H.γ y a| ≤ 1 / T → ∀ J : Finset ℤ,
        (∀ n ∈ J, H.γ y n ∈ Icc ((T : ℝ) / 2) (3 * T)) →
        ∑ n ∈ J, |H.φ ((H.γ y n - x) * Real.log T) -
          ((if n = a then 1 else 0) - (if n = a + 1 then 1 else 0))| ≤ H.ε₀)
    (hρ : (T : ℝ) ^ (-H.ρ) ≤ 1 / 2) {z : ℝ} (hz : z ∈ Icc (T : ℝ) (2 * T)) (n : ℤ) :
    Measure.infinitePi (fun _ : ι => unif) {y | y ∈ cube ι ∧ H.γ y n = z} = 0 := by
  have hT0 : (0 : ℝ) < T := by exact_mod_cast hT
  set h : ℝ := (T : ℝ) ^ (-(2 * H.K + 3)) with hhdef
  have hh : 0 < h := by positivity
  have hE : MeasurableSet {y | y ∈ cube ι ∧ H.γ y n = z} :=
    (measurableSet_cube ι).inter (measurableSet_eq_fun (H.meas n) measurable_const)
  have key := infinitePi_le_of_diam (M := Fin 1) (H.S T) _ hE (fun y hy i => hy.1 i)
    (fun _ => H.v T z) (fun _ i hi => H.supp T z i hi) (h := h) (ε := 0)
    (δ := h * (T : ℝ) ^ H.K) hh le_rfl (by positivity)
    (fun s hs i => by
      rw [Fin.sum_univ_one, abs_mul]
      exact mul_le_mul ((norm_le_pi_norm s 0).trans hs) (H.v_le T z i) (abs_nonneg _) hh.le)
    (fun y s s' hs hs' h1 h2 => by
      set y₁ := y + fun i => ∑ j, s j * H.v T z i
      set σ : Fin 1 → ℝ := s' - s with hσ
      have he : (y + fun i => ∑ j, s' j * H.v T z i) =
          y₁ + dirSum (fun _ => H.v T z) σ := by
        funext i
        simp only [y₁, Pi.add_apply, dirSum, hσ, Pi.sub_apply, Fin.sum_univ_one]
        ring
      have hσb : ∀ k, |σ k| ≤ 2 * h := fun k => by
        have h3 : ‖σ‖ ≤ ‖s'‖ + ‖s‖ := norm_sub_le _ _
        have h4 : |σ k| ≤ ‖σ‖ := norm_le_pi_norm σ k
        linarith
      rw [he] at h2
      have hzt : z ∈ Icc ((T : ℝ) / 4) (4 * T) := ⟨by linarith [hz.1], by linarith [hz.2]⟩
      have hr := hrs 1 (fun _ => z) σ y₁ h1.1 h2.1 (fun _ => hz) hσb z hzt
      have p1 := H.phase _ h1.1 n
      have p2 := H.phase _ h2.1 n
      rw [h1.2] at p1
      rw [h2.2] at p2
      rw [p1, p2, sub_self, zero_sub, abs_neg, Fin.sum_univ_one, Fin.sum_univ_one, sub_self,
        zero_mul, abs_mul] at hr
      have hφ := htw y₁ h1.1 n (by rw [h1.2]; constructor <;> linarith [hz.1, hz.2]) z
        (by rw [h1.2, sub_self, abs_zero]; positivity) {n}
        (fun m hm => by
          rw [Finset.mem_singleton] at hm
          rw [hm, h1.2]; constructor <;> linarith [hz.1, hz.2])
      rw [Finset.sum_singleton, h1.2, sub_self, zero_mul] at hφ
      simp only [ite_true, show ¬ (n = n + 1) by omega, ite_false, sub_zero] at hφ
      have he8 := H.ε₀_le_eighth
      have hφ0 : 7 / 8 ≤ |H.φ 0| := by
        have := abs_sub_abs_le_abs_sub 1 (H.φ 0)
        rw [abs_sub_comm] at this
        norm_num at this
        linarith
      have hσ0 : |σ 0| = 0 := by
        have hn := abs_nonneg (σ 0)
        nlinarith [mul_le_mul_of_nonneg_left hρ hn]
      have : ‖s - s'‖ = 0 := by
        rw [← norm_neg, neg_sub]
        refine le_antisymm ?_ (norm_nonneg _)
        refine (pi_norm_le_iff_of_nonneg le_rfl).mpr fun k => ?_
        rw [Fin.fin_one_eq_zero k, Real.norm_eq_abs]
        exact hσ0.le
      exact this.le)
  simp only [zero_div, zero_mul,
    Fintype.card_fin, pow_one, ENNReal.ofReal_zero, nonpos_iff_eq_zero] at key
  exact key

theorem ae_avoid [Countable ι] [DecidableEq ι] {Z : Set ℝ} (hZ : Z.Countable) :
    ∀ᵐ y ∂(Measure.infinitePi fun _ : ι => unif), y ∈ cube ι → ∃ n, H.γ y n ∉ Z := by
  have hev : ∀ᶠ T : ℕ in atTop, 1 ≤ T ∧ (T : ℝ) ^ (-H.ρ) ≤ 1 / 2 ∧
      (∀ (M : ℕ) (Y σ : Fin M → ℝ) (y : ι → ℝ), y ∈ cube ι →
        y + dirSum (fun k => H.v T (Y k)) σ ∈ cube ι → (∀ k, Y k ∈ Icc (T : ℝ) (2 * T)) →
        (∀ k, |σ k| ≤ 2 * (T : ℝ) ^ (-(2 * H.K + 3))) →
        ∀ t ∈ Icc ((T : ℝ) / 4) (4 * T),
          |H.Φ (y + dirSum (fun k => H.v T (Y k)) σ) t - H.Φ y t -
            ∑ k, σ k * H.φ ((t - Y k) * Real.log T)| ≤ (T : ℝ) ^ (-H.ρ) * ∑ k, |σ k|) ∧
      (∀ y ∈ cube ι, ∀ a : ℤ, H.γ y a ∈ Icc ((T : ℝ) - 1) (2 * T + 1) →
        ∀ x, |x - H.γ y a| ≤ 1 / T → ∀ J : Finset ℤ,
          (∀ n ∈ J, H.γ y n ∈ Icc ((T : ℝ) / 2) (3 * T)) →
          ∑ n ∈ J, |H.φ ((H.γ y n - x) * Real.log T) -
            ((if n = a then 1 else 0) - (if n = a + 1 then 1 else 0))| ≤ H.ε₀) := by
    have hlim : Tendsto (fun T : ℕ => (T : ℝ) ^ (-H.ρ)) atTop (nhds 0) :=
      (tendsto_rpow_neg_atTop H.ρ_pos).comp tendsto_natCast_atTop_atTop
    filter_upwards [eventually_ge_atTop 1, hlim.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
      H.response, H.two] with T h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp hev
  set R : ℝ := 2 * T₀ + 2
  have hR2 : (2 : ℝ) ≤ R := by
    have : (0 : ℝ) ≤ T₀ := Nat.cast_nonneg _
    simp only [R]
    linarith
  have hR : 0 ≤ R := by linarith
  rw [ae_iff]
  refine measure_mono_null (t := ⋃ z ∈ Z ∩ Ioi R, ⋃ n : ℤ, {y | y ∈ cube ι ∧ H.γ y n = z})
    ?_ ((measure_biUnion_null_iff (hZ.mono inter_subset_left)).2 fun z hz =>
      measure_iUnion_null fun n => ?_)
  · intro y hy
    simp only [mem_ofPred_eq, not_imp, not_exists, not_not] at hy
    obtain ⟨hyc, hyZ⟩ := hy
    obtain ⟨n, hn⟩ := H.exists_high hyc hR
    exact mem_biUnion (x := H.γ y n) ⟨hyZ n, hn⟩ (mem_iUnion.mpr ⟨n, hyc, rfl⟩)
  · set T := ⌈z / 2⌉₊
    have hzR : R < z := hz.2
    have hTz1 : z / 2 ≤ T := Nat.le_ceil _
    have hTz2 : (T : ℝ) < z / 2 + 1 := Nat.ceil_lt_add_one (by linarith)
    have hTT₀ : T₀ ≤ T := by
      have : (T₀ : ℝ) ≤ T := by linarith
      exact_mod_cast this
    obtain ⟨h1, h2, h3, h4⟩ := hT₀ T hTT₀
    exact H.null_hit h1 h3 h4 h2 ⟨by linarith, by linarith⟩ n

omit H in
lemma cont_unique {a : Coeff} {A A' : Archimedean} {m : ℕ} {g g' : ℂ → ℂ}
    (h : Continuation a A m g) (h' : Continuation a A' m g') : g = g' := by
  have ha := (h.entire.differentiableOn (s := univ)).analyticOnNhd isOpen_univ
  have hb := (h'.entire.differentiableOn (s := univ)).analyticOnNhd isOpen_univ
  refine ha.eq_of_eventuallyEq hb (z₀ := 2) ?_
  have hU : {s : ℂ | 1 < s.re} ∈ nhds (2 : ℂ) :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
  filter_upwards [hU] with s hs
  have e1 := lseries_eq h hs
  have e2 := lseries_eq h' hs
  have hs1 : (s - 1) ^ m ≠ 0 := pow_ne_zero _ (sub_ne_zero.2 fun e => by
    rw [e] at hs
    norm_num at hs)
  rw [e1] at e2
  exact (div_left_inj' hs1).1 e2

omit H in
lemma zeros_countable {f : ℂ → ℂ} (hf : Differentiable ℂ f) {x : ℂ} (hx : f x ≠ 0) :
    (f ⁻¹' {0}).Countable := by
  have hc := (hf.differentiableOn.analyticOnNhd isOpen_univ).preimage_zero_mem_codiscrete hx
  have hd := isDiscrete_of_codiscreteWithin (s := f ⁻¹' {0}) (U := univ) hc
  have := (HereditarilyLindelofSpace.isLindelof (f ⁻¹' {0} ∩ univ)).countable hd.to_subtype
  rwa [inter_univ] at this

theorem ae_ne [Countable ι] [DecidableEq ι] {b : Coeff} {A' : Archimedean} {gb : ℂ → ℂ}
    (hb : Continuation b A' H.mF gb) {Z : Set ℝ} (hZ : Z.Countable)
    (hZb : ∀ t : ℝ,
      analyticOrderAt (xi H.A H.mF gb) (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) ≠ 0 →
      t ∈ Z) :
    ∀ᵐ y ∂(Measure.infinitePi fun _ : ι => unif), y ∈ cube ι → H.F y ≠ b := by
  filter_upwards [H.ae_avoid hZ] with y hy hyc e
  obtain ⟨n, hn⟩ := hy hyc
  have hc := H.cont y hyc
  rw [e] at hc
  have hg := cont_unique hc hb
  have hz := H.ord_mov y hyc n
  rw [hg] at hz
  refine hn (hZb _ ?_)
  rw [hz]
  exact (add_pos_of_right one_pos _).ne'

theorem ae_ne_at [Countable ι] [DecidableEq ι] {y₁ : ι → ℝ} (hy₁ : y₁ ∈ cube ι) :
    ∀ᵐ y ∂(Measure.infinitePi fun _ : ι => unif), y ∈ cube ι → H.F y ≠ H.F y₁ := by
  obtain ⟨x, hx⟩ := H.Mz_ne
  have hinj : Function.Injective fun t : ℝ => ((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I :=
    fun t t' h => by simpa using congrArg Complex.im h
  refine H.ae_ne (H.cont y₁ hy₁) ((Set.countable_range (H.γ y₁)).union
    ((zeros_countable H.Mz_diff hx).preimage hinj)) fun t ht => ?_
  by_cases hm : ∃ n, ((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I =
      ((1 / 2 : ℝ) : ℂ) + (H.γ y₁ n : ℂ) * Complex.I
  · obtain ⟨n, hn⟩ := hm
    exact Or.inl ⟨n, (hinj hn).symm⟩
  · push Not at hm
    rw [H.ord_fix y₁ hy₁ _ hm] at ht
    right
    by_contra h
    exact ht (analyticOrderAt_eq_zero.mpr (Or.inr h))

end Selberg.Explicit.Moving
