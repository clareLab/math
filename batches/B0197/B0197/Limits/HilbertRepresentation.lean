module

public import B0197.Limits.HilbertDensity

@[expose] public section

namespace B0197

open Statements MeasureTheory Filter Topology Set TopologicalSpace Metric
open scoped ZeroAtInfty

noncomputable section

theorem sum_sq_le_of_forall_dense {ι : Type*} [Fintype ι] {v : ι → ℝ} {M : ℝ}
    {D : Set (ι → ℝ)} (hD : Dense D) (h : ∀ c ∈ D, ∑ i, c i * v i ≤ M * √(∑ i, c i ^ 2)) :
    ∑ i, v i ^ 2 ≤ M ^ 2 := by
  have hclosed : IsClosed {c : ι → ℝ | ∑ i, c i * v i ≤ M * √(∑ i, c i ^ 2)} :=
    isClosed_le (continuous_finsetSum _ fun i _ => (continuous_apply i).mul continuous_const)
      (continuous_const.mul
        ((continuous_finsetSum _ fun i _ => (continuous_apply i).pow 2).sqrt))
  have hv : v ∈ {c : ι → ℝ | ∑ i, c i * v i ≤ M * √(∑ i, c i ^ 2)} :=
    hclosed.closure_subset_iff.2 h (by rw [hD.closure_eq]; exact mem_univ v)
  simp only [Set.mem_ofPred_eq] at hv
  set S := ∑ i, v i ^ 2
  have hS : 0 ≤ S := Finset.sum_nonneg fun i _ => sq_nonneg _
  have e : ∑ i, v i * v i = S := Finset.sum_congr rfl fun i _ => (sq (v i)).symm
  rw [e] at hv
  have h1 : √S * √S ≤ M * √S := by rwa [Real.mul_self_sqrt hS]
  rcases (Real.sqrt_nonneg S).eq_or_lt with h0 | h0
  · have hS0 : S = 0 := (Real.sqrt_eq_zero hS).1 h0.symm
    rw [hS0]
    positivity
  · have h2 : √S ≤ M := le_of_mul_le_mul_right h1 h0
    calc S = √S ^ 2 := (Real.sq_sqrt hS).symm
      _ ≤ M ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h2 2

variable {l : ℕ} [Fact (0 < l)]

theorem exists_layer_representation (Γ : GramData l) {R M : ℝ} (hM : 0 < M)
    (hΓ : ∀ φ ψ : C₀(Heis l, ℝ), |Γ.form (tensorProduct φ ψ)| ≤
      M ^ 2 * ((∫ g in closedBall 1 R, |φ g|) * ∫ g in closedBall 1 R, |ψ g|)) :
    ∃ k : Heis l → GramCompletion Γ, StronglyMeasurable k ∧ (∀ g, ‖k g‖ ≤ M) ∧
      ∀ φ : C₀(Heis l, ℝ), gramEmbedding Γ φ = ∫ g in closedBall 1 R, φ g • k g := by
  classical
  set B := closedBall (1 : Heis l) R
  have hB := volume_closedBall_ne_top (1 : Heis l) R
  have := isFiniteMeasure_restrict.2 hB
  obtain ⟨w, b, hw, hb⟩ := exists_countable_hilbertBasis (GramCompletion Γ)
  have : Countable w := hw.to_subtype
  have horth : Orthonormal ℝ fun x : w => (x : GramCompletion Γ) := by
    rw [← hb]
    exact b.orthonormal
  have hnorm : ∀ x : w, ‖(x : GramCompletion Γ)‖ = 1 := fun x => horth.1 x
  choose ρ hρs hρ1 hρ using fun x : w =>
    exists_density_gram Γ hM hΓ (x : GramCompletion Γ) (by rw [hnorm x]; exact one_pos)
  have hρM : ∀ x g, |ρ x g| ≤ M := fun x g => (hρ1 x g).trans (by rw [hnorm x, mul_one])
  have hint : ∀ (x : w) (φ : C₀(Heis l, ℝ)),
      Integrable (fun g => ρ x g * φ g) (volume.restrict B) := fun x φ =>
    memLp_one_iff_integrable.1 (MemLp.of_bound
      ((hρs x).mul φ.continuous.stronglyMeasurable).aestronglyMeasurable (M * ‖φ‖)
      (Eventually.of_forall fun g => by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hρM x g) (abs_apply_le_norm_zeroAtInfty φ g) (abs_nonneg _)
          hM.le))
  have hfin : ∀ (F : Finset w) (c : F → ℝ), ∀ᵐ g ∂(volume.restrict B),
      |∑ x : F, c x * ρ x g| ≤ M * √(∑ x : F, c x ^ 2) := by
    intro F c
    by_cases hc : ∑ x : F, c x ^ 2 = 0
    · have hc0 : ∀ x, c x = 0 := fun x => by
        have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => sq_nonneg (c x))).1 hc x
          (Finset.mem_univ x)
        exact pow_eq_zero_iff two_ne_zero |>.1 h1
      refine Eventually.of_forall fun g => ?_
      simp [hc0]
    have hpos : 0 < ∑ x : F, c x ^ 2 :=
      lt_of_le_of_ne (Finset.sum_nonneg fun x _ => sq_nonneg _) (Ne.symm hc)
    refine ae_abs_le_of_abs_integral_le hB (f := fun g => ∑ x : F, c x * ρ x g)
      (Finset.stronglyMeasurable_fun_sum _ fun x _ => (hρs x).const_mul _)
      (A := ∑ x : F, |c x| * M) (fun g => ?_) (mul_pos hM (Real.sqrt_pos.2 hpos)) fun φ => ?_
    · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hρM x g) (abs_nonneg _)
    set e : GramCompletion Γ := ∑ x : F, c x • ((x : w) : GramCompletion Γ)
    have he1 : ∫ g in B, (∑ x : F, c x * ρ x g) * φ g =
        ∑ x : F, c x * ∫ g in B, ρ x g * φ g := by
      simp_rw [Finset.sum_mul, mul_assoc]
      rw [integral_finsetSum _ fun (x : F) _ => (hint x φ).const_mul (c x)]
      simp_rw [integral_const_mul]
    have he2 : inner ℝ e (gramEmbedding Γ φ) = ∑ x : F, c x * ∫ g in B, ρ x g * φ g := by
      simp only [e, sum_inner, real_inner_smul_left, hρ]
      rfl
    have hne : ‖e‖ = √(∑ x : F, c x ^ 2) := by
      have h1 : ‖e‖ ^ 2 = ∑ x : F, (starRingEnd ℝ) (c x) * c x := by
        have h2 := (horth.comp _ Subtype.val_injective).inner_sum c c Finset.univ
        rw [real_inner_self_eq_norm_sq] at h2
        exact h2
      rw [← Real.sqrt_sq (norm_nonneg e), h1]
      congr 1
      exact Finset.sum_congr rfl fun x _ => by rw [conj_trivial, sq]
    show |∫ g in B, (∑ x : F, c x * ρ x g) * φ g| ≤ _
    rw [he1, ← he2]
    calc |inner ℝ e (gramEmbedding Γ φ)| ≤ ‖e‖ * ‖gramEmbedding Γ φ‖ :=
          abs_real_inner_le_norm _ _
      _ ≤ √(∑ x : F, c x ^ 2) * (M * ∫ g in B, |φ g|) :=
          mul_le_mul (le_of_eq hne) (norm_gramEmbedding_le Γ hM.le hΓ φ) (norm_nonneg _)
            (Real.sqrt_nonneg _)
      _ = M * √(∑ x : F, c x ^ 2) * ∫ g in B, |φ g| := by ring
  choose D hDc hDd using fun F : Finset w => exists_countable_dense (F → ℝ)
  have hall : ∀ᵐ g ∂(volume.restrict B), ∀ F : Finset w, ∀ c : D F,
      |∑ x : F, (c : F → ℝ) x * ρ x g| ≤ M * √(∑ x : F, (c : F → ℝ) x ^ 2) := by
    rw [ae_all_iff]
    intro F
    have := (hDc F).to_subtype
    rw [ae_all_iff]
    exact fun c => hfin F c
  set G : Set (Heis l) := {g | ∀ F : Finset w, ∑ x ∈ F, ρ x g ^ 2 ≤ M ^ 2}
  have hGm : MeasurableSet G := by
    simp only [G, Set.ofPred_forall]
    exact MeasurableSet.iInter fun F => measurableSet_le
      (Finset.measurable_fun_sum _ fun x _ => ((hρs x).measurable.pow_const 2))
      measurable_const
  have hGae : ∀ᵐ g ∂(volume.restrict B), g ∈ G := by
    filter_upwards [hall] with g hg
    intro F
    rw [← Finset.sum_coe_sort F]
    exact sum_sq_le_of_forall_dense (hDd F) fun c hc =>
      (le_abs_self _).trans (hg F ⟨c, hc⟩)
  set kk : w → Heis l → ℝ := fun x => G.indicator (ρ x)
  have hkk : ∀ g (F : Finset w), ∑ x ∈ F, kk x g ^ 2 ≤ M ^ 2 := fun g F => by
    by_cases hg : g ∈ G
    · simp only [kk, indicator_of_mem hg]
      exact hg F
    · simp only [kk, indicator_of_notMem hg]
      rw [Finset.sum_eq_zero fun x _ => by ring]
      positivity
  have hmem : ∀ g, Memℓp (fun x : w => kk x g) 2 := fun g => by
    refine memℓp_gen (summable_of_sum_le (c := M ^ 2) (fun x => by positivity) fun u => ?_)
    refine le_of_eq_of_le (Finset.sum_congr rfl fun x _ => ?_) (hkk g u)
    rw [Real.norm_eq_abs, ENNReal.toReal_ofNat, Real.rpow_two, sq_abs]
  set k : Heis l → GramCompletion Γ := fun g => b.repr.symm ⟨fun x => kk x g, hmem g⟩
  have hk : ∀ g (x : w), inner ℝ (x : GramCompletion Γ) (k g) = kk x g := fun g x => by
    have h1 := b.repr_apply_apply (k g) x
    rw [LinearIsometryEquiv.apply_symm_apply, hb] at h1
    exact h1.symm
  have hkM : ∀ g, ‖k g‖ ≤ M := fun g => by
    rw [LinearIsometryEquiv.norm_map]
    refine lp.norm_le_of_forall_sum_le (by norm_num) hM.le fun s => ?_
    refine le_of_eq_of_le (Finset.sum_congr rfl fun x _ => ?_) ((hkk g s).trans_eq ?_)
    · show ‖kk x g‖ ^ (2 : ENNReal).toReal = kk x g ^ 2
      rw [Real.norm_eq_abs, ENNReal.toReal_ofNat, Real.rpow_two, sq_abs]
    · rw [ENNReal.toReal_ofNat, Real.rpow_two]
  obtain ⟨enc, henc⟩ := exists_injective_nat w
  set Fs : ℕ → Finset w := fun N => (Set.Finite.preimage henc.injOn (Set.finite_Iio N)).toFinset
  have hFs : Monotone Fs := fun N N' hNN' x hx => by
    simp only [Fs, Set.Finite.mem_toFinset, mem_preimage, mem_Iio] at hx ⊢
    exact lt_of_lt_of_le hx hNN'
  have hFt : Tendsto Fs atTop atTop := tendsto_atTop_finset_of_monotone hFs fun x =>
    ⟨enc x + 1, by simp [Fs]⟩
  have hks : StronglyMeasurable k := by
    refine stronglyMeasurable_of_tendsto atTop
      (f := fun N g => ∑ x ∈ Fs N, kk x g • (x : GramCompletion Γ)) (fun N => ?_) ?_
    · exact Finset.stronglyMeasurable_fun_sum _ fun x _ =>
        (((hρs x).indicator hGm).smul_const _)
    · rw [tendsto_pi_nhds]
      intro g
      have h1 := b.hasSum_repr_symm ⟨fun x => kk x g, hmem g⟩
      rw [hb] at h1
      exact h1.comp hFt
  refine ⟨k, hks, hkM, fun φ => ?_⟩
  have hint' : Integrable (fun g => φ g • k g) (volume.restrict B) :=
    memLp_one_iff_integrable.1 (MemLp.of_bound
      (φ.continuous.stronglyMeasurable.smul hks).aestronglyMeasurable (‖φ‖ * M)
      (Eventually.of_forall fun g => by
        rw [norm_smul]
        exact mul_le_mul (norm_apply_le_zeroAtInfty φ g) (hkM g) (norm_nonneg _)
          (norm_nonneg _)))
  refine b.repr.injective (lp.ext (funext fun x => ?_))
  rw [b.repr_apply_apply, b.repr_apply_apply, hb]
  show inner ℝ (x : GramCompletion Γ) (gramEmbedding Γ φ) =
    inner ℝ (x : GramCompletion Γ) (∫ g in B, φ g • k g)
  rw [hρ x φ, ← integral_inner hint']
  refine integral_congr_ae ?_
  filter_upwards [hGae] with g hg
  rw [inner_smul_right, hk g x]
  simp only [kk, indicator_of_mem hg]
  ring

end

end B0197
