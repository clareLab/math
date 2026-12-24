module

public import B0034.Height.Basic
public import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.Basic
public import Mathlib.Algebra.Order.Chebyshev

@[expose] public section

namespace B0092

open Finset Matrix NumberField B0034

variable {K : Type*} [Field K] [NumberField K]

noncomputable def meanSqNorm (z : (K →+* ℂ) → ℂ) : ℝ :=
  (∑ σ, ‖z σ‖ ^ 2) / Module.finrank ℚ K

noncomputable def latticeCoord (l : Module.Free.ChooseBasisIndex ℤ (𝓞 K))
    (z : (K →+* ℂ) → ℂ) : ℂ :=
  (canonicalEmbedding.latticeBasis K).repr z l

theorem finrank_pos_real : (0 : ℝ) < Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos

theorem card_embeddings_real : (Fintype.card (K →+* ℂ) : ℝ) = Module.finrank ℚ K := by
  exact_mod_cast NumberField.Embeddings.card K ℂ

theorem meanSqNorm_nonneg (z : (K →+* ℂ) → ℂ) : 0 ≤ meanSqNorm z :=
  div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) finrank_pos_real.le

theorem sq_norm_le_meanSqNorm (z : (K →+* ℂ) → ℂ) (σ : K →+* ℂ) :
    ‖z σ‖ ^ 2 ≤ Module.finrank ℚ K * meanSqNorm z := by
  rw [meanSqNorm, mul_div_cancel₀ _ finrank_pos_real.ne']
  exact single_le_sum (f := fun τ => ‖z τ‖ ^ 2) (fun _ _ => sq_nonneg _) (mem_univ σ)

theorem meanSqNorm_embedding_one : meanSqNorm (canonicalEmbedding K 1) = 1 := by
  rw [meanSqNorm, map_one]
  simp only [Pi.one_apply, norm_one, one_pow, sum_const, card_univ, nsmul_eq_mul, mul_one]
  rw [card_embeddings_real, div_self finrank_pos_real.ne']

theorem latticeCoord_add (l : Module.Free.ChooseBasisIndex ℤ (𝓞 K)) (z w : (K →+* ℂ) → ℂ) :
    latticeCoord l (z + w) = latticeCoord l z + latticeCoord l w := by
  simp [latticeCoord]

theorem latticeCoord_sub (l : Module.Free.ChooseBasisIndex ℤ (𝓞 K)) (z w : (K →+* ℂ) → ℂ) :
    latticeCoord l (z - w) = latticeCoord l z - latticeCoord l w := by
  simp [latticeCoord]

theorem latticeCoord_smul (l : Module.Free.ChooseBasisIndex ℤ (𝓞 K)) (c : ℂ)
    (z : (K →+* ℂ) → ℂ) : latticeCoord l (c • z) = c * latticeCoord l z := by
  simp [latticeCoord]

theorem latticeCoord_sum {ι : Type*} (s : Finset ι) (l : Module.Free.ChooseBasisIndex ℤ (𝓞 K))
    (z : ι → (K →+* ℂ) → ℂ) : latticeCoord l (∑ j ∈ s, z j) = ∑ j ∈ s, latticeCoord l (z j) := by
  simp [latticeCoord]

theorem exists_int_latticeCoord_of_mem_span {z : (K →+* ℂ) → ℂ}
    (hz : z ∈ Submodule.span ℤ (Set.range (canonicalEmbedding.latticeBasis K)))
    (l : Module.Free.ChooseBasisIndex ℤ (𝓞 K)) : ∃ k : ℤ, latticeCoord l z = k := by
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    refine ⟨if i = l then 1 else 0, ?_⟩
    rw [latticeCoord, Module.Basis.repr_self, Finsupp.single_apply]
    split_ifs <;> simp
  | zero => exact ⟨0, by simp [latticeCoord]⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    exact ⟨a + b, by rw [latticeCoord_add, ha, hb]; push_cast; ring⟩
  | smul a x _ hx =>
    obtain ⟨b, hb⟩ := hx
    refine ⟨a * b, ?_⟩
    rw [show a • x = (a : ℂ) • x from (Int.cast_smul_eq_zsmul ℂ a x).symm, latticeCoord_smul, hb]
    push_cast
    ring

theorem exists_int_latticeCoord (a : 𝓞 K) (l : Module.Free.ChooseBasisIndex ℤ (𝓞 K)) :
    ∃ k : ℤ, latticeCoord l (canonicalEmbedding K (a : K)) = k := by
  refine exists_int_latticeCoord_of_mem_span ?_ l
  rw [canonicalEmbedding.mem_span_latticeBasis]
  exact ⟨a, rfl⟩

theorem sum_latticeCoord_smul (z : (K →+* ℂ) → ℂ) :
    ∑ l, latticeCoord l z • canonicalEmbedding.latticeBasis K l = z :=
  (canonicalEmbedding.latticeBasis K).sum_repr z

theorem exists_latticeCoord_bound : ∃ C : ℝ, 0 < C ∧
    ∀ (l : Module.Free.ChooseBasisIndex ℤ (𝓞 K)) (z : (K →+* ℂ) → ℂ),
      ‖latticeCoord l z‖ ^ 2 ≤ C ^ 2 * meanSqNorm z := by
  classical
  set c₀ : ℝ := ∑ l, ∑ σ : K →+* ℂ, ‖latticeCoord l (Pi.single σ 1)‖ with hc₀
  set d : ℝ := (Module.finrank ℚ K : ℝ)
  have hd := (finrank_pos_real (K := K))
  refine ⟨c₀ * d + 1, by positivity, fun l z => ?_⟩
  have hz : z = ∑ σ, z σ • (Pi.single σ 1 : (K →+* ℂ) → ℂ) := by
    ext τ
    simp [Pi.single_apply]
  have h1 : ‖latticeCoord l z‖ ≤ c₀ * ∑ σ, ‖z σ‖ := by
    conv_lhs => rw [hz, latticeCoord_sum]
    calc ‖∑ σ, latticeCoord l (z σ • (Pi.single σ 1 : (K →+* ℂ) → ℂ))‖ ≤
        ∑ σ, ‖z σ‖ * ‖latticeCoord l (Pi.single σ 1)‖ := by
          refine (norm_sum_le _ _).trans (le_of_eq ?_)
          refine sum_congr rfl fun σ _ => ?_
          rw [latticeCoord_smul, norm_mul]
      _ ≤ ∑ σ, ‖z σ‖ * c₀ := by
          refine sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          rw [hc₀]
          calc ‖latticeCoord l (Pi.single σ 1)‖ ≤
              ∑ τ : K →+* ℂ, ‖latticeCoord l (Pi.single τ 1)‖ :=
                single_le_sum (f := fun τ => ‖latticeCoord l (Pi.single τ 1)‖)
                  (fun _ _ => norm_nonneg _) (mem_univ σ)
            _ ≤ c₀ := single_le_sum (f := fun l' => ∑ τ : K →+* ℂ,
                ‖latticeCoord l' (Pi.single τ 1)‖) (fun _ _ => sum_nonneg fun _ _ =>
                  norm_nonneg _) (mem_univ l)
      _ = c₀ * ∑ σ, ‖z σ‖ := by rw [← sum_mul, mul_comm]
  have h2 : (∑ σ, ‖z σ‖) ^ 2 ≤ d * ∑ σ, ‖z σ‖ ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (K →+* ℂ))) (f := fun σ => ‖z σ‖)
    rw [card_univ, card_embeddings_real] at this
    exact this
  have h3 : ∑ σ, ‖z σ‖ ^ 2 = d * meanSqNorm z := by
    rw [meanSqNorm, mul_div_cancel₀ _ hd.ne']
  have hc0 : 0 ≤ c₀ := sum_nonneg fun _ _ => sum_nonneg fun _ _ => norm_nonneg _
  have hm := meanSqNorm_nonneg z
  have hs : 0 ≤ ∑ σ, ‖z σ‖ := sum_nonneg fun _ _ => norm_nonneg _
  calc ‖latticeCoord l z‖ ^ 2 ≤ (c₀ * ∑ σ, ‖z σ‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ = c₀ ^ 2 * (∑ σ, ‖z σ‖) ^ 2 := by ring
    _ ≤ c₀ ^ 2 * (d * (d * meanSqNorm z)) := by
        rw [← h3]; exact mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
    _ = (c₀ * d) ^ 2 * meanSqNorm z := by ring
    _ ≤ (c₀ * d + 1) ^ 2 * meanSqNorm z := by
        refine mul_le_mul_of_nonneg_right ?_ hm
        nlinarith [mul_nonneg hc0 hd.le]

theorem meanSqNorm_sum_smul_le (e : Module.Free.ChooseBasisIndex ℤ (𝓞 K) → ℂ) :
    meanSqNorm (∑ l, e l • canonicalEmbedding.latticeBasis K l) ≤
      (∑ l, meanSqNorm (canonicalEmbedding.latticeBasis K l)) * ∑ l, ‖e l‖ ^ 2 := by
  have hd := (finrank_pos_real (K := K))
  unfold meanSqNorm
  rw [← sum_div, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hd, Finset.sum_comm, sum_mul]
  refine sum_le_sum fun σ _ => ?_
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul]
  calc ‖∑ l, e l * canonicalEmbedding.latticeBasis K l σ‖ ^ 2 ≤
      (∑ l, ‖e l‖ * ‖canonicalEmbedding.latticeBasis K l σ‖) ^ 2 := by
        refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans (le_of_eq ?_)) 2
        exact sum_congr rfl fun l _ => norm_mul _ _
    _ ≤ (∑ l, ‖e l‖ ^ 2) * ∑ l, ‖canonicalEmbedding.latticeBasis K l σ‖ ^ 2 :=
        sum_mul_sq_le_sq_mul_sq _ _ _
    _ = (∑ l, ‖canonicalEmbedding.latticeBasis K l σ‖ ^ 2) * ∑ l, ‖e l‖ ^ 2 := mul_comm _ _

noncomputable def roundToInteger (z : (K →+* ℂ) → ℂ) : 𝓞 K :=
  ∑ l, round (latticeCoord l z).re • RingOfIntegers.basis K l

theorem canonicalEmbedding_roundToInteger (z : (K →+* ℂ) → ℂ) :
    canonicalEmbedding K ((roundToInteger z : 𝓞 K) : K) =
      ∑ l, ((round (latticeCoord l z).re : ℤ) : ℂ) • canonicalEmbedding.latticeBasis K l := by
  rw [show ((roundToInteger z : 𝓞 K) : K) = algebraMap (𝓞 K) K (roundToInteger z) from rfl,
    roundToInteger, map_sum, map_sum]
  refine sum_congr rfl fun l _ => ?_
  rw [map_zsmul, map_zsmul, canonicalEmbedding.latticeBasis_apply, integralBasis_apply,
    ← Int.cast_smul_eq_zsmul ℂ]

theorem meanSqNorm_sub_roundToInteger_le (z : (K →+* ℂ) → ℂ) :
    meanSqNorm (z - canonicalEmbedding K ((roundToInteger z : 𝓞 K) : K)) ≤
      (∑ l, meanSqNorm (canonicalEmbedding.latticeBasis K l)) *
        ∑ l, (((latticeCoord l z).re - round (latticeCoord l z).re) ^ 2 +
          (latticeCoord l z).im ^ 2) := by
  have h : z - canonicalEmbedding K ((roundToInteger z : 𝓞 K) : K) =
      ∑ l, (latticeCoord l z - ((round (latticeCoord l z).re : ℤ) : ℂ)) •
        canonicalEmbedding.latticeBasis K l := by
    rw [canonicalEmbedding_roundToInteger]
    simp only [sub_smul, sum_sub_distrib, sum_latticeCoord_smul]
  rw [h]
  refine (meanSqNorm_sum_smul_le _).trans (le_of_eq ?_)
  congr 1
  refine sum_congr rfl fun l _ => ?_
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.intCast_re, Complex.intCast_im, sub_zero]
  ring

theorem sum_log_sq_norm_nonneg (a : 𝓞 K) (ha : a ≠ 0) :
    0 ≤ ∑ σ : K →+* ℂ, Real.log (‖σ (a : K)‖ ^ 2) := by
  have ha' : (a : K) ≠ 0 := by exact_mod_cast ha
  have h : ∑ σ : K →+* ℂ, Real.log (‖σ (a : K)‖ ^ 2) =
      2 * Real.log |((Algebra.norm ℚ (a : K) : ℚ) : ℝ)| := by
    rw [← sum_log_embeddings _ ha', mul_sum]
    refine sum_congr rfl fun σ _ => ?_
    rw [Real.log_pow]
    push_cast
    ring
  rw [h]
  have hN : (1 : ℝ) ≤ |((Algebra.norm ℚ (a : K) : ℚ) : ℝ)| := by
    rw [← Algebra.coe_norm_int, Rat.cast_intCast, ← Int.cast_abs, ← Int.cast_one, Int.cast_le]
    exact Int.one_le_abs (Algebra.norm_ne_zero_iff.mpr ha)
  have := Real.log_nonneg hN
  linarith

theorem one_le_meanSqNorm (a : 𝓞 K) (ha : a ≠ 0) :
    1 ≤ meanSqNorm (canonicalEmbedding K (a : K)) := by
  have ha' : (a : K) ≠ 0 := by exact_mod_cast ha
  have h1 := sum_log_sq_norm_nonneg a ha
  have h2 : ∀ σ : K →+* ℂ, Real.log (‖σ (a : K)‖ ^ 2) ≤ ‖σ (a : K)‖ ^ 2 - 1 := fun σ =>
    Real.log_le_sub_one_of_pos (by have := norm_pos_iff.mpr ((map_ne_zero σ).mpr ha'); positivity)
  have h3 := sum_le_sum fun σ (_ : σ ∈ (univ : Finset (K →+* ℂ))) => h2 σ
  rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one, card_embeddings_real] at h3
  rw [meanSqNorm, le_div_iff₀ finrank_pos_real, one_mul]
  simp only [canonicalEmbedding.apply_at]
  linarith

theorem norm_eq_one_of_meanSqNorm_le_one (a : 𝓞 K) (ha : a ≠ 0)
    (h : meanSqNorm (canonicalEmbedding K (a : K)) ≤ 1) (σ : K →+* ℂ) : ‖σ (a : K)‖ = 1 := by
  have ha' : (a : K) ≠ 0 := by exact_mod_cast ha
  have hpos : ∀ τ : K →+* ℂ, 0 < ‖τ (a : K)‖ ^ 2 := fun τ => by
    have := norm_pos_iff.mpr ((map_ne_zero τ).mpr ha'); positivity
  have h1 := sum_log_sq_norm_nonneg a ha
  rw [meanSqNorm, div_le_one finrank_pos_real] at h
  simp only [canonicalEmbedding.apply_at] at h
  have h2 : ∀ τ : K →+* ℂ, 0 ≤ ‖τ (a : K)‖ ^ 2 - 1 - Real.log (‖τ (a : K)‖ ^ 2) := fun τ => by
    linarith [Real.log_le_sub_one_of_pos (hpos τ)]
  have h3 : ∑ τ : K →+* ℂ, (‖τ (a : K)‖ ^ 2 - 1 - Real.log (‖τ (a : K)‖ ^ 2)) ≤ 0 := by
    rw [sum_sub_distrib, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one,
      card_embeddings_real]
    linarith
  have h4 := (sum_eq_zero_iff_of_nonneg fun τ _ => h2 τ).mp
    (le_antisymm h3 (sum_nonneg fun τ _ => h2 τ)) σ (mem_univ σ)
  by_contra hne
  have hne2 : ‖σ (a : K)‖ ^ 2 ≠ 1 := by
    intro h5
    exact hne ((pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h5)
  have := Real.log_lt_sub_one_of_pos (hpos σ) hne2
  linarith

theorem exists_gap : ∃ γ : ℝ, 0 < γ ∧ γ ≤ 1 ∧ ∀ a : 𝓞 K, a ≠ 0 →
    meanSqNorm (canonicalEmbedding K (a : K)) < 1 + γ → ∃ k : ℕ, 0 < k ∧ (a : K) ^ k = 1 := by
  classical
  set d : ℝ := (Module.finrank ℚ K : ℝ)
  have hfin := Embeddings.finite_of_norm_le K ℂ (Real.sqrt (2 * d))
  set F := hfin.toFinset.filter fun x : K =>
    x ≠ 0 ∧ ¬ ∃ k : ℕ, 0 < k ∧ x ^ k = 1 with hF
  have hgt : ∀ x ∈ F, 1 < meanSqNorm (canonicalEmbedding K x) := by
    intro x hx
    rw [hF, mem_filter, Set.Finite.mem_toFinset] at hx
    obtain ⟨⟨hxi, -⟩, hx0, hxr⟩ := hx
    set a : 𝓞 K := ⟨x, hxi⟩
    have ha : a ≠ 0 := fun h => hx0 (RingOfIntegers.coe_eq_zero_iff.mpr h)
    by_contra hle
    push Not at hle
    have hn := norm_eq_one_of_meanSqNorm_le_one a ha hle
    obtain ⟨k, hk, hpow⟩ := Embeddings.pow_eq_one_of_norm_eq_one K ℂ hxi hn
    exact hxr ⟨k, hk, hpow⟩
  by_cases hne : F.Nonempty
  · obtain ⟨x₀, hx₀, hmin⟩ := F.exists_min_image (fun x => meanSqNorm (canonicalEmbedding K x)) hne
    have h0 := hgt x₀ hx₀
    refine ⟨min 1 (meanSqNorm (canonicalEmbedding K x₀) - 1), lt_min one_pos (by linarith),
      min_le_left _ _, fun a ha hlt => ?_⟩
    by_contra hr
    have hlt2 : meanSqNorm (canonicalEmbedding K (a : K)) < 2 := by
      linarith [min_le_left 1 (meanSqNorm (canonicalEmbedding K x₀) - 1)]
    have haF : (a : K) ∈ F := by
      rw [hF, mem_filter, Set.Finite.mem_toFinset]
      refine ⟨⟨a.isIntegral_coe, fun σ => ?_⟩, by exact_mod_cast ha, hr⟩
      have h1 := sq_norm_le_meanSqNorm (canonicalEmbedding K (a : K)) σ
      simp only [canonicalEmbedding.apply_at] at h1
      rw [Real.le_sqrt (norm_nonneg _) (by positivity)]
      nlinarith [finrank_pos_real (K := K)]
    have := hmin _ haF
    linarith [min_le_right 1 (meanSqNorm (canonicalEmbedding K x₀) - 1)]
  · refine ⟨1, one_pos, le_rfl, fun a ha hlt => ?_⟩
    by_contra hr
    have haF : (a : K) ∈ F := by
      rw [hF, mem_filter, Set.Finite.mem_toFinset]
      refine ⟨⟨a.isIntegral_coe, fun σ => ?_⟩, by exact_mod_cast ha, hr⟩
      have h1 := sq_norm_le_meanSqNorm (canonicalEmbedding K (a : K)) σ
      simp only [canonicalEmbedding.apply_at] at h1
      rw [Real.le_sqrt (norm_nonneg _) (by positivity)]
      nlinarith [finrank_pos_real (K := K)]
    exact hne ⟨_, haF⟩

end B0092
