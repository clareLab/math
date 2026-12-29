module

public import B0189.ApproximateRank.Cut
public import B0189.TracialRank.Spectrum
public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Mathlib.Topology.MetricSpace.ProperSpace

@[expose] public section

noncomputable section

namespace B0189

open Statements Module Matrix Filter Topology
open scoped InnerProductSpace ComplexOrder

section Limit

def ultralimit (a : ℕ → ℂ) : ℂ := limUnder (hyperfilter ℕ : Filter ℕ) a

theorem tendsto_ultralimit {a : ℕ → ℂ} (ha : ∃ C, ∀ l, ‖a l‖ ≤ C) :
    Tendsto a (hyperfilter ℕ : Filter ℕ) (𝓝 (ultralimit a)) := by
  obtain ⟨C, hC⟩ := ha
  obtain ⟨x, -, hx⟩ := (isCompact_closedBall (0 : ℂ) C).ultrafilter_le_nhds
    (Ultrafilter.map a (hyperfilter ℕ)) (by
      rw [Ultrafilter.coe_map, le_principal_iff, Filter.mem_map]
      exact Filter.univ_mem' fun l => by simpa using hC l)
  rw [Ultrafilter.coe_map] at hx
  exact tendsto_nhds_limUnder ⟨x, hx⟩

theorem ultralimit_eq_of_tendsto {a : ℕ → ℂ} (ha : ∃ C, ∀ l, ‖a l‖ ≤ C) {x : ℂ}
    (h : Tendsto a (hyperfilter ℕ : Filter ℕ) (𝓝 x)) : ultralimit a = x :=
  tendsto_nhds_unique (tendsto_ultralimit ha) h

theorem tendsto_hyperfilter_of_tendsto {α : Type} [TopologicalSpace α] {a : ℕ → α} {x : α}
    (h : Tendsto a atTop (𝓝 x)) : Tendsto a (hyperfilter ℕ : Filter ℕ) (𝓝 x) :=
  h.mono_left (hyperfilter_le_cofinite.trans Nat.cofinite_eq_atTop.le)

end Limit

section Matrices

variable {n : ℕ}

theorem norm_inner_single_le (A : Matrix (Fin n) (Fin n) ℂ) (j : Fin n) :
    ‖A j j‖ ≤ ‖toEuclideanCLM (𝕜 := ℂ) A‖ := by
  rw [← inner_single_toEuclideanCLM A j]
  calc _ ≤ ‖EuclideanSpace.single j (1 : ℂ)‖ *
        ‖toEuclideanCLM (𝕜 := ℂ) A (EuclideanSpace.single j 1)‖ := norm_inner_le_norm _ _
    _ ≤ 1 * (‖toEuclideanCLM (𝕜 := ℂ) A‖ * ‖EuclideanSpace.single j (1 : ℂ)‖) := by
        gcongr
        · simp
        · exact (toEuclideanCLM (𝕜 := ℂ) A).le_opNorm _
    _ = ‖toEuclideanCLM (𝕜 := ℂ) A‖ := by simp

theorem norm_normalizedTrace_le (A : Matrix (Fin n) (Fin n) ℂ) :
    ‖(((n : ℝ)⁻¹ : ℝ) : ℂ) * A.trace‖ ≤ ‖toEuclideanCLM (𝕜 := ℂ) A‖ := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    simp [Matrix.trace]
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), Matrix.trace]
  rw [inv_mul_le_iff₀ (by exact_mod_cast hn)]
  calc ‖∑ j, A.diag j‖ ≤ ∑ j, ‖A j j‖ := norm_sum_le _ _
    _ ≤ ∑ _j : Fin n, ‖toEuclideanCLM (𝕜 := ℂ) A‖ :=
        Finset.sum_le_sum fun j _ => norm_inner_single_le A j
    _ = n * ‖toEuclideanCLM (𝕜 := ℂ) A‖ := by simp

theorem re_trace_mul_conjTranspose_le (A B : Matrix (Fin n) (Fin n) ℂ) :
    ((A * B)ᴴ * (A * B)).trace.re ≤ ‖toEuclideanCLM (𝕜 := ℂ) A‖ ^ 2 * (Bᴴ * B).trace.re := by
  rw [Matrix.trace, Matrix.trace, Complex.re_sum, Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [Matrix.diag_apply, Matrix.diag_apply, re_conjTranspose_mul_self_apply,
    re_conjTranspose_mul_self_apply, map_mul, mul_apply_eq_comp, ← mul_pow]
  gcongr
  exact (toEuclideanCLM (𝕜 := ℂ) A).le_opNorm _

theorem trace_mul_comm_of_isStarProjection {P Q : Matrix (Fin n) (Fin n) ℂ}
    (hP : IsStarProjection P) (hQ : IsStarProjection Q) :
    ((P * Q)ᴴ * (P * Q)).trace = (P * Q).trace :=
  (trace_mul_eq_trace_conjTranspose_mul_self hP hQ).symm

theorem norm_toEuclideanCLM_le_one {P : Matrix (Fin n) (Fin n) ℂ} (hP : IsStarProjection P) :
    ‖toEuclideanCLM (𝕜 := ℂ) P‖ ≤ 1 := by
  obtain ⟨_, hK⟩ := isStarProjection_iff_eq_starProjection_range.1
    (hP.map (toEuclideanCLM (𝕜 := ℂ) (n := Fin n)))
  rw [hK]
  exact Submodule.starProjection_norm_le _

end Matrices

section Sequences

variable (d : ℕ → ℕ)

def boundedSequences : StarSubalgebra ℂ ((l : ℕ) → Matrix (Fin (d l)) (Fin (d l)) ℂ) where
  carrier := {x | ∃ C, ∀ l, ‖toEuclideanCLM (𝕜 := ℂ) (x l)‖ ≤ C}
  mul_mem' := by
    rintro x y ⟨C, hC⟩ ⟨D, hD⟩
    refine ⟨C * D, fun l => ?_⟩
    change ‖toEuclideanCLM (𝕜 := ℂ) (x l * y l)‖ ≤ C * D
    rw [map_mul]
    exact (norm_mul_le _ _).trans
      (mul_le_mul (hC l) (hD l) (norm_nonneg _) ((norm_nonneg _).trans (hC l)))
  add_mem' := by
    rintro x y ⟨C, hC⟩ ⟨D, hD⟩
    refine ⟨C + D, fun l => ?_⟩
    change ‖toEuclideanCLM (𝕜 := ℂ) (x l + y l)‖ ≤ C + D
    rw [map_add]
    exact (norm_add_le _ _).trans (add_le_add (hC l) (hD l))
  algebraMap_mem' c := by
    refine ⟨‖c‖, fun l => ?_⟩
    change ‖toEuclideanCLM (𝕜 := ℂ) (algebraMap ℂ (Matrix (Fin (d l)) (Fin (d l)) ℂ) c)‖ ≤ ‖c‖
    rw [Algebra.algebraMap_eq_smul_one, map_smul, map_one]
    calc ‖c • (1 : EuclideanSpace ℂ (Fin (d l)) →L[ℂ] _)‖ ≤ ‖c‖ * ‖(1 : EuclideanSpace ℂ
          (Fin (d l)) →L[ℂ] _)‖ := norm_smul_le _ _
      _ ≤ ‖c‖ * 1 := by gcongr; exact ContinuousLinearMap.norm_id_le
      _ = ‖c‖ := mul_one _
  star_mem' := by
    rintro x ⟨C, hC⟩
    refine ⟨C, fun l => ?_⟩
    change ‖toEuclideanCLM (𝕜 := ℂ) (star (x l))‖ ≤ C
    rw [map_star, ContinuousLinearMap.star_eq_adjoint, LinearIsometryEquiv.norm_map]
    exact hC l

variable {d}

theorem mem_boundedSequences {x : (l : ℕ) → Matrix (Fin (d l)) (Fin (d l)) ℂ} :
    x ∈ boundedSequences d ↔ ∃ C, ∀ l, ‖toEuclideanCLM (𝕜 := ℂ) (x l)‖ ≤ C := Iff.rfl

theorem bounded_normalizedTrace (x : boundedSequences d) :
    ∃ C, ∀ l, ‖(((d l : ℝ)⁻¹ : ℝ) : ℂ) * (x.1 l).trace‖ ≤ C := by
  obtain ⟨C, hC⟩ := mem_boundedSequences.1 x.2
  exact ⟨C, fun l => (norm_normalizedTrace_le _).trans (hC l)⟩

def ultraproductFunctional : boundedSequences d →ₗ[ℂ] ℂ where
  toFun x := ultralimit fun l => (((d l : ℝ)⁻¹ : ℝ) : ℂ) * (x.1 l).trace
  map_add' x y := by
    refine ultralimit_eq_of_tendsto (bounded_normalizedTrace (x + y)) ?_
    have h := (tendsto_ultralimit (bounded_normalizedTrace x)).add
      (tendsto_ultralimit (bounded_normalizedTrace y))
    refine h.congr fun l => ?_
    change _ = (((d l : ℝ)⁻¹ : ℝ) : ℂ) * (x.1 l + y.1 l).trace
    rw [Matrix.trace_add, mul_add]
  map_smul' c x := by
    refine ultralimit_eq_of_tendsto (bounded_normalizedTrace (c • x)) ?_
    have h := (tendsto_ultralimit (bounded_normalizedTrace x)).const_mul c
    refine h.congr fun l => ?_
    change _ = (((d l : ℝ)⁻¹ : ℝ) : ℂ) * (c • x.1 l).trace
    rw [Matrix.trace_smul, smul_eq_mul, mul_left_comm]

theorem ultraproductFunctional_apply (x : boundedSequences d) :
    ultraproductFunctional x = ultralimit fun l => (((d l : ℝ)⁻¹ : ℝ) : ℂ) * (x.1 l).trace := rfl

theorem tendsto_ultraproductFunctional (x : boundedSequences d) :
    Tendsto (fun l => (((d l : ℝ)⁻¹ : ℝ) : ℂ) * (x.1 l).trace) (hyperfilter ℕ : Filter ℕ)
      (𝓝 (ultraproductFunctional x)) :=
  tendsto_ultralimit (bounded_normalizedTrace x)

theorem normalizedTrace_conjTranspose_mul_self_nonneg {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    0 ≤ (((n : ℝ)⁻¹ : ℝ) : ℂ) * (Aᴴ * A).trace :=
  mul_nonneg (Complex.zero_le_real.2 (by positivity))
    (posSemidef_conjTranspose_mul_self A).trace_nonneg

theorem re_normalizedTrace {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    ((((n : ℝ)⁻¹ : ℝ) : ℂ) * A.trace).re = (n : ℝ)⁻¹ * A.trace.re :=
  Complex.re_ofReal_mul _ _

def ultraproductTrace (hd : ∀ l, 0 < d l) : TracialFunctional (boundedSequences d) where
  toLinearMap := ultraproductFunctional
  map_one := by
    refine ultralimit_eq_of_tendsto (bounded_normalizedTrace 1) (tendsto_const_nhds.congr ?_)
    intro l
    change (1 : ℂ) = (((d l : ℝ)⁻¹ : ℝ) : ℂ) * (1 : Matrix (Fin (d l)) (Fin (d l)) ℂ).trace
    rw [Matrix.trace_one, Fintype.card_fin]
    have : (d l : ℂ) = ((d l : ℝ) : ℂ) := by norm_cast
    rw [this, ← Complex.ofReal_mul, inv_mul_cancel₀ (by exact_mod_cast (hd l).ne'),
      Complex.ofReal_one]
  nonneg x := ge_of_tendsto' (tendsto_ultraproductFunctional (star x * x)) fun l =>
    normalizedTrace_conjTranspose_mul_self_nonneg (x.1 l)
  map_mul_comm x y := by
    rw [ultraproductFunctional_apply, ultraproductFunctional_apply]
    congr 1
    funext l
    change (((d l : ℝ)⁻¹ : ℝ) : ℂ) * (x.1 l * y.1 l).trace =
      (((d l : ℝ)⁻¹ : ℝ) : ℂ) * (y.1 l * x.1 l).trace
    rw [Matrix.trace_mul_comm]
  bounded a := by
    obtain ⟨C, hC⟩ := mem_boundedSequences.1 a.2
    refine ⟨C ^ 2, fun b => ?_⟩
    have h1 := (Complex.continuous_re.tendsto _).comp
      (tendsto_ultraproductFunctional (star (a * b) * (a * b)))
    have h2 := ((Complex.continuous_re.tendsto _).comp
      (tendsto_ultraproductFunctional (star b * b))).const_mul (C ^ 2)
    refine le_of_tendsto_of_tendsto' h1 h2 fun l => ?_
    change ((((d l : ℝ)⁻¹ : ℝ) : ℂ) * ((a.1 l * b.1 l)ᴴ * (a.1 l * b.1 l)).trace).re ≤
      C ^ 2 * ((((d l : ℝ)⁻¹ : ℝ) : ℂ) * ((b.1 l)ᴴ * b.1 l).trace).re
    rw [re_normalizedTrace, re_normalizedTrace, mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (re_trace_mul_conjTranspose_le _ _).trans ?_
    have h0 : 0 ≤ ((b.1 l)ᴴ * b.1 l).trace.re :=
      (Complex.le_def.1 (posSemidef_conjTranspose_mul_self (b.1 l)).trace_nonneg).1
    gcongr
    exact hC l

theorem ultraproductTrace_apply (hd : ∀ l, 0 < d l) (x : boundedSequences d) :
    (ultraproductTrace hd).toLinearMap x = ultraproductFunctional x := rfl

end Sequences

namespace TracialFunctional

variable {D : Type} [Ring D] [StarRing D] [Algebra ℂ D] [StarModule ℂ D]
  (φ : TracialFunctional D)

theorem leftRep_eq_zero {x : D} (hx : φ.toLinearMap (star x * x) = 0) : φ.leftRep x = 0 := by
  refine φ.ext_coe fun b => ?_
  rw [leftRep_coe, zero_apply]
  obtain ⟨C, hC⟩ := φ.bounded (star b)
  have h1 := hC (star x)
  have e1 : star (star b * star x) * (star b * star x) = x * (b * star b) * star x := by
    simp only [star_mul, star_star, mul_assoc]
  have hxx : φ.toLinearMap (star (star x) * star x) = 0 := by
    rw [star_star, φ.map_mul_comm, hx]
  rw [e1, hxx, Complex.zero_re, mul_zero] at h1
  have e2 : φ.toLinearMap (star (x * b) * (x * b)) =
      φ.toLinearMap (x * (b * star b) * star x) := by
    calc φ.toLinearMap (star (x * b) * (x * b)) =
          φ.toLinearMap (star b * (star x * (x * b))) := by rw [star_mul, mul_assoc]
      _ = φ.toLinearMap (star x * (x * b) * star b) := φ.map_mul_comm _ _
      _ = φ.toLinearMap (star x * (x * b * star b)) := by simp only [mul_assoc]
      _ = φ.toLinearMap (x * b * star b * star x) := φ.map_mul_comm _ _
      _ = φ.toLinearMap (x * (b * star b) * star x) := by simp only [mul_assoc]
  have h2 := φ.norm_toPreGNS_sq (x * b)
  rw [e2] at h2
  have h3 : ‖φ.toPreGNS (x * b)‖ = 0 := by
    have h4 : ‖φ.toPreGNS (x * b)‖ ^ 2 ≤ 0 := by
      rw [h2]
      exact h1
    nlinarith [norm_nonneg (φ.toPreGNS (x * b))]
  rw [← norm_eq_zero, UniformSpace.Completion.norm_coe]
  exact h3

end TracialFunctional

theorem complementTracialRank_le_of_mem_traceApproximateValues (G : Graph) (hG : 0 < G.n)
    {c : ℝ} (hc : c ∈ traceApproximateValues G) : complementTracialRank G ≤ c := by
  classical
  obtain ⟨hc0, h⟩ := hc
  choose d r P hr hP hcost hov using fun l : ℕ => h (1 / ((l : ℝ) + 1)) (by positivity)
  have v0 : Fin G.n := ⟨0, hG⟩
  have hrd : ∀ l, r l ≤ d l := fun l => by
    rw [← (hP l v0).2]
    exact Matrix.rank_le_width _
  have hd : ∀ l, 0 < d l := fun l => (hr l).trans_le (hrd l)
  have hrd1 : ∀ l, (1 : ℝ) ≤ d l / r l := fun l => by
    rw [le_div_iff₀ (by exact_mod_cast hr l), one_mul]
    exact_mod_cast hrd l
  have hc1 : 1 ≤ c := by
    by_contra hlt
    obtain ⟨l, hl⟩ := exists_nat_one_div_lt (sub_pos.2 (not_le.1 hlt))
    have := (hrd1 l).trans (hcost l)
    linarith
  have hcpos : 0 < c := by linarith
  let Q : Fin G.n → boundedSequences d := fun v =>
    ⟨fun l => P l v, mem_boundedSequences.2 ⟨1, fun l => norm_toEuclideanCLM_le_one (hP l v).1⟩⟩
  have hQ : ∀ v, IsStarProjection (Q v) := fun v =>
    ⟨Subtype.ext (funext fun l => (hP l v).1.isIdempotentElem.eq),
      Subtype.ext (funext fun l => (hP l v).1.isSelfAdjoint.star_eq)⟩
  let φ := ultraproductTrace hd
  have hR : ∀ v w, ¬ G.rel v w → φ.leftRep (Q v) * φ.leftRep (Q w) = 0 := by
    intro v w hvw
    rw [← φ.leftRep_mul]
    refine φ.leftRep_eq_zero ?_
    change ultraproductFunctional (star (Q v * Q w) * (Q v * Q w)) = 0
    refine ultralimit_eq_of_tendsto (bounded_normalizedTrace _)
      (tendsto_hyperfilter_of_tendsto ?_)
    have hsq : ∀ l, (((d l : ℝ)⁻¹ : ℝ) : ℂ) * ((star (Q v * Q w) * (Q v * Q w)).1 l).trace =
        (((d l : ℝ)⁻¹ * (P l v * P l w).trace.re : ℝ) : ℂ) := by
      intro l
      change (((d l : ℝ)⁻¹ : ℝ) : ℂ) * ((P l v * P l w)ᴴ * (P l v * P l w)).trace = _
      rw [trace_mul_comm_of_isStarProjection (hP l v).1 (hP l w).1]
      have him : (P l v * P l w).trace = ((P l v * P l w).trace.re : ℂ) := by
        have h0 := (Complex.le_def.1 (posSemidef_conjTranspose_mul_self
          (P l v * P l w)).trace_nonneg).2
        rw [trace_mul_comm_of_isStarProjection (hP l v).1 (hP l w).1] at h0
        exact Complex.ext rfl (by simpa using h0.symm)
      conv_lhs => rw [him]
      rw [← Complex.ofReal_mul]
    refine Tendsto.congr (fun l => (hsq l).symm) ?_
    rw [← Complex.ofReal_zero]
    refine (Complex.continuous_ofReal.tendsto 0).comp ?_
    have hnn : ∀ l, 0 ≤ (d l : ℝ)⁻¹ * (P l v * P l w).trace.re := fun l => by
      have h0 := (Complex.le_def.1 (posSemidef_conjTranspose_mul_self
        (P l v * P l w)).trace_nonneg).1
      rw [trace_mul_comm_of_isStarProjection (hP l v).1 (hP l w).1] at h0
      exact mul_nonneg (by positivity) h0
    refine squeeze_zero hnn (fun l => ?_) tendsto_one_div_add_atTop_nhds_zero_nat
    rw [inv_mul_eq_div]
    exact hov l v w hvw
  have hle : ∀ v, c⁻¹ ≤ (⟪φ.cyclicVector, φ.leftRep (Q v) φ.cyclicVector⟫_ℂ).re := by
    intro v
    rw [φ.inner_cyclicVector_leftRep]
    change c⁻¹ ≤ (ultraproductFunctional (Q v)).re
    have h1 := (Complex.continuous_re.tendsto _).comp (tendsto_ultraproductFunctional (Q v))
    have h2 : Tendsto (fun l : ℕ => (c + 1 / ((l : ℝ) + 1))⁻¹) (hyperfilter ℕ : Filter ℕ)
        (𝓝 c⁻¹) := by
      refine tendsto_hyperfilter_of_tendsto ?_
      have := (tendsto_const_nhds (x := c)).add tendsto_one_div_add_atTop_nhds_zero_nat
      rw [add_zero] at this
      exact this.inv₀ hcpos.ne'
    refine le_of_tendsto_of_tendsto' h2 h1 fun l => ?_
    change (c + 1 / ((l : ℝ) + 1))⁻¹ ≤ ((((d l : ℝ)⁻¹ : ℝ) : ℂ) * (P l v).trace).re
    rw [re_normalizedTrace, trace_eq_rank (hP l v).1.isIdempotentElem, (hP l v).2,
      Complex.natCast_re, inv_mul_eq_div]
    have hrR : (0 : ℝ) < r l := by exact_mod_cast hr l
    have hdR : (0 : ℝ) < d l := by exact_mod_cast hd l
    have h3 := inv_anti₀ (div_pos hdR hrR) (hcost l)
    rwa [inv_div] at h3
  have key := inv_mem_relationTracialValues_of_centralizer (Set.range φ.rightRep)
    φ.cyclicVector φ.inner_cyclicVector_self (fun T hT U hU => φ.inner_cyclicVector_mul_comm hT hU)
    (R := G.rel) (fun v => φ.leftRep (Q v)) (fun v => φ.leftRep_mem_centralizer _)
    (fun v => φ.isStarProjection_leftRep (hQ v)) hR (inv_pos.2 hcpos) hle
  rw [inv_inv] at key
  exact csInf_le relationTracialValues_bddBelow key

theorem complementTracialRank_le_complementApproximateProjectiveRank (G : Graph) :
    complementTracialRank G ≤ complementApproximateProjectiveRank G := by
  have hne : (traceApproximateValues G).Nonempty :=
    (approximateValues_nonempty G).mono (approximateValues_subset_traceApproximateValues G)
  rcases Nat.eq_zero_or_pos G.n with hG | hG
  · rw [complementTracialRank_of_isEmpty G hG]
    exact le_csInf (approximateValues_nonempty G) fun c hc => hc.1
  rw [← complementApproximateProjectiveRankNormalizedTrace_eq_complementApproximateProjectiveRank,
    complementApproximateProjectiveRankNormalizedTrace_eq]
  exact le_csInf hne fun c hc => complementTracialRank_le_of_mem_traceApproximateValues G hG hc

theorem approximateProjectiveRankBounds : ApproximateProjectiveRankBounds :=
  ⟨complementApproximateProjectiveRankNormalizedTrace_eq_complementApproximateProjectiveRank,
    complementTracialRank_le_complementApproximateProjectiveRank,
    complementApproximateProjectiveRank_le⟩

end B0189

end
