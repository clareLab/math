module

public import B0142.Limit.Covariance
public import B0142.Limit.Variance
public import B0142.Sharp.Gram
public import B0142.Sharp.Refined
public import Mathlib.Topology.MetricSpace.Sequences

@[expose] public section

namespace B0142

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal RealInnerProductSpace

theorem sum_fiber_mul_eq {n n' : ℕ} (σ : Fin n → Fin n') (G : Fin n' → Fin n' → ℝ)
    (I : Fin n → Fin n → ℝ) :
    ∑ j, ∑ l, G j l * ∑ i with σ i = j, ∑ i' with σ i' = l, I i i' =
      ∑ i, ∑ i', G (σ i) (σ i') * I i i' := by
  have h1 : ∀ j, ∑ l, G j l * ∑ i with σ i = j, ∑ i' with σ i' = l, I i i' =
      ∑ i with σ i = j, ∑ i', G (σ i) (σ i') * I i i' := by
    intro j
    have e : ∀ l, G j l * ∑ i with σ i = j, ∑ i' with σ i' = l, I i i' =
        ∑ i with σ i = j, ∑ i' with σ i' = l, G (σ i) (σ i') * I i i' := by
      intro l
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i' hi' ↦ ?_
      rw [(Finset.mem_filter.1 hi).2, (Finset.mem_filter.1 hi').2]
    simp_rw [e]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact Finset.sum_fiberwise Finset.univ σ (fun i' ↦ G (σ i) (σ i') * I i i')
  simp_rw [h1]
  exact Finset.sum_fiberwise Finset.univ σ (fun i ↦ ∑ i', G (σ i) (σ i') * I i i')

theorem sum_filter_mem_eq {n n' : ℕ} (σ : Fin n → Fin n') (A : Finset (Fin n')) (f : Fin n → ℝ) :
    ∑ j ∈ A, ∑ i with σ i = j, f i = ∑ i with σ i ∈ A, f i := by
  classical
  rw [Finset.sum_filter, ← Finset.sum_fiberwise Finset.univ σ]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j ↦ j ∈ A)]
  have h0 : ∑ j with j ∉ A, ∑ i with σ i = j, (if σ i ∈ A then f i else 0) = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ Finset.sum_eq_zero fun i hi ↦ ?_
    have h1 : σ i ∉ A := by rw [(Finset.mem_filter.1 hi).2]; exact (Finset.mem_filter.1 hj).2
    simp [h1]
  rw [h0, add_zero, Finset.filter_mem_eq_inter, Finset.univ_inter]
  refine Finset.sum_congr rfl fun j hj ↦ Finset.sum_congr rfl fun i hi ↦ ?_
  have h1 : σ i ∈ A := by rw [(Finset.mem_filter.1 hi).2]; exact hj
  simp [h1]

variable {d n : ℕ}

theorem abs_sub_mul_sum_le {M : EuclideanSpace ℝ (Fin d) → Fin n → ℝ} {p : Fin n → ℝ}
    (hM0 : ∀ x i, 0 ≤ M x i) (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin n) : |M x i - p i * ∑ l, M x l| ≤ ∑ l, M x l := by
  have hMS : M x i ≤ ∑ l, M x l :=
    Finset.single_le_sum (fun l _ ↦ hM0 x l) (Finset.mem_univ i)
  have hS0 : 0 ≤ ∑ l, M x l := Finset.sum_nonneg fun l _ ↦ hM0 x l
  rw [abs_le]
  constructor <;> nlinarith [hM0 x i, hp0 i, hp1 i]

theorem integrable_mul_div_sum {M : EuclideanSpace ℝ (Fin d) → Fin n → ℝ}
    (hMc : ∀ i, Continuous fun x ↦ M x i)
    (hMi : ∀ i, Integrable (fun x ↦ M x i) (stdGaussian (EuclideanSpace ℝ (Fin d))))
    (hS : ∀ x, 0 < ∑ l, M x l)
    (a b : EuclideanSpace ℝ (Fin d) → ℝ) (ha : Continuous a) (hb : Continuous b)
    (haS : ∀ x, |a x| ≤ ∑ l, M x l) (hbS : ∀ x, |b x| ≤ ∑ l, M x l) :
    Integrable (fun x ↦ a x * b x / ∑ l, M x l) (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  have hSc : Continuous fun x ↦ ∑ l, M x l := continuous_finsetSum _ fun l _ ↦ hMc l
  have hSi : Integrable (fun x ↦ ∑ l, M x l) (stdGaussian (EuclideanSpace ℝ (Fin d))) :=
    integrable_finsetSum _ fun l _ ↦ hMi l
  refine hSi.mono' ((ha.mul hb).div hSc fun x ↦ (hS x).ne').aestronglyMeasurable
    (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (hS x), div_le_iff₀ (hS x), abs_mul]
  have := mul_le_mul (haS x) (hbS x) (abs_nonneg _) (hS x).le
  nlinarith

theorem false_of_finite_values {r η : ℝ} (hη : 0 < η) {ψ : ℝ → ℝ} (hψm : Measurable ψ)
    (hψ1 : ∀ s, 0 < s → s ≤ 2 → (s - 1) ^ 2 / 4 ≤ ψ s) (hψ2 : ∀ s, 2 ≤ s → s / 8 ≤ ψ s)
    (hψ3 : ∀ s, |s - 1| ≤ 1 / 2 → |ψ s - (s - 1) ^ 2 / 2| ≤ 4 * |s - 1| ^ 3)
    {d : ℕ → ℕ} {M : ∀ k, EuclideanSpace ℝ (Fin (d k)) → Fin n → ℝ} {p : ℕ → Fin n → ℝ}
    {g : ℕ → Fin n → Fin n → ℝ} {J : ℕ → ℝ} {I : ℕ → Fin n → Fin n → ℝ}
    (hM0 : ∀ k x i, 0 ≤ M k x i) (hMc : ∀ k i, Continuous fun x ↦ M k x i)
    (hMi : ∀ k i, Integrable (fun x ↦ M k x i) (stdGaussian (EuclideanSpace ℝ (Fin (d k)))))
    (hp : ∀ k i, ∫ x, M k x i ∂stdGaussian (EuclideanSpace ℝ (Fin (d k))) = p k i)
    (hsum : ∀ k, ∑ i, p k i = 1)
    (hpos : ∀ k (A : Finset (Fin n)), 0 < ∑ i ∈ A, p k i → ∀ x, 0 < ∑ i ∈ A, M k x i)
    (hlog : ∀ k (A : Finset (Fin n)), 0 < ∑ i ∈ A, p k i →
      ConvexOn ℝ univ fun x ↦ log (∑ i ∈ A, M k x i))
    (hψi : ∀ k, Integrable (fun x ↦ ψ (∑ i, M k x i))
      (stdGaussian (EuclideanSpace ℝ (Fin (d k)))))
    (hJ : ∀ k, ∫ x, ψ (∑ i, M k x i) ∂stdGaussian (EuclideanSpace ℝ (Fin (d k))) = J k)
    (hJk : ∀ k, J k ≤ 1 / ((k : ℝ) + 64))
    (hI : ∀ k i j, ∫ x, (M k x i - p k i * ∑ l, M k x l) * (M k x j - p k j * ∑ l, M k x l) /
      ∑ l, M k x l ∂stdGaussian (EuclideanSpace ℝ (Fin (d k))) = I k i j)
    (hIi : ∀ k i, I k i i ≤ 2 ^ 41 * (p k i * √(J k) + J k))
    (hg : ∀ k i j, |g k i j| ≤ r)
    (hviol : ∀ k, 2 * √(J k) * √(∑ i, ∑ j, p k i * p k j * centredGram (p k) (g k) i j ^ 2) +
      η * √(J k) < ∑ i, ∑ j, g k i j * I k i j) : False := by
  classical
  have hp0 : ∀ k i, 0 ≤ p k i := fun k i ↦ by
    rw [← hp]; exact integral_nonneg fun x ↦ hM0 k x i
  have hp1 : ∀ k i, p k i ≤ 1 := fun k i ↦ by
    have := Finset.single_le_sum (fun j _ ↦ hp0 k j) (Finset.mem_univ i)
    rwa [hsum] at this
  have hSpos : ∀ k x, 0 < ∑ i, M k x i := fun k x ↦
    hpos k Finset.univ (by rw [hsum]; norm_num) x
  have hD : ∀ k x i, |M k x i - p k i * ∑ l, M k x l| ≤ ∑ l, M k x l := fun k x i ↦
    abs_sub_mul_sum_le (hM0 k) (hp0 k) (hp1 k) x i
  have hDc : ∀ k i, Continuous fun x ↦ M k x i - p k i * ∑ l, M k x l := fun k i ↦
    (hMc k i).sub (continuous_const.mul (continuous_finsetSum _ fun l _ ↦ hMc k l))
  have hIint : ∀ k (a b : EuclideanSpace ℝ (Fin (d k)) → ℝ), Continuous a → Continuous b →
      (∀ x, |a x| ≤ ∑ l, M k x l) → (∀ x, |b x| ≤ ∑ l, M k x l) →
      Integrable (fun x ↦ a x * b x / ∑ l, M k x l)
        (stdGaussian (EuclideanSpace ℝ (Fin (d k)))) :=
    fun k a b ha hb haS hbS ↦ integrable_mul_div_sum (hMc k) (hMi k) (hSpos k) a b ha hb haS hbS
  have hJ0 : ∀ k, 0 ≤ J k := fun k ↦ by
    rw [← hJ]; exact integral_nonneg fun x ↦ nonneg_of_divergence_bounds hψ1 hψ2 (hSpos k x)
  have hI0 : ∀ k i, 0 ≤ I k i i := fun k i ↦ by
    rw [← hI]; exact integral_nonneg fun x ↦ div_nonneg (mul_self_nonneg _) (hSpos k x).le
  have hIs : ∀ k i j, I k i j = I k j i := fun k i j ↦ by
    rw [← hI, ← hI]
    congr 1
    funext x
    ring
  have hCS : ∀ k i j, I k i j ^ 2 ≤ I k i i * I k j j := by
    intro k i j
    have hSc : Continuous fun x ↦ ∑ l, M k x l := continuous_finsetSum _ fun l _ ↦ hMc k l
    have hfc : ∀ i, Continuous fun x ↦ (M k x i - p k i * ∑ l, M k x l) / √(∑ l, M k x l) :=
      fun i ↦ (hDc k i).div hSc.sqrt fun x ↦ (Real.sqrt_pos.2 (hSpos k x)).ne'
    have hf2 : ∀ i x, ((M k x i - p k i * ∑ l, M k x l) / √(∑ l, M k x l)) ^ 2 =
        (M k x i - p k i * ∑ l, M k x l) * (M k x i - p k i * ∑ l, M k x l) / ∑ l, M k x l :=
      fun i x ↦ by rw [div_pow, Real.sq_sqrt (hSpos k x).le, sq]
    have hfg : ∀ x, (M k x i - p k i * ∑ l, M k x l) / √(∑ l, M k x l) *
        ((M k x j - p k j * ∑ l, M k x l) / √(∑ l, M k x l)) =
        (M k x i - p k i * ∑ l, M k x l) * (M k x j - p k j * ∑ l, M k x l) / ∑ l, M k x l :=
      fun x ↦ by rw [div_mul_div_comm, Real.mul_self_sqrt (hSpos k x).le]
    have hi2 : ∀ i, Integrable (fun x ↦ ((M k x i - p k i * ∑ l, M k x l) /
        √(∑ l, M k x l)) ^ 2) (stdGaussian (EuclideanSpace ℝ (Fin (d k)))) := fun i ↦ by
      simp_rw [hf2]
      exact hIint k _ _ (hDc k i) (hDc k i) (fun x ↦ hD k x i) (fun x ↦ hD k x i)
    have h := sq_integral_mul_le (hfc i).aestronglyMeasurable (hfc j).aestronglyMeasurable
      (hi2 i) (hi2 j)
    simp_rw [hfg, hf2] at h
    rw [← hI, ← hI, ← hI]
    exact h
  have hJpos : ∀ k, 0 < J k := by
    intro k
    rcases (hJ0 k).eq_or_lt with h | h
    · exfalso
      have hii : ∀ i, I k i i = 0 := fun i ↦ le_antisymm (by
        have := hIi k i
        rw [← h, Real.sqrt_zero] at this
        simpa using this) (hI0 k i)
      have hz : ∀ i j, I k i j = 0 := fun i j ↦ by
        have := hCS k i j
        rw [hii i, hii j, mul_zero] at this
        exact (pow_eq_zero_iff two_ne_zero).1 (le_antisymm this (sq_nonneg _))
      have := hviol k
      simp only [hz, mul_zero, Finset.sum_const_zero, ← h, Real.sqrt_zero, zero_mul,
        add_zero] at this
      linarith
    · exact h
  have hJlim : Tendsto J atTop (𝓝 0) := by
    refine squeeze_zero hJ0 hJk ?_
    have : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 64)) atTop atTop :=
      tendsto_atTop_add_const_right _ 64 tendsto_natCast_atTop_atTop
    refine this.inv_tendsto_atTop.congr fun k ↦ ?_
    simp only [Pi.inv_apply, one_div]
  have hJ64 : ∀ k, J k ≤ 1 / 64 := fun k ↦
    (hJk k).trans (one_div_le_one_div_of_le (by norm_num) (by linarith [k.cast_nonneg (α := ℝ)]))
  set τ : ℕ → ℝ := fun k ↦ √(√(J k)) with hτdef
  have hτ : ∀ k, 0 < τ k := fun k ↦ Real.sqrt_pos.2 (Real.sqrt_pos.2 (hJpos k))
  have hτ2 : ∀ k, τ k ^ 2 = √(J k) := fun k ↦ Real.sq_sqrt (Real.sqrt_nonneg _)
  have hτ4 : ∀ k, τ k ^ 4 = J k := fun k ↦ by
    rw [show τ k ^ 4 = (τ k ^ 2) ^ 2 by ring, hτ2, Real.sq_sqrt (hJ0 k)]
  have hτ8 : ∀ k, τ k ^ 2 ≤ 1 / 8 := fun k ↦ by
    rw [hτ2, show (1 : ℝ) / 8 = √(1 / 64) by
      rw [show (1 : ℝ) / 64 = (1 / 8) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (hJ64 k)
  have hτlim : Tendsto τ atTop (𝓝 0) := by
    rw [hτdef]
    simpa using hJlim.sqrt.sqrt
  have hn0 : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h
      have := hsum 0
      simp at this
    · exact h
  set i00 : Fin n := ⟨0, hn0⟩
  have hr0 : 0 ≤ r := (abs_nonneg _).trans (hg 0 i00 i00)
  have hbd : ∀ k, (p k, g k) ∈ Metric.closedBall (0 : (Fin n → ℝ) × (Fin n → Fin n → ℝ))
      (max 1 r) := by
    intro k
    rw [mem_closedBall_zero_iff, Prod.norm_def]
    refine max_le ?_ ?_
    · refine ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun i ↦ ?_).trans (le_max_left _ _)
      rw [Real.norm_eq_abs, abs_of_nonneg (hp0 k i)]
      exact hp1 k i
    · refine ((pi_norm_le_iff_of_nonneg hr0).2 fun i ↦
        (pi_norm_le_iff_of_nonneg hr0).2 fun j ↦ ?_).trans (le_max_right _ _)
      rw [Real.norm_eq_abs]
      exact hg k i j
  obtain ⟨q, -, φ₁, hφ₁, hlim⟩ := tendsto_subseq_of_bounded Metric.isBounded_closedBall hbd
  set m : Fin n → ℝ := q.1 with hmdef
  set G0 : Fin n → Fin n → ℝ := q.2 with hG0def
  have hpl : ∀ i, Tendsto (fun k ↦ p (φ₁ k) i) atTop (𝓝 (m i)) := fun i ↦
    tendsto_pi_nhds.1 ((continuous_fst.tendsto q).comp hlim) i
  have hgl : ∀ i j, Tendsto (fun k ↦ g (φ₁ k) i j) atTop (𝓝 (G0 i j)) := fun i j ↦
    tendsto_pi_nhds.1 (tendsto_pi_nhds.1 ((continuous_snd.tendsto q).comp hlim) i) j
  have hm0 : ∀ i, 0 ≤ m i := fun i ↦ ge_of_tendsto' (hpl i) fun k ↦ hp0 _ i
  have hm1 : ∑ i, m i = 1 := by
    have h1 : Tendsto (fun k ↦ ∑ i, p (φ₁ k) i) atTop (𝓝 (∑ i, m i)) :=
      tendsto_finsetSum _ fun i _ ↦ hpl i
    simp only [hsum] at h1
    exact tendsto_nhds_unique h1 tendsto_const_nhds
  obtain ⟨i0, hi0⟩ : ∃ i, m i ≠ 0 := by
    by_contra h
    have h' : ∀ i, m i = 0 := fun i ↦ by_contra fun hi ↦ h ⟨i, hi⟩
    simp [h'] at hm1
  set n' := Fintype.card {i // m i ≠ 0} with hn'def
  set e : {i // m i ≠ 0} ≃ Fin n' := Fintype.equivFin _ with hedef
  set σ : Fin n → Fin n' := fun i ↦ if h : m i ≠ 0 then e ⟨i, h⟩ else e ⟨i0, hi0⟩ with hσdef
  set rep : Fin n' → Fin n := fun j ↦ (e.symm j).1 with hrepdef
  have hrep : ∀ j, m (rep j) ≠ 0 := fun j ↦ (e.symm j).2
  have hσrep : ∀ j, σ (rep j) = j := fun j ↦ by
    show (if h : m (rep j) ≠ 0 then e ⟨rep j, h⟩ else e ⟨i0, hi0⟩) = j
    split_ifs with h
    · exact (congrArg e (Subtype.coe_eta _ _)).trans (e.apply_symm_apply j)
    · exact absurd (hrep j) h
  have hrepσ : ∀ i, m i ≠ 0 → rep (σ i) = i := fun i hi ↦ by
    show (e.symm (if h : m i ≠ 0 then e ⟨i, h⟩ else e ⟨i0, hi0⟩)).1 = i
    split_ifs
    rw [e.symm_apply_apply]
  have hm'eq : ∀ j, ∑ i with σ i = j, m i = m (rep j) := fun j ↦ by
    rw [Finset.sum_eq_single (rep j)]
    · intro i hi hne
      by_contra hmi
      exact hne (by rw [← hrepσ i hmi, (Finset.mem_filter.1 hi).2])
    · intro h
      exact (h (Finset.mem_filter.2 ⟨Finset.mem_univ _, hσrep j⟩)).elim
  have hm'pos : ∀ j, 0 < m (rep j) := fun j ↦ lt_of_le_of_ne (hm0 _) (hrep j).symm
  obtain ⟨k0, hk0⟩ := eventually_atTop.1 (Filter.eventually_all.2 fun j ↦
    (hpl (rep j)).eventually (lt_mem_nhds (hm'pos j)))
  set φ : ℕ → ℕ := fun k ↦ φ₁ (k + k0) with hφdef
  have hφ : StrictMono φ := hφ₁.comp fun a b h ↦ Nat.add_lt_add_right h k0
  have hφpos : ∀ k j, 0 < p (φ k) (rep j) := fun k j ↦ hk0 (k + k0) (Nat.le_add_left _ _) j
  have hpφ : ∀ i, Tendsto (fun k ↦ p (φ k) i) atTop (𝓝 (m i)) := fun i ↦
    (hpl i).comp (tendsto_add_atTop_nat k0)
  have hgφ : ∀ i j, Tendsto (fun k ↦ g (φ k) i j) atTop (𝓝 (G0 i j)) := fun i j ↦
    (hgl i j).comp (tendsto_add_atTop_nat k0)
  have hfibpos : ∀ k j, 0 < ∑ i with σ i = j, p (φ k) i := fun k j ↦
    lt_of_lt_of_le (hφpos k j) (Finset.single_le_sum (fun i _ ↦ hp0 _ i)
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, hσrep j⟩))
  have hI' : ∀ k j l, ∫ x, ((∑ i with σ i = j, M k x i) -
      (∑ i with σ i = j, p k i) * ∑ i, M k x i) * ((∑ i with σ i = l, M k x i) -
        (∑ i with σ i = l, p k i) * ∑ i, M k x i) / ∑ i, M k x i
          ∂stdGaussian (EuclideanSpace ℝ (Fin (d k))) =
      ∑ i with σ i = j, ∑ i' with σ i' = l, I k i i' := by
    intro k j l
    have e : ∀ x, ((∑ i with σ i = j, M k x i) - (∑ i with σ i = j, p k i) * ∑ i, M k x i) *
        ((∑ i with σ i = l, M k x i) - (∑ i with σ i = l, p k i) * ∑ i, M k x i) /
          ∑ i, M k x i = ∑ i with σ i = j, ∑ i' with σ i' = l,
            (M k x i - p k i * ∑ l, M k x l) * (M k x i' - p k i' * ∑ l, M k x l) /
              ∑ l, M k x l := fun x ↦ by
      rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
        Finset.sum_mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_div]
    simp_rw [e]
    rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun i' _ ↦
      hIint k _ _ (hDc k i) (hDc k i') (fun x ↦ hD k x i) (fun x ↦ hD k x i')]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum _ fun i' _ ↦
      hIint k _ _ (hDc k i) (hDc k i') (fun x ↦ hD k x i) (fun x ↦ hD k x i')]
    exact Finset.sum_congr rfl fun i' _ ↦ hI k i i'
  have hS' : ∀ k x, ∑ j, ∑ i with σ i = j, M k x i = ∑ i, M k x i := fun k x ↦
    Finset.sum_fiberwise Finset.univ σ _
  have h0 : ∀ (h : Fin n → ℝ), (∀ i, m i = 0 → h i = 0) → ∑ j, h (rep j) = ∑ i, h i :=
    fun h hh ↦ (sum_eq_sum_equiv e h hh).symm
  have hcg : ∀ j l, centredGram (fun j ↦ m (rep j)) (fun j l ↦ G0 (rep j) (rep l)) j l =
      centredGram m G0 (rep j) (rep l) := by
    intro j l
    have a1 := h0 (fun x ↦ m x * G0 (rep j) x) fun i hi ↦ by simp [hi]
    have a2 := h0 (fun x ↦ m x * G0 x (rep l)) fun i hi ↦ by simp [hi]
    have a3 := h0 (fun x ↦ ∑ x', m x * (m x' * G0 x x')) fun i hi ↦ by simp [hi]
    have a4 : ∀ a, ∑ b, m (rep a) * (m (rep b) * G0 (rep a) (rep b)) =
        ∑ x', m (rep a) * (m x' * G0 (rep a) x') := fun a ↦
      h0 (fun x' ↦ m (rep a) * (m x' * G0 (rep a) x')) fun i hi ↦ by simp [hi]
    unfold centredGram
    simp_rw [a4]
    rw [a1, a2, a3]
  have hF : ∑ j, ∑ l, m (rep j) * m (rep l) * centredGram m G0 (rep j) (rep l) ^ 2 =
      ∑ i, ∑ i', m i * m i' * centredGram m G0 i i' ^ 2 := by
    have b1 : ∀ j, ∑ l, m (rep j) * m (rep l) * centredGram m G0 (rep j) (rep l) ^ 2 =
        ∑ i', m (rep j) * m i' * centredGram m G0 (rep j) i' ^ 2 := fun j ↦
      h0 (fun i' ↦ m (rep j) * m i' * centredGram m G0 (rep j) i' ^ 2) fun i hi ↦ by simp [hi]
    simp_rw [b1]
    exact h0 (fun i ↦ ∑ i', m i * m i' * centredGram m G0 i i' ^ 2) fun i hi ↦ by simp [hi]
  obtain ⟨φ₂, hφ₂, T, hT, hTlim⟩ : ∃ φ₂ : ℕ → ℕ, StrictMono φ₂ ∧ ∃ T : ℝ,
      T ≤ 2 * √(∑ i, ∑ j, m i * m j * centredGram m G0 i j ^ 2) ∧
      Tendsto (fun k ↦ (∑ j, ∑ l, g (φ (φ₂ k)) (rep j) (rep l) *
        ∑ i with σ i = j, ∑ i' with σ i' = l, I (φ (φ₂ k)) i i') / √(J (φ (φ₂ k))))
          atTop (𝓝 T) := by
    rcases lt_or_ge 1 n' with hn' | hn'
    · have hm'pos' : ∀ j, 0 < ∑ i with σ i = j, m i := fun j ↦ by
        rw [hm'eq]; exact hm'pos j
      obtain ⟨φ₂, hφ₂, C, hC4, hCm, hconv, -⟩ := exists_limit_covariance (n := n') hn'
        (m := fun j ↦ ∑ i with σ i = j, m i) hm'pos' (d := fun k ↦ d (φ k))
        (M := fun k x j ↦ ∑ i with σ i = j, M (φ k) x i)
        (p := fun k j ↦ ∑ i with σ i = j, p (φ k) i) (ψ := ψ) (τ := fun k ↦ τ (φ k))
        (fun k x j ↦ hpos (φ k) _ (hfibpos k j) x)
        (fun k j ↦ continuous_finsetSum _ fun i _ ↦ hMc (φ k) i)
        (fun k A hA ↦ by
          obtain ⟨j0, hj0⟩ := hA
          have hpA : 0 < ∑ i with σ i ∈ A, p (φ k) i := by
            rw [← sum_filter_mem_eq]
            exact lt_of_lt_of_le (hfibpos k j0) (Finset.single_le_sum
              (f := fun j ↦ ∑ i with σ i = j, p (φ k) i)
              (fun j _ ↦ Finset.sum_nonneg fun i _ ↦ hp0 _ i) hj0)
          have := hlog (φ k) _ hpA
          simp_rw [sum_filter_mem_eq]
          exact this)
        (fun k j ↦ integrable_finsetSum _ fun i _ ↦ hMi (φ k) i)
        (fun k j ↦ by
          rw [integral_finsetSum _ fun i _ ↦ hMi (φ k) i]
          exact Finset.sum_congr rfl fun i _ ↦ hp (φ k) i)
        (fun k ↦ by rw [Finset.sum_fiberwise Finset.univ σ (fun i ↦ p (φ k) i)]; exact hsum _)
        (fun j ↦ tendsto_finsetSum _ fun i _ ↦ hpφ i) hψm hψ1 hψ2 hψ3
        (fun k ↦ by simp_rw [hS']; exact hψi _) (fun k ↦ hτ _) (fun k ↦ hτ8 _)
        (fun k ↦ by simp_rw [hS']; rw [hJ, hτ4]) (hτlim.comp hφ.tendsto_atTop)
      have hconv' : ∀ j l, Tendsto (fun k ↦ (∑ i with σ i = j, ∑ i' with σ i' = l,
          I (φ (φ₂ k)) i i') / √(J (φ (φ₂ k)))) atTop
            (𝓝 (C j l * √((∑ i with σ i = j, m i) * ∑ i with σ i = l, m i))) := by
        intro j l
        have h := hconv j l
        simp only [hS', hτ2, hI'] at h
        exact h
      have hCs : ∀ j l, C j l = C l j := by
        intro j l
        have h1 := hconv' j l
        have h2 := hconv' l j
        have e : ∀ k, ∑ i with σ i = l, ∑ i' with σ i' = j, I k i i' =
            ∑ i with σ i = j, ∑ i' with σ i' = l, I k i i' := fun k ↦ by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ hIs k b a
        simp_rw [e] at h2
        have h3 := tendsto_nhds_unique h1 h2
        rw [mul_comm (∑ i with σ i = l, m i)] at h3
        exact mul_right_cancel₀ (Real.sqrt_pos.2 (mul_pos (hm'pos' j) (hm'pos' l))).ne' h3
      refine ⟨φ₂, hφ₂, ∑ j, ∑ l, G0 (rep j) (rep l) *
        (C j l * √((∑ i with σ i = j, m i) * ∑ i with σ i = l, m i)), ?_, ?_⟩
      · have hmm := sum_mul_le_two_mul_sqrt (m := fun j ↦ ∑ i with σ i = j, m i)
          (fun j ↦ (hm'pos' j).le) (G := fun j l ↦ G0 (rep j) (rep l)) hCs hCm hC4
        refine hmm.trans (le_of_eq ?_)
        simp_rw [hm'eq, hcg]
        rw [hF]
      · have e : ∀ k, (∑ j, ∑ l, g (φ (φ₂ k)) (rep j) (rep l) *
            ∑ i with σ i = j, ∑ i' with σ i' = l, I (φ (φ₂ k)) i i') / √(J (φ (φ₂ k))) =
            ∑ j, ∑ l, g (φ (φ₂ k)) (rep j) (rep l) * ((∑ i with σ i = j, ∑ i' with σ i' = l,
              I (φ (φ₂ k)) i i') / √(J (φ (φ₂ k)))) := fun k ↦ by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_div]
          exact Finset.sum_congr rfl fun l _ ↦ by ring
        simp_rw [e]
        exact tendsto_finsetSum _ fun j _ ↦ tendsto_finsetSum _ fun l _ ↦
          ((hgφ _ _).comp hφ₂.tendsto_atTop).mul (hconv' j l)
    · refine ⟨id, strictMono_id, 0, by positivity, ?_⟩
      have hsub : ∀ a b : Fin n', a = b := fun a b ↦
        Fin.ext (by have := a.isLt; have := b.isLt; omega)
      have hfu : ∀ j, (Finset.univ.filter fun i ↦ σ i = j) = Finset.univ := fun j ↦
        Finset.filter_true_of_mem fun i _ ↦ hsub _ _
      have hz : ∀ k j l, ∑ i with σ i = j, ∑ i' with σ i' = l, I k i i' = 0 := by
        intro k j l
        rw [← hI' k j l, hfu j, hfu l, hsum]
        simp
      simp only [hz, mul_zero, Finset.sum_const_zero, zero_div, id]
      exact tendsto_const_nhds
  set ν : ℕ → ℕ := fun k ↦ φ (φ₂ k) with hνdef
  have hν : StrictMono ν := hφ.comp hφ₂
  have hpν : ∀ i, Tendsto (fun k ↦ p (ν k) i) atTop (𝓝 (m i)) := fun i ↦
    (hpφ i).comp hφ₂.tendsto_atTop
  have hgν : ∀ i j, Tendsto (fun k ↦ g (ν k) i j) atTop (𝓝 (G0 i j)) := fun i j ↦
    (hgφ i j).comp hφ₂.tendsto_atTop
  have hJν : Tendsto (fun k ↦ J (ν k)) atTop (𝓝 0) := hJlim.comp hν.tendsto_atTop
  have hsJν : Tendsto (fun k ↦ √(J (ν k))) atTop (𝓝 0) := by simpa using hJν.sqrt
  have hrem : Tendsto (fun k ↦ (∑ i, ∑ j, g (ν k) i j * I (ν k) i j -
      ∑ j, ∑ l, g (ν k) (rep j) (rep l) * ∑ i with σ i = j, ∑ i' with σ i' = l, I (ν k) i i') /
        √(J (ν k))) atTop (𝓝 0) := by
    have e : ∀ k, (∑ i, ∑ j, g (ν k) i j * I (ν k) i j -
        ∑ j, ∑ l, g (ν k) (rep j) (rep l) * ∑ i with σ i = j, ∑ i' with σ i' = l,
          I (ν k) i i') / √(J (ν k)) =
        ∑ i, ∑ i', (g (ν k) i i' - g (ν k) (rep (σ i)) (rep (σ i'))) * I (ν k) i i' /
          √(J (ν k)) := fun k ↦ by
      rw [sum_fiber_mul_eq σ (fun j l ↦ g (ν k) (rep j) (rep l)) (I (ν k)), ←
        Finset.sum_sub_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_sub_distrib, Finset.sum_div]
      exact Finset.sum_congr rfl fun i' _ ↦ by ring
    simp_rw [e]
    rw [show (0 : ℝ) = ∑ i : Fin n, ∑ i' : Fin n, (0 : ℝ) by simp]
    refine tendsto_finsetSum _ fun i _ ↦ tendsto_finsetSum _ fun i' _ ↦ ?_
    by_cases hii : m i ≠ 0 ∧ m i' ≠ 0
    · have e2 : ∀ k, (g (ν k) i i' - g (ν k) (rep (σ i)) (rep (σ i'))) * I (ν k) i i' /
          √(J (ν k)) = 0 := fun k ↦ by
        rw [hrepσ i hii.1, hrepσ i' hii.2, sub_self, zero_mul, zero_div]
      simp_rw [e2]
      exact tendsto_const_nhds
    · have hmm : m i * m i' = 0 := by
        by_contra h
        exact hii ⟨left_ne_zero_of_mul h, right_ne_zero_of_mul h⟩
      have hu : Tendsto (fun k ↦ 2 * r * 2 ^ 41 * √((p (ν k) i + √(J (ν k))) *
          (p (ν k) i' + √(J (ν k))))) atTop (𝓝 0) := by
        have h1 := (((hpν i).add hsJν).mul ((hpν i').add hsJν)).sqrt.const_mul (2 * r * 2 ^ 41)
        simpa [hmm] using h1
      refine squeeze_zero_norm (fun k ↦ ?_) hu
      set k' := ν k
      have hsJ : 0 < √(J k') := Real.sqrt_pos.2 (hJpos k')
      have hJs : J k' = √(J k') * √(J k') := (Real.mul_self_sqrt (hJ0 k')).symm
      have hc : |g k' i i' - g k' (rep (σ i)) (rep (σ i'))| ≤ 2 * r := by
        have := abs_sub (g k' i i') (g k' (rep (σ i)) (rep (σ i')))
        linarith [hg k' i i', hg k' (rep (σ i)) (rep (σ i'))]
      have hA : I k' i i ≤ 2 ^ 41 * √(J k') * (p k' i + √(J k')) := by
        have := hIi k' i
        nlinarith [hJs]
      have hB : I k' i' i' ≤ 2 ^ 41 * √(J k') * (p k' i' + √(J k')) := by
        have := hIi k' i'
        nlinarith [hJs]
      have hab : |I k' i i'| ≤ 2 ^ 41 * √(J k') * √((p k' i + √(J k')) *
          (p k' i' + √(J k'))) := by
        have h1 : |I k' i i'| ≤ √(I k' i i * I k' i' i') := Real.abs_le_sqrt (hCS k' i i')
        have h2 : I k' i i * I k' i' i' ≤ (2 ^ 41 * √(J k')) ^ 2 * ((p k' i + √(J k')) *
            (p k' i' + √(J k'))) := by
          have := mul_le_mul hA hB (hI0 k' i') (mul_nonneg (by positivity)
            (add_nonneg (hp0 k' i) (Real.sqrt_nonneg _)))
          nlinarith
        refine h1.trans ((Real.sqrt_le_sqrt h2).trans (le_of_eq ?_))
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
      rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos hsJ, div_le_iff₀ hsJ]
      have := mul_le_mul hc hab (abs_nonneg _) (by linarith [hr0])
      nlinarith [Real.sqrt_nonneg ((p k' i + √(J k')) * (p k' i' + √(J k')))]
  have hR : Tendsto (fun k ↦ (∑ i, ∑ j, g (ν k) i j * I (ν k) i j) / √(J (ν k))) atTop
      (𝓝 T) := by
    have h := hTlim.add hrem
    rw [add_zero] at h
    refine h.congr fun k ↦ ?_
    simp only [hνdef]
    rw [← add_div]
    congr 1
    ring
  have hcgl : ∀ i j, Tendsto (fun k ↦ centredGram (p (ν k)) (g (ν k)) i j) atTop
      (𝓝 (centredGram m G0 i j)) := by
    intro i j
    unfold centredGram
    exact (((hgν i j).sub (tendsto_finsetSum _ fun l _ ↦ (hpν l).mul (hgν i l))).sub
      (tendsto_finsetSum _ fun l _ ↦ (hpν l).mul (hgν l j))).add
        (tendsto_finsetSum _ fun l _ ↦ tendsto_finsetSum _ fun l' _ ↦
          (hpν l).mul ((hpν l').mul (hgν l l')))
  have hFl : Tendsto (fun k ↦ √(∑ i, ∑ j, p (ν k) i * p (ν k) j *
      centredGram (p (ν k)) (g (ν k)) i j ^ 2)) atTop
        (𝓝 (√(∑ i, ∑ j, m i * m j * centredGram m G0 i j ^ 2))) :=
    (tendsto_finsetSum _ fun i _ ↦ tendsto_finsetSum _ fun j _ ↦
      ((hpν i).mul (hpν j)).mul ((hcgl i j).pow 2)).sqrt
  have hineq : ∀ k, 2 * √(∑ i, ∑ j, p (ν k) i * p (ν k) j *
      centredGram (p (ν k)) (g (ν k)) i j ^ 2) + η ≤
        (∑ i, ∑ j, g (ν k) i j * I (ν k) i j) / √(J (ν k)) := fun k ↦ by
    rw [le_div_iff₀ (Real.sqrt_pos.2 (hJpos _))]
    have := hviol (ν k)
    nlinarith
  have hlimle := le_of_tendsto_of_tendsto' ((hFl.const_mul 2).add_const η) hR hineq
  linarith

end B0142
