module

public import B0172.Kernel.FirstVariation
public import B0172.Stability.OutsideMass

@[expose] public section

namespace B0172

open MeasureTheory ProbabilityTheory Set Real
open scoped RealInnerProductSpace

variable {n k : ℕ}

local notation "γ" => stdGaussian (EuclideanSpace ℝ (Fin n))

theorem setIntegral_abs_inner_le_of_le {E : Set (EuclideanSpace ℝ (Fin n))} {β : ℝ}
    (hβ : 0 ≤ β) (hE : (γ).real E ≤ β ^ 8) (v : EuclideanSpace ℝ (Fin n)) :
    ∫ x in E, |⟪v, x⟫| ∂γ ≤ 5 * β ^ 7 * ‖v‖ := by
  have h := setIntegral_abs_inner_pow_eight_le (E := E) v
  have h0 : 0 ≤ ∫ x in E, |⟪v, x⟫| ∂γ := integral_nonneg fun x ↦ abs_nonneg _
  refine (pow_le_pow_iff_left₀ h0 (by positivity) (by norm_num : (8 : ℕ) ≠ 0)).1 ?_
  have h1 : (γ).real E ^ 7 ≤ (β ^ 8) ^ 7 := pow_le_pow_left₀ measureReal_nonneg hE 7
  have h2 : 161280 * ‖v‖ ^ 8 ≤ 390625 * ‖v‖ ^ 8 := by nlinarith [pow_nonneg (norm_nonneg v) 8]
  calc (∫ x in E, |⟪v, x⟫| ∂γ) ^ 8 ≤ (γ).real E ^ 7 * (161280 * ‖v‖ ^ 8) := h
    _ ≤ (β ^ 8) ^ 7 * (390625 * ‖v‖ ^ 8) :=
        mul_le_mul h1 h2 (by positivity) (by positivity)
    _ = (5 * β ^ 7 * ‖v‖) ^ 8 := by ring

theorem setIntegral_inner_sq_le_of_le {E : Set (EuclideanSpace ℝ (Fin n))} {β : ℝ}
    (_hβ : 0 ≤ β) (hE : (γ).real E ≤ β ^ 8) (v : EuclideanSpace ℝ (Fin n)) :
    ∫ x in E, ⟪v, x⟫ ^ 2 ∂γ ≤ 21 * β ^ 6 * ‖v‖ ^ 2 := by
  have h := setIntegral_inner_sq_pow_four_le (E := E) v
  have h0 : 0 ≤ ∫ x in E, ⟪v, x⟫ ^ 2 ∂γ := integral_nonneg fun x ↦ sq_nonneg _
  refine (pow_le_pow_iff_left₀ h0 (by positivity) (by norm_num : (4 : ℕ) ≠ 0)).1 ?_
  have h1 : (γ).real E ^ 3 ≤ (β ^ 8) ^ 3 := pow_le_pow_left₀ measureReal_nonneg hE 3
  have h2 : 161280 * ‖v‖ ^ 8 ≤ 194481 * ‖v‖ ^ 8 := by nlinarith [pow_nonneg (norm_nonneg v) 8]
  calc (∫ x in E, ⟪v, x⟫ ^ 2 ∂γ) ^ 4 ≤ (γ).real E ^ 3 * (161280 * ‖v‖ ^ 8) := h
    _ ≤ (β ^ 8) ^ 3 * (194481 * ‖v‖ ^ 8) :=
        mul_le_mul h1 h2 (by positivity) (by positivity)
    _ = (21 * β ^ 6 * ‖v‖ ^ 2) ^ 4 := by ring

theorem norm_moment_le_of_le {E : Set (EuclideanSpace ℝ (Fin n))} (hE : MeasurableSet E)
    {β : ℝ} (hβ : 0 ≤ β) (hEβ : (γ).real E ≤ β ^ 8) : ‖moment E‖ ≤ 5 * β ^ 7 := by
  have h := norm_moment_pow_eight_le hE
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (by norm_num : (8 : ℕ) ≠ 0)).1 ?_
  have h1 : (γ).real E ^ 7 ≤ (β ^ 8) ^ 7 := pow_le_pow_left₀ measureReal_nonneg hEβ 7
  calc ‖moment E‖ ^ 8 ≤ 161280 * (γ).real E ^ 7 := h
    _ ≤ 390625 * (β ^ 8) ^ 7 := by nlinarith [pow_nonneg (measureReal_nonneg (μ := γ) (s := E)) 7]
    _ = (5 * β ^ 7) ^ 8 := by ring

theorem norm_sum_smul_sq_le (t : Fin k → ℝ) (V : Fin k → EuclideanSpace ℝ (Fin n)) :
    ‖∑ c, t c • V c‖ ^ 2 ≤ (∑ c, t c ^ 2) * ∑ c, ‖V c‖ ^ 2 := by
  have h1 : ‖∑ c, t c • V c‖ ≤ ∑ c, |t c| * ‖V c‖ := by
    refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun c _ ↦ ?_))
    rw [norm_smul, Real.norm_eq_abs]
  have h2 := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun c ↦ |t c|) fun c ↦ ‖V c‖
  simp only [sq_abs] at h2
  have h3 := pow_le_pow_left₀ (norm_nonneg _) (h1.trans h2) 2
  rwa [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at h3

theorem two_mul_le_add_div {x y l : ℝ} (hl : 0 < l) : x * y ≤ (l * x ^ 2 + y ^ 2 / l) / 2 := by
  have h : 0 ≤ (l * x - y) ^ 2 / l := by positivity
  have e : (l * x - y) ^ 2 / l = l * x ^ 2 - 2 * (x * y) + y ^ 2 / l := by
    field_simp
    ring
  linarith

theorem abs_three_le {c₁ c₂ c₃ y₁ y₂ y₃ ε : ℝ} (h₁ : |c₁| ≤ ε) (h₂ : |c₂| ≤ ε) (h₃ : |c₃| ≤ ε) :
    |c₁ * y₁ + c₂ * y₂ + c₃ * y₃| ≤ ε * (|y₁| + |y₂| + |y₃|) := by
  have e1 : |c₁ * y₁| ≤ ε * |y₁| := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right h₁ (abs_nonneg _)
  have e2 : |c₂ * y₂| ≤ ε * |y₂| := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right h₂ (abs_nonneg _)
  have e3 : |c₃ * y₃| ≤ ε * |y₃| := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right h₃ (abs_nonneg _)
  have := abs_add_three (c₁ * y₁) (c₂ * y₂) (c₃ * y₃)
  linarith

theorem norm_sum_cells_sq_le {A : Fin k → Set (EuclideanSpace ℝ (Fin n))} (hA : IsPartition A)
    (S : Finset (Fin k)) {β : ℝ} (hβ : 0 < β) (hEβ : (γ).real (⋃ l ∈ S, A l) ≤ β ^ 8)
    (t : Fin k → ℝ) :
    ‖∑ j ∈ S, t j • moment (A j)‖ ^ 2 ≤ 21 * β ^ 6 * ∑ j ∈ S, t j ^ 2 * (γ).real (A j) := by
  obtain ⟨V, hV⟩ : ∃ V, V = ∑ j ∈ S, t j • moment (A j) := ⟨_, rfl⟩
  rw [← hV]
  have hl : 0 < 21 * β ^ 6 := by positivity
  have h1 : ‖V‖ ^ 2 = ∑ j ∈ S, ∫ x in A j, t j * ⟪V, x⟫ ∂γ := by
    rw [← real_inner_self_eq_norm_sq]
    nth_rw 2 [hV]
    rw [inner_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [real_inner_smul_right, inner_moment, integral_const_mul]
  have h2 : ∀ j ∈ S, ∫ x in A j, t j * ⟪V, x⟫ ∂γ ≤
      (21 * β ^ 6 * (t j ^ 2 * (γ).real (A j)) +
        (∫ x in A j, ⟪V, x⟫ ^ 2 ∂γ) / (21 * β ^ 6)) / 2 := by
    intro j _
    have hi1 : IntegrableOn (fun x ↦ t j * ⟪V, x⟫) (A j) γ :=
      ((integrable_inner_stdGaussian V).const_mul _).integrableOn
    have hi2 : IntegrableOn (fun x ↦ (21 * β ^ 6 * t j ^ 2 + ⟪V, x⟫ ^ 2 /
        (21 * β ^ 6)) / 2) (A j) γ :=
      (((integrable_const _).add ((integrable_inner_pow V 2).div_const _)).div_const
        _).integrableOn
    refine (setIntegral_mono hi1 hi2 fun x ↦ two_mul_le_add_div hl).trans (le_of_eq ?_)
    rw [integral_div, integral_add (integrable_const _)
      ((integrable_inner_pow V 2).integrableOn.div_const _), setIntegral_const,
      integral_div, smul_eq_mul]
    ring
  have h3 := Finset.sum_le_sum h2
  rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div,
    sum_setIntegral_eq_setIntegral_biUnion hA S (integrable_inner_pow V 2), ← h1] at h3
  have h4 := setIntegral_inner_sq_le_of_le hβ.le hEβ V
  have h5 : (∫ x in ⋃ l ∈ S, A l, ⟪V, x⟫ ^ 2 ∂γ) / (21 * β ^ 6) ≤ ‖V‖ ^ 2 := by
    rw [div_le_iff₀ hl]
    linarith
  linarith

theorem ae_cell_inner_le {B : Matrix (Fin k) (Fin k) ℝ} (hB : B.PosSemidef) {ε : ℝ}
    (hε : ∀ i j, |B i j - if i = j then 1 else 0| ≤ ε) (hε24 : ε ≤ 1 / 24)
    {A : Fin k → Set (EuclideanSpace ℝ (Fin n))} (hA : IsPartition A)
    (hmax : ∀ A' : Fin k → Set (EuclideanSpace ℝ (Fin n)), IsPartition A' →
      kernelValue B A' ≤ kernelValue B A)
    {a b e l : Fin k} (hab : a ≠ b) (hbe : b ≠ e) (hae : a ≠ e) (hla : l ≠ a) (hlb : l ≠ b)
    (hle : l ≠ e) (wo : Fin k → EuclideanSpace ℝ (Fin n))
    (hwdec : ∀ m, kernelMoment B A m =
      (B m a • moment (A a) + B m b • moment (A b) + B m e • moment (A e)) + wo m) :
    ∀ᵐ x ∂γ, x ∈ A l →
      1 / 12 * (|⟪moment (A a), x⟫| + |⟪moment (A b), x⟫| + |⟪moment (A e), x⟫|) ≤
        ⟪wo l, x⟫ + (|⟪moment (A a) + moment (A b) + moment (A e), x⟫| / 2 +
          (|⟪wo a, x⟫| + |⟪wo b, x⟫| + |⟪wo e, x⟫|)) := by
  have hdiag : ∀ m, |B m m - 1| ≤ ε := fun m ↦ by simpa using hε m m
  have hoff : ∀ m j, m ≠ j → |B m j| ≤ ε := fun m j h ↦ by simpa [h] using hε m j
  have hε0 : 0 ≤ ε := (abs_nonneg _).trans (hε a a)
  filter_upwards [ae_inner_kernelMoment_le_of_maximal hB hA hmax l a,
    ae_inner_kernelMoment_le_of_maximal hB hA hmax l b,
    ae_inner_kernelMoment_le_of_maximal hB hA hmax l e] with x h1 h2 h3 hx
  have i1 := h1 hx
  have i2 := h2 hx
  have i3 := h3 hx
  simp only [hwdec, inner_add_left, real_inner_smul_left] at i1 i2 i3
  have hs : ⟪moment (A a), x⟫ + ⟪moment (A b), x⟫ + ⟪moment (A e), x⟫ =
      ⟪moment (A a) + moment (A b) + moment (A e), x⟫ := by
    simp only [inner_add_left]
  rw [← hs]
  generalize ⟪moment (A a), x⟫ = ya at i1 i2 i3 ⊢
  generalize ⟪moment (A b), x⟫ = yb at i1 i2 i3 ⊢
  generalize ⟪moment (A e), x⟫ = ye at i1 i2 i3 ⊢
  generalize ⟪wo a, x⟫ = ra at i1 i2 i3 ⊢
  generalize ⟪wo b, x⟫ = rb at i1 i2 i3 ⊢
  generalize ⟪wo e, x⟫ = re at i1 i2 i3 ⊢
  generalize ⟪wo l, x⟫ = rl at i1 i2 i3 ⊢
  have hq0 : 0 ≤ |ya| + |yb| + |ye| := by positivity
  have hL := (abs_le.1 (abs_three_le (y₁ := ya) (y₂ := yb) (y₃ := ye) (hoff l a hla)
    (hoff l b hlb) (hoff l e hle))).2
  have hA1 := (abs_le.1 (abs_three_le (y₁ := ya) (y₂ := yb) (y₃ := ye) (hdiag a)
    (hoff a b hab) (hoff a e hae))).1
  have hA2 := (abs_le.1 (abs_three_le (y₁ := ya) (y₂ := yb) (y₃ := ye)
    (hoff b a (Ne.symm hab)) (hdiag b) (hoff b e hbe))).1
  have hA3 := (abs_le.1 (abs_three_le (y₁ := ya) (y₂ := yb) (y₃ := ye)
    (hoff e a (Ne.symm hae)) (hoff e b (Ne.symm hbe)) (hdiag e))).1
  have hmax3 := sum_abs_sub_le_max ya yb ye
  have ha' := neg_abs_le ra
  have hb' := neg_abs_le rb
  have he' := neg_abs_le re
  have hra := abs_nonneg ra
  have hrb := abs_nonneg rb
  have hre := abs_nonneg re
  have hM : max (max ya yb) ye ≤ 2 * (ε * (|ya| + |yb| + |ye|)) + rl + (|ra| + |rb| + |re|) :=
    max_le (max_le (by linarith) (by linarith)) (by linarith)
  have hε' : 0 ≤ (1 / 12 - 2 * ε) * (|ya| + |yb| + |ye|) := mul_nonneg (by linarith) hq0
  linarith

theorem setIntegral_sum_abs_inner_ge {E : Set (EuclideanSpace ℝ (Fin n))}
    {u v w : EuclideanSpace ℝ (Fin n)} (hD : 1 / 100 ≤ ‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫ ^ 2)
    {β : ℝ} (hβ : 0 < β) (hEβ : (γ).real E = β ^ 8) :
    9 / 64 * β ^ 12 ≤ ∫ x in E, (|⟪u, x⟫| + |⟪v, x⟫| + |⟪w, x⟫|) ∂γ := by
  have hiq : Integrable (fun x ↦ |⟪u, x⟫| + |⟪v, x⟫| + |⟪w, x⟫|) γ :=
    (((integrable_inner_stdGaussian u).abs).add (integrable_inner_stdGaussian v).abs).add
      (integrable_inner_stdGaussian w).abs
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = β ^ 4 / 4 := ⟨_, rfl⟩
  have hr0 : 0 < r := by rw [hr]; positivity
  obtain ⟨Q, hQdef⟩ : ∃ Q : Set (EuclideanSpace ℝ (Fin n)),
      Q = {x | |⟪u, x⟫| + |⟪v, x⟫| + |⟪w, x⟫| ≤ r} := ⟨_, rfl⟩
  have hQ : MeasurableSet Q := by
    rw [hQdef]
    exact measurableSet_le (Continuous.measurable (by fun_prop)) measurable_const
  have h1 : ∫ x in E, Qᶜ.indicator (fun _ ↦ r) x ∂γ ≤
      ∫ x in E, (|⟪u, x⟫| + |⟪v, x⟫| + |⟪w, x⟫|) ∂γ := by
    refine setIntegral_mono ((integrable_const r).indicator hQ.compl).integrableOn
      hiq.integrableOn fun x ↦ ?_
    by_cases hx : x ∈ Qᶜ
    · rw [Set.indicator_of_mem hx]
      rw [hQdef] at hx
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hx
      exact hx.le
    · rw [Set.indicator_of_notMem hx]
      positivity
  rw [setIntegral_indicator hQ.compl, setIntegral_const, smul_eq_mul] at h1
  have h2 : (γ).real E ≤ (γ).real (E ∩ Qᶜ) + (γ).real Q := by
    refine (measureReal_mono fun x hx ↦ ?_).trans (measureReal_union_le _ _)
    by_cases hq : x ∈ Q
    · exact Or.inr hq
    · exact Or.inl ⟨hx, hq⟩
  have hD' : 0 < ‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫ ^ 2 := by linarith
  have h3 : (γ).real Q ≤ 2 * r ^ 2 / (π * √(‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫ ^ 2)) := by
    refine (measureReal_mono fun x hx ↦ ?_).trans
      (measureReal_inner_sq_add_inner_sq_le hD' hr0.le)
    rw [hQdef] at hx
    simp only [Set.mem_ofPred_eq] at hx ⊢
    have h4 := abs_nonneg ⟪u, x⟫
    have h5 := abs_nonneg ⟪v, x⟫
    have h6 := abs_nonneg ⟪w, x⟫
    have h7 : |⟪u, x⟫| + |⟪v, x⟫| ≤ r := by linarith
    have h8 := mul_le_mul h7 h7 (by positivity) hr0.le
    rw [← sq_abs ⟪u, x⟫, ← sq_abs ⟪v, x⟫]
    nlinarith
  have hsqrt : (1 / 10 : ℝ) ≤ √(‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫ ^ 2) := by
    have h : (1 / 10 : ℝ) = √(1 / 100) := by
      rw [show (1 / 100 : ℝ) = (1 / 10) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h]
    exact Real.sqrt_le_sqrt hD
  have h4 : 2 * r ^ 2 / (π * √(‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫ ^ 2)) ≤ 7 * r ^ 2 := by
    have hpi := pi_gt_three
    rw [div_le_iff₀ (by positivity)]
    have h5 : 3 * (1 / 10) ≤ π * √(‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫ ^ 2) :=
      mul_le_mul hpi.le hsqrt (by norm_num) pi_pos.le
    have h6 := mul_le_mul_of_nonneg_left h5 (by positivity : (0 : ℝ) ≤ 7 * r ^ 2)
    have := sq_nonneg r
    linarith
  have hr2 : r ^ 2 = β ^ 8 / 16 := by
    rw [hr]
    ring
  rw [hEβ] at h2
  have h6 : r * (β ^ 8 - 7 * r ^ 2) ≤ (γ).real (E ∩ Qᶜ) * r := by
    rw [mul_comm ((γ).real (E ∩ Qᶜ))]
    exact mul_le_mul_of_nonneg_left (by linarith) hr0.le
  have h7 : r * (β ^ 8 - 7 * r ^ 2) = 9 / 64 * β ^ 12 := by
    rw [hr2, hr]
    ring
  linarith

theorem sum_measureReal_compl_three_eq_zero {B : Matrix (Fin k) (Fin k) ℝ} (hB : B.PosSemidef)
    {ε : ℝ} (hε : ∀ i j, |B i j - if i = j then 1 else 0| ≤ ε) (hε24 : ε ≤ 1 / 24)
    {A : Fin k → Set (EuclideanSpace ℝ (Fin n))} (hA : IsPartition A)
    (hmax : ∀ A' : Fin k → Set (EuclideanSpace ℝ (Fin n)), IsPartition A' →
      kernelValue B A' ≤ kernelValue B A)
    {a b e : Fin k} (hab : a ≠ b) (hbe : b ≠ e) (hae : a ≠ e)
    (hD : 1 / 100 ≤ ‖moment (A a)‖ ^ 2 * ‖moment (A b)‖ ^ 2 - ⟪moment (A a), moment (A b)⟫ ^ 2)
    (hα : ∑ l ∈ ({a, b, e} : Finset (Fin k))ᶜ, (γ).real (A l) < (1 / 2) ^ 56) :
    ∑ l ∈ ({a, b, e} : Finset (Fin k))ᶜ, (γ).real (A l) = 0 := by
  obtain ⟨S, hS⟩ : ∃ S : Finset (Fin k), S = ({a, b, e} : Finset (Fin k))ᶜ := ⟨_, rfl⟩
  rw [← hS] at hα ⊢
  have hmemS : ∀ l, l ∈ S → l ≠ a ∧ l ≠ b ∧ l ≠ e := by
    intro l hl
    rw [hS] at hl
    simpa using hl
  have hα0 : 0 ≤ ∑ l ∈ S, (γ).real (A l) := Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg
  by_contra hne
  obtain ⟨α, hαdef⟩ : ∃ α, α = ∑ l ∈ S, (γ).real (A l) := ⟨_, rfl⟩
  rw [← hαdef] at hα hα0 hne
  have hαpos : 0 < α := lt_of_le_of_ne hα0 (Ne.symm hne)
  obtain ⟨E, hE⟩ : ∃ E, E = ⋃ l ∈ S, A l := ⟨_, rfl⟩
  have hEm : MeasurableSet E := hE ▸ measurableSet_biUnion_cells hA S
  have hEα : (γ).real E = α := by
    rw [hE, hαdef, sum_measureReal_eq_measureReal_biUnion hA S]
  have hunion : ∀ {f : EuclideanSpace ℝ (Fin n) → ℝ}, Integrable f γ →
      ∑ l ∈ S, ∫ x in A l, f x ∂γ = ∫ x in E, f x ∂γ := fun hf ↦ by
    rw [hE]
    exact sum_setIntegral_eq_setIntegral_biUnion hA S hf
  obtain ⟨β, hβ0, hβ8⟩ : ∃ β : ℝ, 0 < β ∧ β ^ 8 = α :=
    ⟨α ^ ((8 : ℕ) : ℝ)⁻¹, Real.rpow_pos_of_pos hαpos _,
      Real.rpow_inv_natCast_pow hα0 (by norm_num)⟩
  have hβ2 : β ^ 2 < (1 / 2) ^ 14 := by
    have h1 : (β ^ 2) ^ 4 = α := by rw [← pow_mul]; exact hβ8
    have h2 : (β ^ 2) ^ 4 < ((1 / 2) ^ 14) ^ 4 := by
      rw [h1]
      calc α < (1 / 2) ^ 56 := hα
        _ = ((1 / 2) ^ 14) ^ 4 := by norm_num
    exact lt_of_pow_lt_pow_left₀ 4 (by positivity) h2
  have hEβ : (γ).real E ≤ β ^ 8 := by rw [hEα, hβ8]
  have hEβ' : (γ).real (⋃ l ∈ S, A l) ≤ β ^ 8 := hE ▸ hEβ
  obtain ⟨X, hX⟩ := exists_eq_sum_mul_of_posSemidef hB
  have hdiag : ∀ l, |B l l - 1| ≤ ε := fun l ↦ by simpa using hε l l
  have hε0 : 0 ≤ ε := (abs_nonneg _).trans (hε a a)
  set wo : Fin k → EuclideanSpace ℝ (Fin n) := fun l ↦ ∑ j ∈ S, B l j • moment (A j) with hwo
  set V : Fin k → EuclideanSpace ℝ (Fin n) := fun c ↦ ∑ j ∈ S, X c j • moment (A j) with hV
  have hwdec : ∀ l, kernelMoment B A l =
      (B l a • moment (A a) + B l b • moment (A b) + B l e • moment (A e)) + wo l := by
    intro l
    show kernelMoment B A l = (B l a • moment (A a) + B l b • moment (A b) +
      B l e • moment (A e)) + ∑ j ∈ S, B l j • moment (A j)
    rw [kernelMoment, ← Finset.sum_add_sum_compl ({a, b, e} : Finset (Fin k))
      (fun j ↦ B l j • moment (A j)), ← hS, Finset.sum_insert (by simp [hab, hae]),
      Finset.sum_pair hbe, ← add_assoc]
  have hwoV : ∀ l, wo l = ∑ c, X c l • V c := by
    intro l
    simp only [hwo, hV, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hX l j, Finset.sum_smul]
  have hΦ1 : ∑ l ∈ S, ⟪wo l, moment (A l)⟫ = ∑ c, ‖V c‖ ^ 2 := by
    simp_rw [hwoV, sum_inner, real_inner_smul_left]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    calc ∑ l ∈ S, X c l * ⟪V c, moment (A l)⟫ = ⟪V c, ∑ l ∈ S, X c l • moment (A l)⟫ := by
          rw [inner_sum]
          simp only [real_inner_smul_right]
      _ = ‖V c‖ ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, hV]
  have hl0 : 0 < 21 * β ^ 6 := by positivity
  have hΦ : ∑ c, ‖V c‖ ^ 2 ≤ 21 * β ^ 6 * (1 + ε) * α := by
    calc ∑ c, ‖V c‖ ^ 2 ≤ ∑ c, 21 * β ^ 6 * ∑ j ∈ S, X c j ^ 2 * (γ).real (A j) :=
          Finset.sum_le_sum fun c _ ↦ norm_sum_cells_sq_le hA S hβ0 hEβ' (fun j ↦ X c j)
      _ = 21 * β ^ 6 * ∑ j ∈ S, B j j * (γ).real (A j) := by
          rw [← Finset.mul_sum, Finset.sum_comm]
          congr 1
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← Finset.sum_mul, hX j j]
          simp only [sq]
      _ ≤ 21 * β ^ 6 * ∑ j ∈ S, (1 + ε) * (γ).real (A j) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) hl0.le
          exact mul_le_mul_of_nonneg_right (by linarith [(abs_le.1 (hdiag j)).2])
            measureReal_nonneg
      _ = 21 * β ^ 6 * (1 + ε) * α := by
          rw [← Finset.mul_sum, ← hαdef]
          ring
  have hwo5 : ∀ l, ‖wo l‖ ≤ 5 * β ^ 7 := by
    intro l
    have h1 := norm_sum_smul_sq_le (fun c ↦ X c l) V
    rw [← hwoV] at h1
    have h2 : ∑ c, X c l ^ 2 = B l l := by
      rw [hX l l]
      simp only [sq]
    rw [h2] at h1
    have h3 : B l l ≤ 1 + ε := by linarith [(abs_le.1 (hdiag l)).2]
    have hB0 : 0 ≤ B l l := by
      rw [← h2]
      exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have h5 : B l l * ∑ c, ‖V c‖ ^ 2 ≤ (1 + ε) * (21 * β ^ 6 * (1 + ε) * α) :=
      mul_le_mul h3 hΦ (Finset.sum_nonneg fun _ _ ↦ by positivity) (by linarith)
    have h7 : (1 + ε) * (1 + ε) ≤ 625 / 576 := by nlinarith
    have h8 : (1 + ε) * (21 * β ^ 6 * (1 + ε) * α) = 21 * ((1 + ε) * (1 + ε)) * β ^ 14 := by
      rw [← hβ8]
      ring
    have h9 : 21 * ((1 + ε) * (1 + ε)) * β ^ 14 ≤ 21 * (625 / 576) * β ^ 14 :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have h4 : ‖wo l‖ ^ 2 ≤ (5 * β ^ 7) ^ 2 := by
      have h10 : (5 * β ^ 7) ^ 2 = 25 * β ^ 14 := by ring
      have h11 : 0 ≤ β ^ 14 := by positivity
      linarith
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (by norm_num)).1 h4
  have hsumz : moment (A a) + moment (A b) + moment (A e) = -moment E := by
    have h1 := sum_moment hA
    rw [← Finset.sum_add_sum_compl ({a, b, e} : Finset (Fin k)), ← hS,
      Finset.sum_insert (by simp [hab, hae]), Finset.sum_pair hbe, ← add_assoc,
      sum_moment_eq_moment_biUnion hA S] at h1
    rw [hE]
    exact eq_neg_of_add_eq_zero_left h1
  have hσ5 : ‖moment (A a) + moment (A b) + moment (A e)‖ ≤ 5 * β ^ 7 := by
    rw [hsumz, norm_neg]
    exact norm_moment_le_of_le hEm hβ0.le hEβ
  have hab' : ∀ v : EuclideanSpace ℝ (Fin n), Integrable (fun x ↦ |⟪v, x⟫|) γ :=
    fun v ↦ (integrable_inner_stdGaussian v).abs
  have hiq : Integrable (fun x ↦ |⟪moment (A a), x⟫| + |⟪moment (A b), x⟫| +
      |⟪moment (A e), x⟫|) γ := ((hab' _).add (hab' _)).add (hab' _)
  have hig : Integrable (fun x ↦ |⟪moment (A a) + moment (A b) + moment (A e), x⟫| / 2 +
      (|⟪wo a, x⟫| + |⟪wo b, x⟫| + |⟪wo e, x⟫|)) γ :=
    ((hab' _).div_const 2).add (((hab' _).add (hab' _)).add (hab' _))
  have hsumint : ∑ l ∈ S, ∫ x in A l, 1 / 12 * (|⟪moment (A a), x⟫| + |⟪moment (A b), x⟫| +
      |⟪moment (A e), x⟫|) ∂γ ≤
      ∑ l ∈ S, ∫ x in A l, (⟪wo l, x⟫ + (|⟪moment (A a) + moment (A b) + moment (A e), x⟫| / 2 +
        (|⟪wo a, x⟫| + |⟪wo b, x⟫| + |⟪wo e, x⟫|))) ∂γ := by
    refine Finset.sum_le_sum fun l hl ↦ ?_
    obtain ⟨hla, hlb, hle⟩ := hmemS l hl
    exact setIntegral_mono_ae_restrict (hiq.const_mul _).integrableOn
      ((integrable_inner_stdGaussian _).add hig).integrableOn
      ((ae_restrict_iff' (hA.1 l)).2
        (ae_cell_inner_le hB hε hε24 hA hmax hab hbe hae hla hlb hle wo hwdec))
  have hL : ∑ l ∈ S, ∫ x in A l, 1 / 12 * (|⟪moment (A a), x⟫| + |⟪moment (A b), x⟫| +
      |⟪moment (A e), x⟫|) ∂γ = 1 / 12 * ∫ x in E, (|⟪moment (A a), x⟫| +
        |⟪moment (A b), x⟫| + |⟪moment (A e), x⟫|) ∂γ := by
    rw [hunion (hiq.const_mul _), integral_const_mul]
  have hR : ∑ l ∈ S, ∫ x in A l, (⟪wo l, x⟫ +
      (|⟪moment (A a) + moment (A b) + moment (A e), x⟫| / 2 +
        (|⟪wo a, x⟫| + |⟪wo b, x⟫| + |⟪wo e, x⟫|))) ∂γ =
      ∑ c, ‖V c‖ ^ 2 + ∫ x in E, (|⟪moment (A a) + moment (A b) + moment (A e), x⟫| / 2 +
        (|⟪wo a, x⟫| + |⟪wo b, x⟫| + |⟪wo e, x⟫|)) ∂γ := by
    rw [← hΦ1, ← hunion hig, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [integral_add (integrable_inner_stdGaussian _).integrableOn hig.integrableOn,
      inner_moment]
  have hgE : ∫ x in E, (|⟪moment (A a) + moment (A b) + moment (A e), x⟫| / 2 +
      (|⟪wo a, x⟫| + |⟪wo b, x⟫| + |⟪wo e, x⟫|)) ∂γ ≤ 25 / 2 * β ^ 14 + 75 * β ^ 14 := by
    have hσ2 : Integrable (fun x ↦
        |⟪moment (A a) + moment (A b) + moment (A e), x⟫| / 2) γ := (hab' _).div_const 2
    have hR2 : Integrable (fun x ↦ |⟪wo a, x⟫| + |⟪wo b, x⟫|) γ := (hab' _).add (hab' _)
    have hR3 : Integrable (fun x ↦ |⟪wo a, x⟫| + |⟪wo b, x⟫| + |⟪wo e, x⟫|) γ :=
      hR2.add (hab' _)
    rw [integral_add hσ2.integrableOn hR3.integrableOn, integral_div,
      integral_add hR2.integrableOn (hab' _).integrableOn,
      integral_add (hab' _).integrableOn (hab' _).integrableOn]
    have b1 := setIntegral_abs_inner_le_of_le hβ0.le hEβ
      (moment (A a) + moment (A b) + moment (A e))
    have b2 := setIntegral_abs_inner_le_of_le hβ0.le hEβ (wo a)
    have b3 := setIntegral_abs_inner_le_of_le hβ0.le hEβ (wo b)
    have b4 := setIntegral_abs_inner_le_of_le hβ0.le hEβ (wo e)
    have hβ7 : 0 ≤ 5 * β ^ 7 := by positivity
    have c1 := mul_le_mul_of_nonneg_left hσ5 hβ7
    have c2 := mul_le_mul_of_nonneg_left (hwo5 a) hβ7
    have c3 := mul_le_mul_of_nonneg_left (hwo5 b) hβ7
    have c4 := mul_le_mul_of_nonneg_left (hwo5 e) hβ7
    have e14 : 5 * β ^ 7 * (5 * β ^ 7) = 25 * β ^ 14 := by ring
    linarith
  have hqE := setIntegral_sum_abs_inner_ge (E := E) (w := moment (A e)) hD hβ0
    (hEα.trans hβ8.symm)
  have hfinal : 1 / 12 * (9 / 64 * β ^ 12) ≤ 21 * β ^ 6 * (1 + ε) * α + 25 / 2 * β ^ 14 +
      75 * β ^ 14 := by
    rw [hL, hR] at hsumint
    linarith
  rw [← hβ8] at hfinal
  have hb12 : 0 < β ^ 12 := by positivity
  have e14 : β ^ 14 = β ^ 12 * β ^ 2 := by ring
  have e6 : 21 * β ^ 6 * (1 + ε) * β ^ 8 = 21 * (1 + ε) * (β ^ 12 * β ^ 2) := by ring
  have hε1 : 21 * β ^ 6 * (1 + ε) * β ^ 8 ≤ 22 * (β ^ 12 * β ^ 2) := by
    rw [e6]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  rw [e14] at hfinal
  have hlt : β ^ 12 * β ^ 2 < β ^ 12 * (1 / 2) ^ 14 := mul_lt_mul_of_pos_left hβ2 hb12
  norm_num at hlt
  linarith

end B0172
