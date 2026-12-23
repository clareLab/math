module

public import B0071.Gaussian.OneDim
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gaussian.Fernique
public import Mathlib.MeasureTheory.Constructions.Pi

@[expose] public section

namespace B0071

open MeasureTheory ProbabilityTheory Real Set Filter

noncomputable def gaussianPi (N : ℕ) : Measure (Fin N → ℝ) :=
  Measure.pi fun _ ↦ gaussianReal 0 1

instance (N : ℕ) : IsProbabilityMeasure (gaussianPi N) := by
  unfold gaussianPi
  infer_instance

noncomputable def productGaussian (k : ℕ) : Measure ((Fin k → ℝ) × (ℝ × ℝ)) :=
  (gaussianPi k).prod ((gaussianReal 0 1).prod (gaussianReal 0 1))

instance (k : ℕ) : IsProbabilityMeasure (productGaussian k) := by
  unfold productGaussian
  infer_instance

theorem integral_comp_of_measurePreserving {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {f : α → β} (hf : MeasurePreserving f μ ν) {g : β → ℝ}
    (hg : AEStronglyMeasurable g ν) : ∫ x, g (f x) ∂μ = ∫ y, g y ∂ν := by
  rw [← hf.map_eq] at hg ⊢
  rw [integral_map hf.measurable.aemeasurable hg]

theorem measurePreserving_toLp (N : ℕ) :
    MeasurePreserving (fun x : Fin N → ℝ ↦ WithLp.toLp 2 x) (gaussianPi N)
      (stdGaussian (EuclideanSpace ℝ (Fin N))) :=
  ⟨by fun_prop, map_pi_eq_stdGaussian⟩

theorem measurePreserving_ofLp (N : ℕ) :
    MeasurePreserving (fun x : EuclideanSpace ℝ (Fin N) ↦ WithLp.ofLp x)
      (stdGaussian (EuclideanSpace ℝ (Fin N))) (gaussianPi N) := by
  refine ⟨by fun_prop, ?_⟩
  rw [← map_pi_eq_stdGaussian, Measure.map_map (by fun_prop) (by fun_prop)]
  exact Measure.map_id

theorem measurePreserving_cons_split (N : ℕ) :
    MeasurePreserving (fun x : Fin (N + 1) → ℝ ↦ (x 0, Fin.tail x)) (gaussianPi (N + 1))
      ((gaussianReal 0 1).prod (gaussianPi N)) := by
  have h := measurePreserving_piFinSuccAbove (fun _ : Fin (N + 1) ↦ gaussianReal 0 1) 0
  have e : (fun x : Fin (N + 1) → ℝ ↦ (x 0, Fin.tail x)) =
      ⇑(MeasurableEquiv.piFinSuccAbove (fun _ ↦ ℝ) 0) := by
    funext x
    change (x 0, Fin.tail x) = (x 0, Fin.removeNth 0 x)
    rw [Fin.removeNth_zero]
  rw [e]
  exact h

theorem measurePreserving_last_split (N : ℕ) :
    MeasurePreserving (fun x : Fin (N + 1) → ℝ ↦ (x (Fin.last N), Fin.init x))
      (gaussianPi (N + 1)) ((gaussianReal 0 1).prod (gaussianPi N)) := by
  have h := measurePreserving_piFinSuccAbove (fun _ : Fin (N + 1) ↦ gaussianReal 0 1)
    (Fin.last N)
  have e : (fun x : Fin (N + 1) → ℝ ↦ (x (Fin.last N), Fin.init x)) =
      ⇑(MeasurableEquiv.piFinSuccAbove (fun _ ↦ ℝ) (Fin.last N)) := by
    funext x
    change (x (Fin.last N), Fin.init x) = (x (Fin.last N), Fin.removeNth (Fin.last N) x)
    rw [Fin.removeNth_last]
  rw [e]
  exact h

theorem measurePreserving_tail (N : ℕ) :
    MeasurePreserving (fun x : Fin (N + 1) → ℝ ↦ Fin.tail x) (gaussianPi (N + 1))
      (gaussianPi N) :=
  measurePreserving_snd.comp (measurePreserving_cons_split N)

theorem measurePreserving_init (N : ℕ) :
    MeasurePreserving (fun x : Fin (N + 1) → ℝ ↦ Fin.init x) (gaussianPi (N + 1))
      (gaussianPi N) :=
  measurePreserving_snd.comp (measurePreserving_last_split N)

theorem measurePreserving_castLE_add (N : ℕ) : ∀ r : ℕ,
    MeasurePreserving (fun (x : Fin (N + r) → ℝ) (i : Fin N) ↦
      x (Fin.castLE (Nat.le_add_right N r) i)) (gaussianPi (N + r)) (gaussianPi N)
  | 0 => MeasurePreserving.id (gaussianPi N)
  | r + 1 => (measurePreserving_castLE_add N r).comp (measurePreserving_init (N + r))

theorem measurePreserving_castLE {N d : ℕ} (h : N ≤ d) :
    MeasurePreserving (fun (x : Fin d → ℝ) (i : Fin N) ↦ x (Fin.castLE h i)) (gaussianPi d)
      (gaussianPi N) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le h
  exact measurePreserving_castLE_add N r

theorem measurePreserving_coordinates (k : ℕ) :
    MeasurePreserving (fun x : Fin (k + 2) → ℝ ↦
      ((fun j : Fin k ↦ x j.succ.castSucc), (x 0, x (Fin.last (k + 1)))))
      (gaussianPi (k + 2)) (productGaussian k) := by
  have h1 := measurePreserving_cons_split (k + 1)
  have h2 := (MeasurePreserving.id (gaussianReal 0 1)).prod (measurePreserving_last_split k)
  have h3 := (measurePreserving_prodAssoc (gaussianReal 0 1) (gaussianReal 0 1)
    (gaussianPi k)).symm
  have h4 := Measure.measurePreserving_swap (μ := (gaussianReal 0 1).prod (gaussianReal 0 1))
    (ν := gaussianPi k)
  exact h4.comp (h3.comp (h2.comp h1))

theorem measurePreserving_euclidean_castLE {N d : ℕ} (h : N ≤ d) :
    MeasurePreserving (fun (x : EuclideanSpace ℝ (Fin d)) (i : Fin N) ↦ x (Fin.castLE h i))
      (stdGaussian (EuclideanSpace ℝ (Fin d))) (gaussianPi N) :=
  (measurePreserving_castLE h).comp (measurePreserving_ofLp d)

theorem measure_preimage_mul_gaussianReal {c : ℝ} (hc : c = 1 ∨ c = -1) {s : Set ℝ}
    (hs : MeasurableSet s) : gaussianReal 0 1 ((fun t ↦ c * t) ⁻¹' s) = gaussianReal 0 1 s := by
  rcases hc with rfl | rfl
  · simp
  · have h := congrArg (fun μ : Measure ℝ ↦ μ s) (gaussianReal_map_neg (μ := 0) (v := 1))
    simp only [neg_zero] at h
    rw [Measure.map_apply (by fun_prop) hs] at h
    have e : (fun t : ℝ ↦ -1 * t) = fun t ↦ -t := funext fun t ↦ by ring
    rw [e]
    exact h

theorem measurePreserving_signedPerm {N : ℕ} (σ : Equiv.Perm (Fin N)) (ε : Fin N → ℝ)
    (hε : ∀ i, ε i = 1 ∨ ε i = -1) :
    MeasurePreserving (fun x i ↦ ε i * x (σ i)) (gaussianPi N) (gaussianPi N) := by
  refine ⟨by fun_prop, ?_⟩
  symm
  refine Measure.pi_eq fun s hs ↦ ?_
  rw [Measure.map_apply (by fun_prop) (MeasurableSet.univ_pi hs)]
  have e : (fun x : Fin N → ℝ ↦ fun i ↦ ε i * x (σ i)) ⁻¹' univ.pi s =
      univ.pi (fun j ↦ (fun t ↦ ε (σ.symm j) * t) ⁻¹' s (σ.symm j)) := by
    ext x
    simp only [mem_preimage, mem_univ_pi]
    constructor
    · intro hx j
      have := hx (σ.symm j)
      rwa [Equiv.apply_symm_apply] at this
    · intro hx i
      have := hx (σ i)
      rwa [Equiv.symm_apply_apply] at this
  rw [e, gaussianPi, Measure.pi_pi, Finset.prod_congr rfl fun j _ ↦
    measure_preimage_mul_gaussianReal (hε (σ.symm j)) (hs (σ.symm j))]
  exact Equiv.prod_comp σ.symm (fun i ↦ gaussianReal 0 1 (s i))

theorem gaussianPi_eq_mul_eq_zero {N : ℕ} {i j : Fin (N + 1)} (hij : i ≠ j) (c : ℝ) :
    gaussianPi (N + 1) {x | x i = c * x j} = 0 := by
  obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hij.symm
  have h := measurePreserving_piFinSuccAbove (fun _ : Fin (N + 1) ↦ gaussianReal 0 1) i
  have hS : MeasurableSet {p : ℝ × (Fin N → ℝ) | p.1 = c * p.2 j'} :=
    measurableSet_eq_fun (by fun_prop) (by fun_prop)
  have e : {x : Fin (N + 1) → ℝ | x i = c * x (i.succAbove j')} =
      MeasurableEquiv.piFinSuccAbove (fun _ ↦ ℝ) i ⁻¹'
        {p : ℝ × (Fin N → ℝ) | p.1 = c * p.2 j'} := by
    ext x
    exact Iff.rfl
  rw [e, gaussianPi, h.measure_preimage hS.nullMeasurableSet, Measure.prod_apply_symm hS]
  refine lintegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun y ↦ ?_)
  have hs : (fun t : ℝ ↦ (t, y)) ⁻¹' {p : ℝ × (Fin N → ℝ) | p.1 = c * p.2 j'} = {c * y j'} := by
    ext t
    simp
  have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  show gaussianReal 0 1 ((fun t : ℝ ↦ (t, y)) ⁻¹' {p : ℝ × (Fin N → ℝ) | p.1 = c * p.2 j'}) = 0
  rw [hs]
  exact measure_singleton _

theorem integrable_norm_pow_stdGaussian (d j : ℕ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ j)
      (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp
  · exact (IsGaussian.memLp_id _ j (by simp)).integrable_norm_pow hj.ne'

theorem integrable_one_add_sq_norm_pow (d j : ℕ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ (1 + ‖x‖ ^ 2) ^ j)
      (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  have e : (fun x : EuclideanSpace ℝ (Fin d) ↦ (1 + ‖x‖ ^ 2) ^ j) =
      fun x ↦ ∑ l ∈ Finset.range (j + 1), (j.choose l : ℝ) * ‖x‖ ^ (2 * l) := by
    ext x
    rw [add_comm, add_pow]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [one_pow, mul_one, pow_mul]
    ring
  rw [e]
  exact integrable_finsetSum _ fun l _ ↦
    (integrable_norm_pow_stdGaussian d (2 * l)).const_mul _

theorem sum_sq_nonneg {N : ℕ} (x : Fin N → ℝ) : 0 ≤ ∑ i, x i ^ 2 :=
  Finset.sum_nonneg fun i _ ↦ sq_nonneg (x i)

theorem sum_sq_eq_norm_sq {N : ℕ} (x : Fin N → ℝ) :
    ∑ i, x i ^ 2 = ‖WithLp.toLp 2 x‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]

theorem integrable_of_abs_le {N : ℕ} {f : (Fin N → ℝ) → ℝ}
    (hf : AEStronglyMeasurable f (gaussianPi N)) (C : ℝ) (j : ℕ)
    (hC : ∀ x, |f x| ≤ C * (1 + ∑ i, x i ^ 2) ^ j) : Integrable f (gaussianPi N) := by
  have h : Integrable (fun x : Fin N → ℝ ↦ C * (1 + ‖WithLp.toLp 2 x‖ ^ 2) ^ j) (gaussianPi N) :=
    (measurePreserving_toLp N).integrable_comp_of_integrable
      ((integrable_one_add_sq_norm_pow N j).const_mul C)
  refine h.mono' hf (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, ← sum_sq_eq_norm_sq]
  exact hC x

theorem integral_sq_gaussianReal : ∫ x, x ^ 2 ∂gaussianReal 0 1 = 1 := by
  rw [integral_gaussianReal_eq]
  simp only [smul_eq_mul]
  have hi : Integrable (fun x : ℝ ↦ phi x * x ^ 2) := by
    refine (integrable_pow_mul_phi 2).congr (ae_of_all _ fun x ↦ ?_)
    simp only
    ring
  rw [integral_even hi (fun x ↦ by rw [phi_neg, neg_sq])]
  have := integral_Ioi_sq_mul_phi 0
  rw [zero_mul, zero_add, normalTail, integral_Ioi_phi_zero] at this
  rw [setIntegral_congr_fun measurableSet_Ioi (g := fun x ↦ x ^ 2 * phi x)
    (fun x _ ↦ by simp only; ring), this]
  norm_num

theorem measurePreserving_eval_gaussianPi {N : ℕ} (i : Fin N) :
    MeasurePreserving (fun x : Fin N → ℝ ↦ x i) (gaussianPi N) (gaussianReal 0 1) :=
  measurePreserving_eval _ i

theorem integral_sq_norm_stdGaussian (d : ℕ) :
    ∫ x, ‖x‖ ^ 2 ∂stdGaussian (EuclideanSpace ℝ (Fin d)) = d := by
  rw [← integral_comp_of_measurePreserving (measurePreserving_toLp d)
    (by fun_prop : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2) _)]
  simp_rw [← sum_sq_eq_norm_sq]
  rw [integral_finsetSum]
  · simp_rw [integral_comp_of_measurePreserving (measurePreserving_eval_gaussianPi _)
      (by fun_prop : AEStronglyMeasurable (fun t : ℝ ↦ t ^ 2) _), integral_sq_gaussianReal]
    simp
  · intro i _
    exact (measurePreserving_eval_gaussianPi i).integrable_comp_of_integrable
      (memLp_id_gaussianReal' (μ := 0) (v := 1) 2 (by simp)).integrable_sq

end B0071
