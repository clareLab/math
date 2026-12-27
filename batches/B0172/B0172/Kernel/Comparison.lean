module

public import B0172.OrnsteinUhlenbeck.FirstChaos
public import B0172.Gaussian.Partition
public import Mathlib.Analysis.Matrix.Order

@[expose] public section

namespace B0172

open MeasureTheory ProbabilityTheory Real Set
open scoped RealInnerProductSpace MatrixOrder

variable {n k : ℕ}

local notation "γ" => stdGaussian (EuclideanSpace ℝ (Fin n))

theorem exists_eq_sum_mul_of_posSemidef {B : Matrix (Fin k) (Fin k) ℝ} (hB : B.PosSemidef) :
    ∃ X : Matrix (Fin k) (Fin k) ℝ, ∀ i j, B i j = ∑ c, X c i * X c j := by
  have hS : (CFC.sqrt B).PosSemidef := Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg B)
  refine ⟨CFC.sqrt B, fun i j ↦ ?_⟩
  conv_lhs => rw [← CFC.sqrt_mul_sqrt_self B (Matrix.nonneg_iff_posSemidef.2 hB)]
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have h := hS.isHermitian.apply i c
  rw [star_trivial] at h
  rw [h]

theorem sum_sum_mul_eq_of_eq_sum_mul {B X : Matrix (Fin k) (Fin k) ℝ}
    (hX : ∀ i j, B i j = ∑ c, X c i * X c j) (R : Fin k → Fin k → ℝ) :
    ∑ c, ∑ i, ∑ j, X c i * X c j * R i j = ∑ i, ∑ j, B i j * R i j := by
  simp only [hX, Finset.sum_mul]
  exact Finset.sum_comm.trans (Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm)

theorem sum_sum_mul_sub_sub (a p : Fin k → ℝ) (S Q : Fin k → Fin k → ℝ) (t : ℝ) :
    ∑ i, ∑ j, a i * a j * (S i j - p i * p j - t * Q i j) =
      ∑ i, ∑ j, a i * a j * S i j - (∑ i, a i * p i) ^ 2 - t * ∑ i, ∑ j, a i * a j * Q i j := by
  rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

theorem norm_sum_smul_sq (c : Fin k → ℝ) (W : Fin k → EuclideanSpace ℝ (Fin n)) :
    ‖∑ i, c i • W i‖ ^ 2 = ∑ i, ∑ j, c i * c j * ⟪W i, W j⟫ := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [real_inner_smul_left, real_inner_smul_right]
  ring

theorem linearGrowth_sum {ι : Type*} (s : Finset ι) {g : ι → EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : ∀ i, LinearGrowth (g i)) : LinearGrowth (fun x ↦ ∑ i ∈ s, g i x) := by
  have h : LinearGrowth (∑ i ∈ s, g i) :=
    Finset.sum_induction g LinearGrowth (fun f₁ f₂ h₁ h₂ ↦ h₁.add h₂)
      (linearGrowth_const 0) fun i _ ↦ hg i
  convert h using 1
  funext x
  rw [Finset.sum_apply]

theorem ornsteinUhlenbeck_sum {ι : Type*} (s : Finset ι) {g : ι → EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : ∀ i, LinearGrowth (g i)) (c : ι → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ornsteinUhlenbeck t (fun y ↦ ∑ i ∈ s, c i * g i y) x =
      ∑ i ∈ s, c i * ornsteinUhlenbeck t (g i) x := by
  unfold ornsteinUhlenbeck
  rw [integral_finsetSum _ fun i _ ↦ (integrable_comp_affine (hg i) t _ x).const_mul (c i)]
  exact Finset.sum_congr rfl fun i _ ↦ integral_const_mul _ _

theorem integral_sum_mul {g : Fin k → EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : ∀ i, LinearGrowth (g i)) (c : Fin k → ℝ) :
    ∫ x, ∑ i, c i * g i x ∂γ = ∑ i, c i * ∫ x, g i x ∂γ := by
  rw [integral_finsetSum _ fun i _ ↦ (hg i).integrable.const_mul (c i)]
  exact Finset.sum_congr rfl fun i _ ↦ integral_const_mul _ _

theorem integral_sum_mul_smul {g : Fin k → EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : ∀ i, LinearGrowth (g i)) (c : Fin k → ℝ) :
    ∫ x, (∑ i, c i * g i x) • x ∂γ = ∑ i, c i • ∫ x, g i x • x ∂γ := by
  have e : (fun x : EuclideanSpace ℝ (Fin n) ↦ (∑ i, c i * g i x) • x) =
      fun x ↦ ∑ i, (c i * g i x) • x := funext fun x ↦ Finset.sum_smul
  rw [e, integral_finsetSum _ fun i _ ↦ integrable_smul_id ((hg i).const_mul (c i))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp_rw [mul_smul]
  exact integral_smul _ _

theorem integral_sum_mul_ornsteinUhlenbeck_sum {g : Fin k → EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : ∀ i, LinearGrowth (g i)) (c : Fin k → ℝ) {t : ℝ} (ht : |t| ≤ 1) :
    ∫ x, (∑ i, c i * g i x) * ornsteinUhlenbeck t (fun y ↦ ∑ i, c i * g i y) x ∂γ =
      ∑ i, ∑ j, c i * c j * ∫ x, g i x * ornsteinUhlenbeck t (g j) x ∂γ := by
  have e : (fun x ↦ (∑ i, c i * g i x) * ornsteinUhlenbeck t (fun y ↦ ∑ i, c i * g i y) x) =
      fun x ↦ ∑ i, ∑ j, c i * c j * (g i x * ornsteinUhlenbeck t (g j) x) := by
    funext x
    rw [ornsteinUhlenbeck_sum Finset.univ hg c t x, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hi : ∀ i j, Integrable (fun x ↦ c i * c j * (g i x * ornsteinUhlenbeck t (g j) x)) γ :=
    fun i j ↦ ((hg i).integrable_mul (linearGrowth_ornsteinUhlenbeck (hg j) ht)).const_mul _
  rw [e, integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hi i j]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum _ fun j _ ↦ hi i j]
  exact Finset.sum_congr rfl fun j _ ↦ integral_const_mul _ _

theorem sum_sum_mul_sub_mem_Icc {g : Fin k → EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : ∀ i, LinearGrowth (g i)) {B : Matrix (Fin k) (Fin k) ℝ} (hB : B.PosSemidef) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    ∑ i, ∑ j, B i j * (∫ x, g i x * ornsteinUhlenbeck t (g j) x ∂γ -
        (∫ x, g i x ∂γ) * (∫ x, g j x ∂γ) - t * ⟪∫ x, g i x • x ∂γ, ∫ x, g j x • x ∂γ⟫) ∈
      Icc 0 (t ^ 2 * ∑ i, ∑ j, B i j * ∫ x, g i x * g j x ∂γ) := by
  obtain ⟨X, hX⟩ := exists_eq_sum_mul_of_posSemidef hB
  have hc : ∀ c, ∑ i, ∑ j, X c i * X c j * (∫ x, g i x * ornsteinUhlenbeck t (g j) x ∂γ -
        (∫ x, g i x ∂γ) * (∫ x, g j x ∂γ) - t * ⟪∫ x, g i x • x ∂γ, ∫ x, g j x • x ∂γ⟫) ∈
      Icc 0 (t ^ 2 * ∑ i, ∑ j, X c i * X c j * ∫ x, g i x * g j x ∂γ) := by
    intro c
    have hh := linearGrowth_sum Finset.univ fun i ↦ (hg i).const_mul (X c i)
    have key := integral_mul_ornsteinUhlenbeck_sub_mem_Icc hh ht
    have e1 := integral_sum_mul_ornsteinUhlenbeck_sum hg (X c)
      (abs_le.2 ⟨by linarith [ht.1], ht.2⟩)
    have e4 := integral_sum_mul_ornsteinUhlenbeck_sum hg (X c) (t := 1) (by norm_num)
    simp only [ornsteinUhlenbeck_one] at e4
    have e5 : ∫ x, (∑ i, X c i * g i x) ^ 2 ∂γ =
        ∫ x, (∑ i, X c i * g i x) * (∑ i, X c i * g i x) ∂γ := by
      simp_rw [sq]
    rw [e1, integral_sum_mul hg (X c), integral_sum_mul_smul hg (X c), e5, e4,
      norm_sum_smul_sq, ← sum_sum_mul_sub_sub] at key
    exact key
  rw [← sum_sum_mul_eq_of_eq_sum_mul hX, ← sum_sum_mul_eq_of_eq_sum_mul hX]
  refine ⟨Finset.sum_nonneg fun c _ ↦ (hc c).1, ?_⟩
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun c _ ↦ (hc c).2

theorem integral_indicator_smul_id {A : Set (EuclideanSpace ℝ (Fin n))} (hA : MeasurableSet A) :
    ∫ x, A.indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ) x • x ∂γ = moment A := by
  rw [moment, ← integral_indicator hA]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  by_cases hx : x ∈ A <;> simp [hx]

theorem integral_indicator_mul_indicator {A : Fin k → Set (EuclideanSpace ℝ (Fin n))}
    (hA : IsPartition A) (i j : Fin k) :
    ∫ x, (A i).indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ) x *
        (A j).indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ) x ∂γ =
      if i = j then (γ).real (A i) else 0 := by
  split_ifs with hij
  · subst hij
    have e : (fun x ↦ (A i).indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ) x *
        (A i).indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ) x) = (A i).indicator 1 := by
      funext x
      by_cases hx : x ∈ A i <;> simp [hx]
    rw [e, integral_indicator_one (hA.1 i)]
  · refine integral_eq_zero_of_ae ?_
    filter_upwards [hA.2] with x hx
    obtain ⟨l, -, hl⟩ := hx
    by_cases hi : x ∈ A i
    · have hj : x ∉ A j := fun hj ↦ hij ((hl i hi).trans (hl j hj).symm)
      simp [hj]
    · simp [hi]

theorem sum_sum_sub_ite_mul (B : Matrix (Fin k) (Fin k) ℝ) (X : Fin k → Fin k → ℝ) :
    ∑ i, ∑ j, (B i j - if i = j then 1 else 0) * X i j =
      ∑ i, ∑ j, B i j * X i j - ∑ i, X i i := by
  simp [sub_mul, Finset.sum_sub_distrib, ite_mul]

theorem abs_sum_sum_sub_ite_mul_le {B : Matrix (Fin k) (Fin k) ℝ} {ε : ℝ}
    (hε : ∀ i j, |B i j - if i = j then 1 else 0| ≤ ε) {X : Fin k → Fin k → ℝ}
    (hX : ∀ i j, 0 ≤ X i j) :
    |∑ i, ∑ j, (B i j - if i = j then 1 else 0) * X i j| ≤ ε * ∑ i, ∑ j, X i j := by
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [abs_mul, abs_of_nonneg (hX i j)]
  exact mul_le_mul_of_nonneg_right (hε i j) (hX i j)

theorem sum_sum_mul_sub_sub_eq (B : Matrix (Fin k) (Fin k) ℝ) (S P Q : Fin k → Fin k → ℝ)
    (t : ℝ) :
    ∑ i, ∑ j, B i j * (S i j - P i j - t * Q i j) =
      ∑ i, ∑ j, B i j * S i j - ∑ i, ∑ j, B i j * P i j - t * ∑ i, ∑ j, B i j * Q i j := by
  rw [Finset.mul_sum]
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

theorem abs_kernelValue_sub_le {A : Fin k → Set (EuclideanSpace ℝ (Fin n))} (hA : IsPartition A)
    {B : Matrix (Fin k) (Fin k) ℝ} (hB : B.PosSemidef) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε : ∀ i j, |B i j - if i = j then 1 else 0| ≤ ε) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    |kernelValue B A - ∑ i, ‖moment (A i)‖ ^ 2| ≤ 2 * ε / t + (1 + ε) * t := by
  let g : Fin k → EuclideanSpace ℝ (Fin n) → ℝ := fun i ↦ (A i).indicator 1
  have hg : ∀ i, LinearGrowth (g i) := fun i ↦ linearGrowth_indicator (hA.1 i)
  have htI : t ∈ Icc (0 : ℝ) 1 := ⟨ht0.le, ht1.le⟩
  have hp : ∀ i, ∫ x, g i x ∂γ = (γ).real (A i) := fun i ↦ integral_indicator_one (hA.1 i)
  have hW : ∀ i, ∫ x, g i x • x ∂γ = moment (A i) := fun i ↦ integral_indicator_smul_id (hA.1 i)
  have hG : ∀ i j, ∫ x, g i x * g j x ∂γ = if i = j then (γ).real (A i) else 0 :=
    integral_indicator_mul_indicator hA
  have hG2 : ∀ i, ∫ x, g i x ^ 2 ∂γ = (γ).real (A i) := fun i ↦ by
    simp_rw [sq]
    rw [hG]
    simp
  have hsum : ∀ᵐ x ∂γ, ∑ i, g i x = 1 := by
    filter_upwards [hA.2] with x hx
    obtain ⟨l, hl, hu⟩ := hx
    rw [Finset.sum_eq_single l]
    · simp [g, hl]
    · intro j _ hj
      simp [g, show x ∉ A j from fun h ↦ hj (hu j h)]
    · simp
  have hp1 : ∑ i, (γ).real (A i) = 1 := by
    simp_rw [← hp]
    rw [← integral_finsetSum _ fun i _ ↦ (hg i).integrable, integral_congr_ae hsum]
    simp
  have hS0 : ∀ i j, 0 ≤ ∫ x, g i x * ornsteinUhlenbeck t (g j) x ∂γ := fun i j ↦
    integral_nonneg fun x ↦ mul_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x)
      (ornsteinUhlenbeck_indicator_mem_Icc (hA.1 j) t x).1
  have hS1 : ∑ i, ∑ j, ∫ x, g i x * ornsteinUhlenbeck t (g j) x ∂γ = 1 := by
    have h := integral_sum_mul_ornsteinUhlenbeck_sum hg (fun _ ↦ (1 : ℝ)) (t := t)
      (abs_le.2 ⟨by linarith, ht1.le⟩)
    simp only [one_mul] at h
    have hT : ∀ x, ornsteinUhlenbeck t (fun y ↦ ∑ i, g i y) x = 1 := fun x ↦ by
      rw [ornsteinUhlenbeck_congr_ae ⟨by linarith, ht1⟩ hsum x, ornsteinUhlenbeck_const]
    rw [← h]
    simp_rw [hT, mul_one]
    rw [integral_congr_ae hsum]
    simp
  have hP0 : ∀ i j, 0 ≤ (γ).real (A i) * (γ).real (A j) := fun i j ↦
    mul_nonneg measureReal_nonneg measureReal_nonneg
  have hP1 : ∑ i, ∑ j, (γ).real (A i) * (γ).real (A j) = 1 := by
    rw [← Finset.sum_mul_sum, hp1, one_mul]
  have hΦB := sum_sum_mul_sub_mem_Icc hg hB htI
  simp only [hp, hW, hG] at hΦB
  have hΦI : ∀ i, ∫ x, g i x * ornsteinUhlenbeck t (g i) x ∂γ - (γ).real (A i) ^ 2 -
      t * ‖moment (A i)‖ ^ 2 ∈ Icc 0 (t ^ 2 * (γ).real (A i)) := fun i ↦ by
    have h := integral_mul_ornsteinUhlenbeck_sub_mem_Icc (hg i) htI
    rwa [hp, hW, hG2] at h
  have hdiag : ∑ i, ∑ j, B i j * (if i = j then (γ).real (A i) else 0) ≤ 1 + ε := by
    have e : ∑ i, ∑ j, B i j * (if i = j then (γ).real (A i) else 0) =
        ∑ i, B i i * (γ).real (A i) := by
      simp [mul_ite]
    have h' : ∀ i, B i i ≤ 1 + ε := fun i ↦ by
      have h := hε i i
      simp only [ite_true] at h
      linarith [(abs_le.1 h).2]
    rw [e]
    calc ∑ i, B i i * (γ).real (A i) ≤ ∑ i, (1 + ε) * (γ).real (A i) :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (h' i) measureReal_nonneg
      _ = 1 + ε := by rw [← Finset.mul_sum, hp1, mul_one]
  have hI_sum : ∑ i, (∫ x, g i x * ornsteinUhlenbeck t (g i) x ∂γ - (γ).real (A i) ^ 2 -
      t * ‖moment (A i)‖ ^ 2) ∈ Icc 0 (t ^ 2) := by
    refine ⟨Finset.sum_nonneg fun i _ ↦ (hΦI i).1, ?_⟩
    calc _ ≤ ∑ i, t ^ 2 * (γ).real (A i) := Finset.sum_le_sum fun i _ ↦ (hΦI i).2
      _ = t ^ 2 := by rw [← Finset.mul_sum, hp1, mul_one]
  have hc := abs_sum_sum_sub_ite_mul_le hε hS0
  have hd := abs_sum_sum_sub_ite_mul_le hε hP0
  rw [hS1] at hc
  rw [hP1] at hd
  rw [sum_sum_sub_ite_mul] at hc hd
  rw [sum_sum_mul_sub_sub_eq] at hΦB
  have hK : kernelValue B A = ∑ i, ∑ j, B i j * ⟪moment (A i), moment (A j)⟫ := rfl
  have hI : ∑ i, (∫ x, g i x * ornsteinUhlenbeck t (g i) x ∂γ - (γ).real (A i) ^ 2 -
      t * ‖moment (A i)‖ ^ 2) = ∑ i, ∫ x, g i x * ornsteinUhlenbeck t (g i) x ∂γ -
        ∑ i, (γ).real (A i) * (γ).real (A i) - t * ∑ i, ‖moment (A i)‖ ^ 2 := by
    simp only [Finset.sum_sub_distrib, Finset.mul_sum, sq]
  rw [hI] at hI_sum
  rw [hK]
  have hε2 : 0 ≤ ε * t ^ 2 := mul_nonneg hε0 (sq_nonneg t)
  have hR : (2 * ε / t + (1 + ε) * t) * t = 2 * ε + (1 + ε) * t ^ 2 := by
    rw [add_mul, div_mul_cancel₀ _ ht0.ne']
    ring
  have hup := (abs_le.1 hc).2
  have hlo := (abs_le.1 hc).1
  have hup' := (abs_le.1 hd).2
  have hlo' := (abs_le.1 hd).1
  rw [abs_le]
  constructor
  · refine le_of_mul_le_mul_right ?_ ht0
    rw [neg_mul, hR]
    nlinarith [hΦB.1, hΦB.2, hI_sum.1, hI_sum.2, hdiag]
  · refine le_of_mul_le_mul_right ?_ ht0
    rw [hR]
    nlinarith [hΦB.1, hΦB.2, hI_sum.1, hI_sum.2, hdiag]

end B0172
