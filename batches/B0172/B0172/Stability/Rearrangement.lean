module

public import B0172.Propeller.Optimality
public import B0172.Stability.LimitCoordinates
public import B0172.Gaussian.MergingBounds
public import B0172.Gaussian.MomentInequality
public import Mathlib.Data.Fin.Tuple.Sort
public import B0172.Gaussian.GramLaw
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

namespace B0172

open MeasureTheory ProbabilityTheory Finset
open scoped RealInnerProductSpace

variable {n k : ℕ}

local notation "γ" => stdGaussian (EuclideanSpace ℝ (Fin n))

theorem sum_measureReal_eq_one {A : Fin k → Set (EuclideanSpace ℝ (Fin n))}
    (hA : IsPartition A) : ∑ i, (γ).real (A i) = 1 := by
  have h := sum_setIntegral hA (f := fun _ ↦ (1 : ℝ)) (integrable_const 1)
  simpa [setIntegral_const, integral_const] using h

theorem pos_of_isPartition {A : Fin k → Set (EuclideanSpace ℝ (Fin n))} (hA : IsPartition A) :
    0 < k := by
  rcases Nat.eq_zero_or_pos k with rfl | h
  · have h1 := sum_measureReal_eq_one hA
    simp at h1
  · exact h

theorem two_mul_inner_moment_le {A : Fin k → Set (EuclideanSpace ℝ (Fin n))}
    (hA : IsPartition A) {C : ℝ}
    (hC : ∀ (k' : ℕ) (B : Fin k' → Set (EuclideanSpace ℝ (Fin n))),
      IsPartition B → ∑ l, ‖moment (B l)‖ ^ 2 ≤ C)
    {a b : Fin k} (hab : a ≠ b) :
    2 * ⟪moment (A a), moment (A b)⟫ ≤ C - ∑ l, ‖moment (A l)‖ ^ 2 := by
  have h := norm_sum_compl_sq_le hA hC {a, b}
  have hs := sum_moment hA
  rw [← Finset.sum_add_sum_compl {a, b}, Finset.sum_pair hab] at hs
  have hsum : ∑ i ∈ ({a, b} : Finset (Fin k))ᶜ, moment (A i) =
      -(moment (A a) + moment (A b)) :=
    eq_neg_of_add_eq_zero_right hs
  have hF := Finset.sum_add_sum_compl ({a, b} : Finset (Fin k)) fun l ↦ ‖moment (A l)‖ ^ 2
  rw [Finset.sum_pair hab] at hF
  rw [hsum, norm_neg, norm_add_sq_real] at h
  linarith

noncomputable def massOrder (A : Fin k → Set (EuclideanSpace ℝ (Fin n))) :
    Equiv.Perm (Fin k) :=
  Tuple.sortDesc fun i ↦ (γ).real (A i)

theorem antitone_measureReal_massOrder (A : Fin k → Set (EuclideanSpace ℝ (Fin n))) :
    Antitone fun i ↦ (γ).real (A (massOrder A i)) :=
  fun _ _ hij ↦ Tuple.antitone_sortDesc (fun i ↦ (γ).real (A i)) hij

theorem measureReal_massOrder_le {A : Fin k → Set (EuclideanSpace ℝ (Fin n))}
    (hA : IsPartition A) (i : Fin k) :
    (γ).real (A (massOrder A i)) ≤ 1 / (((i : ℕ) : ℝ) + 1) := by
  set σ := massOrder A
  have hanti := antitone_measureReal_massOrder A
  have h1 : ∑ j ∈ Finset.Iic i, (γ).real (A (σ i)) ≤ ∑ j ∈ Finset.Iic i, (γ).real (A (σ j)) :=
    Finset.sum_le_sum fun j hj ↦ hanti (Finset.mem_Iic.1 hj)
  have h2 : ∑ j ∈ Finset.Iic i, (γ).real (A (σ j)) ≤ ∑ j, (γ).real (A (σ j)) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ ↦ measureReal_nonneg
  have h3 : ∑ j, (γ).real (A (σ j)) = 1 := by
    rw [Equiv.sum_comp σ (fun l ↦ (γ).real (A l))]
    exact sum_measureReal_eq_one hA
  rw [Finset.sum_const, Fin.card_Iic, nsmul_eq_mul] at h1
  rw [le_div_iff₀ (by positivity)]
  push_cast at h1
  linarith

noncomputable def rearrangedMoment (A : Fin k → Set (EuclideanSpace ℝ (Fin n))) (i : ℕ) :
    EuclideanSpace ℝ (Fin n) :=
  if h : i < k then moment (A (massOrder A ⟨i, h⟩)) else 0

noncomputable def rearrangedMass (A : Fin k → Set (EuclideanSpace ℝ (Fin n))) (i : ℕ) : ℝ :=
  if h : i < k then (γ).real (A (massOrder A ⟨i, h⟩)) else 0

theorem rearrangedMoment_of_le (A : Fin k → Set (EuclideanSpace ℝ (Fin n))) {i : ℕ}
    (hi : k ≤ i) : rearrangedMoment A i = 0 := by
  simp [rearrangedMoment, not_lt.2 hi]

theorem sum_range_rearrangedMoment {M : Type*} [AddCommMonoid M]
    (A : Fin k → Set (EuclideanSpace ℝ (Fin n))) (g : EuclideanSpace ℝ (Fin n) → M)
    (hg : g 0 = 0) (N : ℕ) :
    ∑ i ∈ range N, g (rearrangedMoment A i) =
      ∑ l, if (((massOrder A).symm l : Fin k) : ℕ) < N then g (moment (A l)) else 0 := by
  calc ∑ i ∈ range N, g (rearrangedMoment A i)
      = ∑ i ∈ range N, if i < k then g (rearrangedMoment A i) else 0 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        split_ifs with h
        · rfl
        · rw [rearrangedMoment_of_le A (not_lt.1 h), hg]
    _ = ∑ i ∈ range k, if i < N then g (rearrangedMoment A i) else 0 := by
        rw [← Finset.sum_filter, ← Finset.sum_filter]
        congr 1
        ext i
        simp only [Finset.mem_filter, Finset.mem_range]
        omega
    _ = ∑ i : Fin k, if (i : ℕ) < N then g (moment (A (massOrder A i))) else 0 := by
        rw [← Fin.sum_univ_eq_sum_range (fun i ↦ if i < N then g (rearrangedMoment A i) else 0)]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [rearrangedMoment, i.isLt]
    _ = _ := by
        refine (Equiv.sum_comp (massOrder A).symm (fun i : Fin k ↦
          if (i : ℕ) < N then g (moment (A (massOrder A i))) else 0)).symm.trans ?_
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        simp

theorem sum_norm_rearrangedMoment_le (A : Fin k → Set (EuclideanSpace ℝ (Fin n))) (N : ℕ) :
    ∑ i ∈ range N, ‖rearrangedMoment A i‖ ^ 2 ≤ ∑ l, ‖moment (A l)‖ ^ 2 := by
  rw [sum_range_rearrangedMoment A (fun z ↦ ‖z‖ ^ 2) (by simp)]
  refine Finset.sum_le_sum fun l _ ↦ ?_
  split_ifs
  · exact le_rfl
  · positivity

theorem norm_moment_sq_le_tailBound {E : Set (EuclideanSpace ℝ (Fin n))} (hE : MeasurableSet E)
    {N : ℕ} (hp : (γ).real E ≤ 1 / ((N : ℝ) + 1)) :
    ‖moment E‖ ^ 2 ≤ tailBound N * (γ).real E := by
  have h8 := norm_moment_pow_eight_le hE
  set p := (γ).real E
  have hp0 : 0 ≤ p := measureReal_nonneg
  have hN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hpN : p * ((N : ℝ) + 1) ≤ 1 := by rwa [le_div_iff₀ hN] at hp
  have h4 := tailBound_pow_four N
  have h3 : p ^ 3 * ((N : ℝ) + 1) ^ 3 ≤ 1 := by
    have := pow_le_pow_left₀ (by positivity) hpN 3
    rwa [mul_pow, one_pow] at this
  have key : (‖moment E‖ ^ 2) ^ 4 ≤ (tailBound N * p) ^ 4 := by
    rw [← pow_mul, mul_pow, h4]
    have hle : 161280 * p ^ 7 ≤ 161280 / ((N : ℝ) + 1) ^ 3 * p ^ 4 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      have hp4 : 0 ≤ 161280 * p ^ 4 := by positivity
      have := mul_le_mul_of_nonneg_left h3 hp4
      linarith
    calc ‖moment E‖ ^ (2 * 4) = ‖moment E‖ ^ 8 := by norm_num
      _ ≤ 161280 * p ^ 7 := h8
      _ ≤ _ := hle
  exact (pow_le_pow_iff_left₀ (by positivity)
    (mul_nonneg (tailBound_nonneg N) hp0) (by norm_num)).1 key

theorem sum_rearrangedMass {A : Fin k → Set (EuclideanSpace ℝ (Fin n))} (hA : IsPartition A) :
    ∑ i ∈ range k, rearrangedMass A i = 1 := by
  rw [← Fin.sum_univ_eq_sum_range (rearrangedMass A)]
  have : ∀ i : Fin k, rearrangedMass A i = (γ).real (A (massOrder A i)) := by
    intro i
    simp [rearrangedMass, i.isLt]
  simp_rw [this]
  rw [Equiv.sum_comp (massOrder A) (fun l ↦ (γ).real (A l))]
  exact sum_measureReal_eq_one hA

theorem sum_norm_moment_le_add_tailBound {A : Fin k → Set (EuclideanSpace ℝ (Fin n))}
    (hA : IsPartition A) (N : ℕ) :
    ∑ l, ‖moment (A l)‖ ^ 2 ≤ ∑ i ∈ range N, ‖rearrangedMoment A i‖ ^ 2 + tailBound N := by
  have e : ∑ l, ‖moment (A l)‖ ^ 2 = ∑ i ∈ range k, ‖rearrangedMoment A i‖ ^ 2 := by
    rw [← Fin.sum_univ_eq_sum_range (fun i ↦ ‖rearrangedMoment A i‖ ^ 2),
      ← Equiv.sum_comp (massOrder A) (fun l ↦ ‖moment (A l)‖ ^ 2)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [rearrangedMoment, i.isLt]
  rw [e, ← Finset.sum_inter_add_sum_sdiff (range k) (range N)]
  have h1 : ∑ i ∈ range k ∩ range N, ‖rearrangedMoment A i‖ ^ 2 ≤
      ∑ i ∈ range N, ‖rearrangedMoment A i‖ ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun _ _ _ ↦ by positivity
  have h2 : ∑ i ∈ range k \ range N, ‖rearrangedMoment A i‖ ^ 2 ≤
      ∑ i ∈ range k \ range N, tailBound N * rearrangedMass A i := by
    refine Finset.sum_le_sum fun i hi ↦ ?_
    simp only [Finset.mem_sdiff, Finset.mem_range, not_lt] at hi
    have hle := measureReal_massOrder_le hA ⟨i, hi.1⟩
    have hle' : (γ).real (A (massOrder A ⟨i, hi.1⟩)) ≤ 1 / ((N : ℝ) + 1) := by
      refine hle.trans ?_
      have hNi : (N : ℝ) ≤ (((⟨i, hi.1⟩ : Fin k) : ℕ) : ℝ) := by
        simp only []
        exact_mod_cast hi.2
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    have := norm_moment_sq_le_tailBound (hA.1 (massOrder A ⟨i, hi.1⟩)) hle'
    simpa [rearrangedMoment, rearrangedMass, hi.1] using this
  have h3 : ∑ i ∈ range k \ range N, tailBound N * rearrangedMass A i ≤ tailBound N := by
    rw [← Finset.mul_sum]
    have hs : ∑ i ∈ range k \ range N, rearrangedMass A i ≤ ∑ i ∈ range k, rearrangedMass A i :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun i _ _ ↦ by
        unfold rearrangedMass
        split_ifs
        · exact measureReal_nonneg
        · exact le_rfl
    rw [sum_rearrangedMass hA] at hs
    have := tailBound_nonneg N
    nlinarith
  linarith

theorem sum_norm_rearrangedMoment_le_integral {A : Fin k → Set (EuclideanSpace ℝ (Fin n))}
    (hA : IsPartition A) (N : ℕ) :
    ∑ i ∈ range N, ‖rearrangedMoment A i‖ ^ 2 ≤
      ∫ x, maxInner (Matrix.vecCons 0 fun i : Fin N ↦ rearrangedMoment A i) x ∂γ := by
  have : NeZero k := ⟨(pos_of_isPartition hA).ne'⟩
  set w : Fin k → EuclideanSpace ℝ (Fin n) := fun l ↦
    if (((massOrder A).symm l : Fin k) : ℕ) < N then moment (A l) else 0
  have h1 := sum_inner_moment_le hA w
  have e : ∑ l, ⟪w l, moment (A l)⟫ = ∑ i ∈ range N, ‖rearrangedMoment A i‖ ^ 2 := by
    rw [sum_range_rearrangedMoment A (fun z ↦ ‖z‖ ^ 2) (by simp)]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp only [w]
    split_ifs
    · exact real_inner_self_eq_norm_sq _
    · exact inner_zero_left _
  rw [e] at h1
  refine h1.trans (integral_mono (integrable_maxInner w) (integrable_maxInner _) fun x ↦ ?_)
  refine maxInner_le fun l ↦ ?_
  simp only [w]
  split_ifs with h
  · have hm : moment (A l) = rearrangedMoment A ((massOrder A).symm l) := by
      simp [rearrangedMoment]
    rw [hm]
    exact inner_le_maxInner (Matrix.vecCons 0 fun i : Fin N ↦ rearrangedMoment A i) x
      (Fin.succ ⟨_, h⟩)
  · rw [inner_zero_left]
    have := inner_le_maxInner (Matrix.vecCons 0 fun i : Fin N ↦ rearrangedMoment A i) x 0
    simpa using this

theorem norm_sum_rearrangedMoment_sq_le {A : Fin k → Set (EuclideanSpace ℝ (Fin n))}
    (hA : IsPartition A) {C : ℝ}
    (hC : ∀ (k' : ℕ) (B : Fin k' → Set (EuclideanSpace ℝ (Fin n))),
      IsPartition B → ∑ l, ‖moment (B l)‖ ^ 2 ≤ C) (N : ℕ) :
    ‖∑ i ∈ range N, rearrangedMoment A i‖ ^ 2 ≤
      C - ∑ i ∈ range N, ‖rearrangedMoment A i‖ ^ 2 := by
  set S := Finset.univ.filter fun l : Fin k ↦ ¬(((massOrder A).symm l : Fin k) : ℕ) < N
  have h := norm_sum_compl_sq_le hA hC S
  have hc : Sᶜ = Finset.univ.filter fun l : Fin k ↦ (((massOrder A).symm l : Fin k) : ℕ) < N := by
    ext l
    simp [S]
  rw [hc, Finset.sum_filter, Finset.sum_filter] at h
  rw [sum_range_rearrangedMoment A (fun z ↦ z) rfl, sum_range_rearrangedMoment A (fun z ↦ ‖z‖ ^ 2)
    (by simp)]
  simpa using h

theorem two_mul_inner_rearrangedMoment_le {A : Fin k → Set (EuclideanSpace ℝ (Fin n))}
    (hA : IsPartition A) {C : ℝ}
    (hC : ∀ (k' : ℕ) (B : Fin k' → Set (EuclideanSpace ℝ (Fin n))),
      IsPartition B → ∑ l, ‖moment (B l)‖ ^ 2 ≤ C) {i j : ℕ} (hij : i ≠ j) :
    2 * ⟪rearrangedMoment A i, rearrangedMoment A j⟫ ≤ C - ∑ l, ‖moment (A l)‖ ^ 2 := by
  have h0 : 0 ≤ C - ∑ l, ‖moment (A l)‖ ^ 2 := sub_nonneg.2 (hC _ _ hA)
  by_cases hi : i < k
  · by_cases hj : j < k
    · have hne : massOrder A ⟨i, hi⟩ ≠ massOrder A ⟨j, hj⟩ := fun h ↦
        hij (congrArg Fin.val ((massOrder A).injective h))
      have := two_mul_inner_moment_le hA hC hne
      simpa [rearrangedMoment, hi, hj] using this
    · rw [rearrangedMoment_of_le A (not_lt.1 hj), inner_zero_right, mul_zero]
      exact h0
  · rw [rearrangedMoment_of_le A (not_lt.1 hi), inner_zero_left, mul_zero]
    exact h0

def IsApproximateCoordinates (c : ℕ → ℕ → ℝ) (δ : ℝ) : Prop :=
  (∀ i j, i < j → c i j = 0) ∧ (∀ i j, |c i j| ≤ 1) ∧
  (∀ N, ∑ i : Fin N, ‖coordinateVector c N i‖ ^ 2 ≤ 9 / (8 * Real.pi)) ∧
  (∀ N, 9 / (8 * Real.pi) - tailBound N - δ ≤
    ∫ x, maxInner (Matrix.vecCons 0 fun i : Fin N ↦ coordinateVector c N i) x
      ∂stdGaussian (EuclideanSpace ℝ (Fin N))) ∧
  (∀ N, ‖∑ i : Fin N, coordinateVector c N i‖ ^ 2 ≤ tailBound N + δ) ∧
  (∀ N (i j : Fin N), i ≠ j → ⟪coordinateVector c N i, coordinateVector c N j⟫ ≤ δ / 2)

theorem inner_coordinateVector_gramSchmidtCoordinate {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (f : ℕ → E) {N i : ℕ} (hi : i < N) (l : ℕ) :
    ⟪coordinateVector (gramSchmidtCoordinate f) N i,
      coordinateVector (gramSchmidtCoordinate f) N l⟫ = ⟪f i, f l⟫ := by
  rw [inner_coordinateVector, inner_eq_sum_gramSchmidtCoordinate f hi]

theorem div_pi_le_one : 9 / (8 * Real.pi) ≤ 1 := by
  rw [div_le_one (by positivity)]
  linarith [Real.pi_gt_three]

theorem isApproximateCoordinates (hP : PropellerEquality)
    {A : Fin k → Set (EuclideanSpace ℝ (Fin n))} (hA : IsPartition A) :
    IsApproximateCoordinates (gramSchmidtCoordinate (rearrangedMoment A))
      (9 / (8 * Real.pi) - ∑ l, ‖moment (A l)‖ ^ 2) := by
  set f := rearrangedMoment A
  set c := gramSchmidtCoordinate f
  have hC : ∀ (k' : ℕ) (B : Fin k' → Set (EuclideanSpace ℝ (Fin n))),
      IsPartition B → ∑ l, ‖moment (B l)‖ ^ 2 ≤ 9 / (8 * Real.pi) :=
    fun k' B hB ↦ (hP n k' B hB).1
  have hFC := hC k A hA
  have hsum : ∀ N, ∑ i : Fin N, ‖coordinateVector c N i‖ ^ 2 =
      ∑ i ∈ range N, ‖f i‖ ^ 2 := by
    intro N
    rw [← Fin.sum_univ_eq_sum_range (fun i ↦ ‖f i‖ ^ 2)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      inner_coordinateVector_gramSchmidtCoordinate f i.isLt]
  have hlow := sum_norm_moment_le_add_tailBound hA
  refine ⟨fun i j h ↦ gramSchmidtCoordinate_eq_zero f h, fun i j ↦ ?_, fun N ↦ ?_, fun N ↦ ?_,
    fun N ↦ ?_, fun N i j hij ↦ ?_⟩
  · refine (abs_gramSchmidtCoordinate_le f i j).trans ?_
    have h1 : ‖f i‖ ^ 2 ≤ ∑ m ∈ range (i + 1), ‖f m‖ ^ 2 :=
      Finset.single_le_sum (f := fun m ↦ ‖f m‖ ^ 2) (fun _ _ ↦ by positivity)
        (Finset.mem_range.2 (Nat.lt_succ_self i))
    have h2 := sum_norm_rearrangedMoment_le A (i + 1)
    have h3 := div_pi_le_one
    nlinarith [norm_nonneg (f i)]
  · rw [hsum]
    exact (sum_norm_rearrangedMoment_le A N).trans hFC
  · have hG : ∀ a b : Fin (N + 1),
        ⟪(Matrix.vecCons 0 fun i : Fin N ↦ coordinateVector c N i) a,
          (Matrix.vecCons 0 fun i : Fin N ↦ coordinateVector c N i) b⟫ =
        ⟪(Matrix.vecCons 0 fun i : Fin N ↦ f i) a, (Matrix.vecCons 0 fun i : Fin N ↦ f i) b⟫ := by
      intro a b
      refine Fin.cases ?_ (fun i ↦ ?_) a <;> refine Fin.cases ?_ (fun j ↦ ?_) b <;>
        simp only [Matrix.cons_val_zero, Matrix.cons_val_succ, inner_zero_left,
          inner_zero_right]
      exact inner_coordinateVector_gramSchmidtCoordinate f i.isLt j
    rw [integral_maxInner_eq hG]
    have := sum_norm_rearrangedMoment_le_integral hA N
    have := hlow N
    linarith
  · have e : ‖∑ i : Fin N, coordinateVector c N i‖ ^ 2 = ‖∑ i ∈ range N, f i‖ ^ 2 := by
      rw [← Fin.sum_univ_eq_sum_range f, norm_sum_sq_eq, norm_sum_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      exact inner_coordinateVector_gramSchmidtCoordinate f i.isLt j
    rw [e]
    have := norm_sum_rearrangedMoment_sq_le hA hC N
    have := hlow N
    linarith
  · rw [inner_coordinateVector_gramSchmidtCoordinate f i.isLt]
    have := two_mul_inner_rearrangedMoment_le hA hC (Fin.val_injective.ne hij)
    linarith

end B0172
