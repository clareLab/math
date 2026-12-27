module

public import B0155.Chain.Eigenfunction
public import B0155.Chain.Decay
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Exp

@[expose] public section

namespace B0155

open Matrix Finset Filter Topology

noncomputable section

variable {n : ℕ}

theorem isReversibleRates_of_isEdgeRates {w : Matrix (Fin n) (Fin n) ℝ} (hw : IsEdgeRates w) :
    IsReversibleRates w :=
  ⟨fun s s' => hw.1.apply s' s, hw.2.2⟩

theorem generator_isHermitian {w : Matrix (Fin n) (Fin n) ℝ} (hw : IsEdgeRates w) :
    (generator w).IsHermitian := by
  unfold Matrix.IsHermitian
  rw [Matrix.conjTranspose_eq_transpose_of_trivial]
  exact generator_isSymm (isReversibleRates_of_isEdgeRates hw).1

def walkEigenvector {w : Matrix (Fin n) (Fin n) ℝ} (hw : IsEdgeRates w) (j a : Fin n) : ℝ :=
  (generator_isHermitian hw).eigenvectorBasis j a

def walkEigenvalue {w : Matrix (Fin n) (Fin n) ℝ} (hw : IsEdgeRates w) (j : Fin n) : ℝ :=
  (generator_isHermitian hw).eigenvalues j

variable {w : Matrix (Fin n) (Fin n) ℝ} (hw : IsEdgeRates w)

include hw

theorem walkEigenvector_eigen (j : Fin n) :
    generator w *ᵥ walkEigenvector hw j = walkEigenvalue hw j • walkEigenvector hw j :=
  (generator_isHermitian hw).mulVec_eigenvectorBasis j

theorem sum_walkEigenvector_mul (a b : Fin n) :
    ∑ j, walkEigenvector hw j a * walkEigenvector hw j b = if a = b then 1 else 0 := by
  have hU := mem_unitaryGroup_iff.1 (generator_isHermitian hw).eigenvectorUnitary.2
  have h := congrFun (congrFun hU a) b
  rw [Matrix.mul_apply, Matrix.one_apply] at h
  simpa [Matrix.star_apply, IsHermitian.eigenvectorUnitary_apply, walkEigenvector] using h

theorem sum_sq_walkEigenvector (j : Fin n) : ∑ a, walkEigenvector hw j a ^ 2 = 1 := by
  have hU := mem_unitaryGroup_iff'.1 (generator_isHermitian hw).eigenvectorUnitary.2
  have h := congrFun (congrFun hU j) j
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at h
  simpa [Matrix.star_apply, IsHermitian.eigenvectorUnitary_apply, walkEigenvector, sq] using h

theorem abs_walkEigenvector_le (j a : Fin n) : |walkEigenvector hw j a| ≤ 1 := by
  have h := sum_walkEigenvector_mul hw a a
  rw [ite_eq_left rfl] at h
  have h1 : walkEigenvector hw j a ^ 2 ≤ 1 := by
    rw [← h]
    have := Finset.single_le_sum (f := fun i => walkEigenvector hw i a * walkEigenvector hw i a)
      (fun i _ => mul_self_nonneg _) (mem_univ j)
    simpa [sq] using this
  rw [← abs_one] at h1 ⊢
  exact sq_le_sq.1 (by simpa using h1)

theorem transitionMatrix_walk_apply (t : ℝ) (a b : Fin n) :
    transitionMatrix (generator w) t a b =
      ∑ j, Real.exp (-walkEigenvalue hw j * t) *
        (walkEigenvector hw j a * walkEigenvector hw j b) := by
  have h := transitionMatrix_apply_of_sum_eigen (isReversibleRates_of_isEdgeRates hw)
    (fun j y => walkEigenvector hw j a * walkEigenvector hw j y) (walkEigenvalue hw)
    (fun j => by
      rw [show (fun y => walkEigenvector hw j a * walkEigenvector hw j y) =
        walkEigenvector hw j a • walkEigenvector hw j from rfl, Matrix.mulVec_smul,
        walkEigenvector_eigen hw j, smul_comm])
    one_ne_zero a (fun y => by rw [sum_walkEigenvector_mul hw a y]; simp [eq_comm]) t b
  rw [h, div_one]

theorem transitionMatrix_independentWalks_apply (k : ℕ) (t : ℝ) (x y : Fin k → Fin n) :
    transitionMatrix (generator (independentWalksRates k w)) t x y =
      ∏ ν, transitionMatrix (generator w) t (x ν) (y ν) := by
  rw [transitionMatrix_independentWalksRates_apply_of_sum_eigen hw.1 hw.2.2
    (fun a j b => walkEigenvector hw j a * walkEigenvector hw j b) (walkEigenvalue hw)
    (fun a j => by
      rw [show (fun b => walkEigenvector hw j a * walkEigenvector hw j b) =
        walkEigenvector hw j a • walkEigenvector hw j from rfl, Matrix.mulVec_smul,
        walkEigenvector_eigen hw j, smul_comm])
    one_ne_zero (fun a b => by rw [sum_walkEigenvector_mul hw a b]; simp [eq_comm]) t x y]
  refine Finset.prod_congr rfl fun ν _ => ?_
  rw [transitionMatrix_walk_apply hw, div_one]

omit hw in
theorem generator_mulVec_apply_rates (f : Fin n → ℝ) (a : Fin n) :
    (generator w *ᵥ f) a = ∑ b, w a b * (f a - f b) :=
  generator_mulVec_apply w f a

theorem sum_mul_generator_mulVec (f : Fin n → ℝ) :
    ∑ a, f a * (generator w *ᵥ f) a = (∑ a, ∑ b, w a b * (f a - f b) ^ 2) / 2 := by
  simp only [generator_mulVec_apply_rates, Finset.mul_sum]
  have h : ∑ a, ∑ b, f a * (w a b * (f a - f b)) = ∑ a, ∑ b, f b * (w a b * (f b - f a)) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
      rw [hw.1.apply a b]
  have h2 : ∑ a, ∑ b, w a b * (f a - f b) ^ 2 =
      ∑ a, ∑ b, f a * (w a b * (f a - f b)) + ∑ a, ∑ b, f b * (w a b * (f b - f a)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun b _ => by ring
  rw [h2, ← h]
  ring

theorem walkEigenvalue_eq (j : Fin n) :
    walkEigenvalue hw j = (∑ a, ∑ b, w a b *
      (walkEigenvector hw j a - walkEigenvector hw j b) ^ 2) / 2 := by
  rw [← sum_mul_generator_mulVec hw, walkEigenvector_eigen hw j]
  simp only [Pi.smul_apply, smul_eq_mul]
  have := sum_sq_walkEigenvector hw j
  calc walkEigenvalue hw j = walkEigenvalue hw j * ∑ a, walkEigenvector hw j a ^ 2 := by
        rw [this, mul_one]
    _ = _ := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ => by ring

theorem walkEigenvalue_nonneg (j : Fin n) : 0 ≤ walkEigenvalue hw j := by
  rw [walkEigenvalue_eq hw j]
  refine div_nonneg (Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => ?_) (by norm_num)
  exact mul_nonneg (hw.2.2 a b) (sq_nonneg _)

theorem walkEigenvector_const (hc : IsConnectedEdgeRates w) {j : Fin n}
    (hj : walkEigenvalue hw j = 0) (a b : Fin n) :
    walkEigenvector hw j a = walkEigenvector hw j b := by
  have h0 : ∑ a, ∑ b, w a b * (walkEigenvector hw j a - walkEigenvector hw j b) ^ 2 = 0 := by
    have := walkEigenvalue_eq hw j
    rw [hj] at this
    linarith
  have hterm : ∀ a b, w a b * (walkEigenvector hw j a - walkEigenvector hw j b) ^ 2 = 0 := by
    intro a b
    have hnn : ∀ a b, 0 ≤ w a b * (walkEigenvector hw j a - walkEigenvector hw j b) ^ 2 :=
      fun a b => mul_nonneg (hw.2.2 a b) (sq_nonneg _)
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun a _ =>
      Finset.sum_nonneg fun b _ => hnn a b).1 h0 a (mem_univ a)
    exact (Finset.sum_eq_zero_iff_of_nonneg fun b _ => hnn a b).1 h1 b (mem_univ b)
  have hadj : ∀ a b, (SimpleGraph.fromRel fun i j => 0 < w i j).Adj a b →
      walkEigenvector hw j a = walkEigenvector hw j b := by
    intro a b hab
    rw [SimpleGraph.fromRel_adj] at hab
    rcases hab.2 with h | h
    · have := hterm a b
      rcases mul_eq_zero.1 this with h' | h'
      · linarith
      · nlinarith [sq_nonneg (walkEigenvector hw j a - walkEigenvector hw j b)]
    · have := hterm b a
      rcases mul_eq_zero.1 this with h' | h'
      · linarith
      · nlinarith [sq_nonneg (walkEigenvector hw j b - walkEigenvector hw j a)]
  obtain ⟨p⟩ := hc.preconnected a b
  induction p with
  | nil => rfl
  | cons h _ ih => exact (hadj _ _ h).trans ih

theorem sum_walkEigenvector_eq_zero {j : Fin n} (hj : walkEigenvalue hw j ≠ 0) :
    ∑ a, walkEigenvector hw j a = 0 := by
  have h := sum_mulVec_mul_of_isSymm (generator_isSymm (isReversibleRates_of_isEdgeRates hw).1)
    (walkEigenvector hw j) fun _ => 1
  rw [walkEigenvector_eigen hw j,
    show generator w *ᵥ (fun _ => (1 : ℝ)) = 0 from generator_mulVec_one w] at h
  simp only [Pi.smul_apply, smul_eq_mul, mul_one, Pi.zero_apply, mul_zero, Finset.sum_const_zero,
    ← Finset.mul_sum] at h
  exact (mul_eq_zero.1 h).resolve_left hj

theorem abs_transitionMatrix_walk_sub_le (hc : IsConnectedEdgeRates w) (t : ℝ) (a b : Fin n) :
    |transitionMatrix (generator w) t a b - 1 / n| ≤
      ∑ j ∈ univ.filter (fun j => walkEigenvalue hw j ≠ 0),
        Real.exp (-walkEigenvalue hw j * t) := by
  set Z := univ.filter (fun j => walkEigenvalue hw j = 0)
  set N := univ.filter (fun j => walkEigenvalue hw j ≠ 0)
  have hsplit : ∀ s a b, transitionMatrix (generator w) s a b =
      ∑ j ∈ Z, walkEigenvector hw j a ^ 2 + ∑ j ∈ N, Real.exp (-walkEigenvalue hw j * s) *
        (walkEigenvector hw j a * walkEigenvector hw j b) := by
    intro s a b
    rw [transitionMatrix_walk_apply hw, ← Finset.sum_filter_add_sum_filter_not univ
      (fun j => walkEigenvalue hw j = 0)]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj0 := (Finset.mem_filter.1 hj).2
    rw [hj0, walkEigenvector_const hw hc hj0 b a]
    simp [sq]
  have hZ : ∑ j ∈ Z, walkEigenvector hw j a ^ 2 = 1 / n := by
    have hrow := sum_transitionMatrix_row w t a
    simp only [hsplit t a] at hrow
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Finset.sum_comm] at hrow
    have h0 : ∑ j ∈ N, ∑ b, Real.exp (-walkEigenvalue hw j * t) *
        (walkEigenvector hw j a * walkEigenvector hw j b) = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      simp only [← Finset.mul_sum]
      rw [sum_walkEigenvector_eq_zero hw (Finset.mem_filter.1 hj).2]
      ring
    rw [h0, add_zero] at hrow
    have hn : (n : ℝ) ≠ 0 := by
      rintro h
      rw [h, zero_mul] at hrow
      exact zero_ne_one hrow
    field_simp
    linarith
  rw [hsplit t a b, hZ, add_sub_cancel_left]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul, abs_of_pos (Real.exp_pos _), abs_mul]
  have h1 := abs_walkEigenvector_le hw j a
  have h2 := abs_walkEigenvector_le hw j b
  have h3 : |walkEigenvector hw j a| * |walkEigenvector hw j b| ≤ 1 := by
    nlinarith [abs_nonneg (walkEigenvector hw j a), abs_nonneg (walkEigenvector hw j b)]
  nlinarith [Real.exp_pos (-walkEigenvalue hw j * t)]

theorem eventually_transitionMatrix_walk_close (hc : IsConnectedEdgeRates w) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ T, 0 ≤ T ∧ ∀ t, T ≤ t → ∀ a b, |transitionMatrix (generator w) t a b - 1 / n| ≤ δ := by
  set N := univ.filter (fun j => walkEigenvalue hw j ≠ 0)
  have hlim : Tendsto (fun t : ℝ => ∑ j ∈ N, Real.exp (-walkEigenvalue hw j * t)) atTop (𝓝 0) := by
    rw [show (0 : ℝ) = ∑ j ∈ N, (0 : ℝ) by simp]
    refine tendsto_finsetSum _ fun j hj => ?_
    have hpos : 0 < walkEigenvalue hw j :=
      lt_of_le_of_ne (walkEigenvalue_nonneg hw j) (Finset.mem_filter.1 hj).2.symm
    have := Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop hpos)
    refine this.congr fun t => ?_
    simp [neg_mul]
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.1 (hlim.eventually (ge_mem_nhds hδ))
  refine ⟨max T 0, le_max_right _ _, fun t ht a b => ?_⟩
  exact (abs_transitionMatrix_walk_sub_le hw hc t a b).trans (hT t ((le_max_left _ _).trans ht))

end

end B0155
