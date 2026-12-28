module

public import B0173.Qubit.PairBlockVector
public import B0173.Classification.DisjointPairLowerBound
public import B0173.Classification.SupportLowerBound
public import B0173.Matrix.ExtremeEigenvalues

@[expose] public section

namespace B0173

open Finset Matrix
open scoped ComplexOrder

noncomputable section

variable {n : ℕ}

theorem isPair_iff (i j : Fin n) :
    ((i : ℕ) % 2 = 0 ∧ (j : ℕ) = i + 1) ↔ ∃ t, i = leftSite t ∧ j = rightSite t := by
  constructor
  · rintro ⟨h1, h2⟩
    have ht : (i : ℕ) / 2 < n / 2 := by have := j.isLt; omega
    refine ⟨⟨(i : ℕ) / 2, ht⟩, Fin.ext ?_, Fin.ext ?_⟩
    · simp only [leftSite, Fin.val_mk]
      omega
    · simp only [rightSite, Fin.val_mk]
      omega
  · rintro ⟨t, rfl, rfl⟩
    exact ⟨by show 2 * (t : ℕ) % 2 = 0; omega, rfl⟩

theorem sum_sum_eq_sum_pairs {M : Type*} [AddCommMonoid M] (F : Fin n → Fin n → M)
    (hF : ∀ i j : Fin n, ¬ ((i : ℕ) % 2 = 0 ∧ (j : ℕ) = i + 1) → F i j = 0) :
    ∑ i, ∑ j, F i j = ∑ t : Fin (n / 2), F (leftSite t) (rightSite t) := by
  have hinj : Function.Injective fun t : Fin (n / 2) => (leftSite t, rightSite t) := by
    intro t t' h
    have := Fin.mk.inj (Prod.mk.inj h).1
    exact Fin.ext (by omega)
  rw [← sum_product' (s := univ) (t := univ) (f := F), univ_product_univ]
  have h2 : ∑ t : Fin (n / 2), F (leftSite t) (rightSite t) =
      ∑ e ∈ univ.image (fun t : Fin (n / 2) => (leftSite t, rightSite t)), F e.1 e.2 :=
    (sum_image (f := fun e : Fin n × Fin n => F e.1 e.2) fun t _ t' _ h => hinj h).symm
  rw [h2]
  symm
  refine sum_subset (subset_univ _) fun e _ he => ?_
  refine hF e.1 e.2 fun h => he ?_
  obtain ⟨t, h1, h2⟩ := (isPair_iff e.1 e.2).1 h
  exact mem_image.2 ⟨t, mem_univ _, Prod.ext h1.symm h2.symm⟩

theorem dotProduct_mulVec_hamiltonian_pairBlockVector (M : TwoQubitMatrix)
    {x : Fin (n / 2) → Fin 2 × Fin 2 → ℂ} (hx : ∀ t, star (x t) ⬝ᵥ x t = 1)
    {w : Matrix (Fin n) (Fin n) ℝ}
    (hw : ∀ i j : Fin n, i ≠ j → ¬ ((i : ℕ) % 2 = 0 ∧ (j : ℕ) = i + 1) → w i j = 0) :
    star (pairBlockVector x) ⬝ᵥ (hamiltonian M w *ᵥ pairBlockVector x) =
      (∑ t, (w (leftSite t) (rightSite t) : ℂ) * (star (x t) ⬝ᵥ (M *ᵥ x t))) *
        (star (pairBlockVector x) ⬝ᵥ pairBlockVector x) := by
  rw [dotProduct_mulVec_hamiltonian, sum_sum_eq_sum_pairs, sum_mul]
  · refine sum_congr rfl fun t _ => ?_
    rw [ite_eq_left (leftSite_ne_rightSite t),
        dotProduct_mulVec_pairOperator_pairBlockVector M t (hx t)]
    ring
  · intro i j h
    split_ifs with hij
    · rw [hw i j hij h]
      simp
    · rfl

theorem exists_real_dotProduct_pairBlockVector {x : Fin (n / 2) → Fin 2 × Fin 2 → ℂ}
    (hx : ∀ t, star (x t) ⬝ᵥ x t = 1) :
    ∃ r : ℝ, 0 < r ∧ star (pairBlockVector x) ⬝ᵥ pairBlockVector x = (r : ℂ) :=
  ⟨_, sum_norm_sq_pos (pairBlockVector_ne_zero hx), dotProduct_star_self_eq _⟩

theorem disjointPairWeight_eq_zero (i j : Fin n) (h : ¬ ((i : ℕ) % 2 = 0 ∧ (j : ℕ) = i + 1)) :
    disjointPairWeight n i j = 0 := by
  unfold disjointPairWeight
  rw [ite_eq_right h]

theorem disjointPairWeight_pair (t : Fin (n / 2)) :
    disjointPairWeight n (leftSite t) (rightSite t) = 1 := by
  unfold disjointPairWeight
  rw [ite_eq_left ((isPair_iff _ _).2 ⟨t, rfl, rfl⟩)]

theorem card_filter_pairs_le_supportCount (w' : Matrix (Fin n) (Fin n) ℝ) :
    ((univ : Finset (Fin (n / 2))).filter fun t => 0 < w' (leftSite t) (rightSite t)).card ≤
      supportCount w' := by
  unfold supportCount
  refine card_le_card_of_injOn (fun t => (leftSite t, rightSite t)) ?_ ?_
  · intro t ht
    have ht' := (mem_filter.1 (mem_coe.1 ht)).2
    exact mem_coe.2 (mem_filter.2 ⟨mem_univ _, leftSite_ne_rightSite t, ht'.ne'⟩)
  · intro t _ t' _ h
    have := Fin.mk.inj (Prod.mk.inj h).1
    exact Fin.ext (by omega)

theorem two_value_bounds_of_isSparsifier_pairs {M : TwoQubitMatrix} {ε : ℝ}
    {w' : Matrix (Fin n) (Fin n) ℝ} (hw' : IsSparsifier M ε (disjointPairWeight n) w')
    {u v : Fin 2 × Fin 2 → ℂ} {α β : ℝ} (hu : star u ⬝ᵥ u = 1) (hv : star v ⬝ᵥ v = 1)
    (hMu : star u ⬝ᵥ (M *ᵥ u) = α) (hMv : star v ⬝ᵥ (M *ᵥ v) = β) (b : Fin (n / 2) → ℝ)
    (hb : ∀ t, b t = α ∨ b t = β) :
    (1 - ε) * ∑ t, b t ≤ ∑ t, w' (leftSite t) (rightSite t) * b t ∧
      ∑ t, w' (leftSite t) (rightSite t) * b t ≤ (1 + ε) * ∑ t, b t := by
  set x : Fin (n / 2) → Fin 2 × Fin 2 → ℂ := fun t => if b t = β then v else u with hxdef
  have hx : ∀ t, star (x t) ⬝ᵥ x t = 1 := by
    intro t
    simp only [hxdef]
    split_ifs
    · exact hv
    · exact hu
  have hMx : ∀ t, star (x t) ⬝ᵥ (M *ᵥ x t) = (b t : ℂ) := by
    intro t
    simp only [hxdef]
    split_ifs with h
    · rw [hMv, h]
    · rw [hMu, (hb t).resolve_right h]
  obtain ⟨r, hr, hN⟩ := exists_real_dotProduct_pairBlockVector hx
  have hw1 : ∀ i j : Fin n, i ≠ j → ¬ ((i : ℕ) % 2 = 0 ∧ (j : ℕ) = i + 1) →
      disjointPairWeight n i j = 0 := fun i j _ h => disjointPairWeight_eq_zero i j h
  have hw2 : ∀ i j : Fin n, i ≠ j → ¬ ((i : ℕ) % 2 = 0 ∧ (j : ℕ) = i + 1) → w' i j = 0 :=
    fun i j hij h => hw'.2.1 i j hij (hw1 i j hij h)
  have h1 : star (pairBlockVector x) ⬝ᵥ
      (hamiltonian M (disjointPairWeight n) *ᵥ pairBlockVector x) =
        (((∑ t, b t) * r : ℝ) : ℂ) := by
    rw [dotProduct_mulVec_hamiltonian_pairBlockVector M hx hw1, hN]
    simp only [hMx, disjointPairWeight_pair, Complex.ofReal_mul, Complex.ofReal_sum,
      Complex.ofReal_one, one_mul]
  have h2 : star (pairBlockVector x) ⬝ᵥ (hamiltonian M w' *ᵥ pairBlockVector x) =
      (((∑ t, w' (leftSite t) (rightSite t) * b t) * r : ℝ) : ℂ) := by
    rw [dotProduct_mulVec_hamiltonian_pairBlockVector M hx hw2, hN]
    simp only [hMx, Complex.ofReal_mul, Complex.ofReal_sum]
  obtain ⟨h3, h4⟩ := sparsifier_bounds hw' _ h1 h2
  constructor
  · nlinarith
  · nlinarith

theorem le_supportCount_of_isSparsifier_pairs {M : TwoQubitMatrix} {ε : ℝ}
    {w' : Matrix (Fin n) (Fin n) ℝ} (hw' : IsSparsifier M ε (disjointPairWeight n) w')
    {u v : Fin 2 × Fin 2 → ℂ} {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) (hε : 0 ≤ ε)
    (hD : 0 ≤ (1 - ε) * β ^ 2 - (1 + ε) * α ^ 2)
    (hu : star u ⬝ᵥ u = 1) (hv : star v ⬝ᵥ v = 1)
    (hMu : star u ⬝ᵥ (M *ᵥ u) = α) (hMv : star v ⬝ᵥ (M *ᵥ v) = β) :
    ((1 - ε) * β ^ 2 - (1 + ε) * α ^ 2) * ((n / 2 : ℕ) : ℝ) ≤
      ((1 - ε) * β ^ 2 - (1 + ε) * α ^ 2 + 2 * ε * α * β) * supportCount w' := by
  have h := le_card_filter_pos_of_two_value_bounds (univ : Finset (Fin (n / 2))) hα hβ
    (fun t => w' (leftSite t) (rightSite t)) (fun t _ => hw'.1 _ _)
    (fun b hb => (two_value_bounds_of_isSparsifier_pairs hw' hu hv hMu hMv b hb).1)
    (fun b hb => (two_value_bounds_of_isSparsifier_pairs hw' hu hv hMu hMv b hb).2)
  rw [card_univ, Fintype.card_fin] at h
  have hE : 0 ≤ (1 - ε) * β ^ 2 - (1 + ε) * α ^ 2 + 2 * ε * α * β := by
    have := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hε) hα) hβ.le
    linarith
  refine h.trans (mul_le_mul_of_nonneg_left ?_ hE)
  exact_mod_cast card_filter_pairs_le_supportCount w'

theorem pos_of_isSparsifier_pairs_kernel {M : TwoQubitMatrix} {ε : ℝ} (hε1 : ε < 1)
    {w' : Matrix (Fin n) (Fin n) ℝ} (hw' : IsSparsifier M ε (disjointPairWeight n) w')
    {x y : Fin 2 × Fin 2 → ℂ} {β : ℝ} (hβ : 0 < β) (hx : star x ⬝ᵥ x = 1)
    (hy : star y ⬝ᵥ y = 1) (hMx : star x ⬝ᵥ (M *ᵥ x) = 0) (hMy : star y ⬝ᵥ (M *ᵥ y) = β)
    (t₀ : Fin (n / 2)) : 0 < w' (leftSite t₀) (rightSite t₀) := by
  set z : Fin (n / 2) → Fin 2 × Fin 2 → ℂ := fun t => if t = t₀ then y else x with hzdef
  have hz : ∀ t, star (z t) ⬝ᵥ z t = 1 := by
    intro t
    simp only [hzdef]
    split_ifs
    · exact hy
    · exact hx
  have hMz : ∀ t, star (z t) ⬝ᵥ (M *ᵥ z t) = ((if t = t₀ then β else 0 : ℝ) : ℂ) := by
    intro t
    simp only [hzdef]
    split_ifs
    · exact hMy
    · rw [hMx, Complex.ofReal_zero]
  obtain ⟨r, hr, hN⟩ := exists_real_dotProduct_pairBlockVector hz
  have hw1 : ∀ i j : Fin n, i ≠ j → ¬ ((i : ℕ) % 2 = 0 ∧ (j : ℕ) = i + 1) →
      disjointPairWeight n i j = 0 := fun i j _ h => disjointPairWeight_eq_zero i j h
  have hw2 : ∀ i j : Fin n, i ≠ j → ¬ ((i : ℕ) % 2 = 0 ∧ (j : ℕ) = i + 1) → w' i j = 0 :=
    fun i j hij h => hw'.2.1 i j hij (hw1 i j hij h)
  have e1 : ∀ f : Fin (n / 2) → ℝ, (∑ t, (f t : ℂ) * ((if t = t₀ then β else 0 : ℝ) : ℂ)) *
      (r : ℂ) = ((f t₀ * β * r : ℝ) : ℂ) := by
    intro f
    rw [sum_eq_single t₀ (fun t _ ht => by rw [ite_eq_right ht]; simp) (by simp), ite_eq_left rfl]
    push_cast
    ring
  have h1 : star (pairBlockVector z) ⬝ᵥ
      (hamiltonian M (disjointPairWeight n) *ᵥ pairBlockVector z) =
        (((1 : ℝ) * β * r : ℝ) : ℂ) := by
    rw [dotProduct_mulVec_hamiltonian_pairBlockVector M hz hw1, hN]
    simp only [hMz, disjointPairWeight_pair]
    exact e1 fun _ => 1
  have h2 : star (pairBlockVector z) ⬝ᵥ (hamiltonian M w' *ᵥ pairBlockVector z) =
      ((w' (leftSite t₀) (rightSite t₀) * β * r : ℝ) : ℂ) := by
    rw [dotProduct_mulVec_hamiltonian_pairBlockVector M hz hw2, hN]
    simp only [hMz]
    exact e1 fun t => w' (leftSite t) (rightSite t)
  have h3 := (sparsifier_bounds hw' _ h1 h2).1
  have hβr : 0 < β * r := mul_pos hβ hr
  by_contra h
  push Not at h
  nlinarith

theorem div_two_le_supportCount_of_isSparsifier_pairs {M : TwoQubitMatrix} {ε : ℝ}
    (hε1 : ε < 1) {w' : Matrix (Fin n) (Fin n) ℝ}
    (hw' : IsSparsifier M ε (disjointPairWeight n) w') {x y : Fin 2 × Fin 2 → ℂ} {β : ℝ}
    (hβ : 0 < β) (hx : star x ⬝ᵥ x = 1) (hy : star y ⬝ᵥ y = 1)
    (hMx : star x ⬝ᵥ (M *ᵥ x) = 0) (hMy : star y ⬝ᵥ (M *ᵥ y) = β) :
    n / 2 ≤ supportCount w' := by
  have h := card_filter_pairs_le_supportCount w'
  rw [filter_true_of_mem fun t _ =>
    pos_of_isSparsifier_pairs_kernel hε1 hw' hβ hx hy hMx hMy t, card_univ,
    Fintype.card_fin] at h
  exact h

theorem ceil_le_sparsificationNumber_posDef {M : TwoQubitMatrix} (hM : M.PosDef) {ε : ℝ}
    (hε : 0 ≤ ε) (hD : 0 < (1 - ε) * maxEigenvalue M ^ 2 - (1 + ε) * minEigenvalue M ^ 2) :
    ⌈((1 - ε) * maxEigenvalue M ^ 2 - (1 + ε) * minEigenvalue M ^ 2) /
        ((1 - ε) * maxEigenvalue M ^ 2 - (1 + ε) * minEigenvalue M ^ 2 +
          2 * ε * minEigenvalue M * maxEigenvalue M) * ((n / 2 : ℕ) : ℝ)⌉₊ ≤
      sparsificationNumber M n ε := by
  obtain ⟨u, hu, hMu⟩ := exists_unit_minEigenvalue hM.1
  obtain ⟨v, hv, hMv⟩ := exists_unit_maxEigenvalue hM.1
  have hα := (minEigenvalue_pos hM).le
  have hβ := (minEigenvalue_pos hM).trans_le (minEigenvalue_le_maxEigenvalue hM.1)
  refine le_sparsificationNumber hM.posSemidef hε (disjointPairWeight_nonneg n)
    fun w' hw' => ?_
  rw [Nat.ceil_le]
  have h := le_supportCount_of_isSparsifier_pairs hw' hα hβ hε hD.le hu hv hMu hMv
  have hlt : 0 < (1 - ε) * maxEigenvalue M ^ 2 - (1 + ε) * minEigenvalue M ^ 2 +
      2 * ε * minEigenvalue M * maxEigenvalue M := by
    have := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hε) hα) hβ.le
    linarith
  rw [div_mul_eq_mul_div, div_le_iff₀ hlt]
  linarith

theorem div_two_le_sparsificationNumber_singular {M : TwoQubitMatrix} (hM : M.PosSemidef)
    (hM0 : M ≠ 0) (hM' : ¬ M.PosDef) {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε < 1) :
    n / 2 ≤ sparsificationNumber M n ε := by
  obtain ⟨x, hx, hMx⟩ := exists_unit_minEigenvalue hM.1
  obtain ⟨y, hy, hMy⟩ := exists_unit_maxEigenvalue hM.1
  rw [minEigenvalue_eq_zero hM hM', Complex.ofReal_zero] at hMx
  refine le_sparsificationNumber hM hε (disjointPairWeight_nonneg n) fun w' hw' => ?_
  exact div_two_le_supportCount_of_isSparsifier_pairs hε1 hw' (maxEigenvalue_pos hM hM0) hx hy
    hMx hMy

end

end B0173
