module

public import B0172.Propeller.Optimality
public import B0172.Kernel.ExtraCells
public import B0172.Kernel.Structure
public import B0172.Kernel.Attainment
public import B0172.Kernel.Formula
public import B0172.Stability.Concentration
public import B0172.Propeller.FewCells
public import B0172.Propeller.Value

@[expose] public section

namespace B0172

open MeasureTheory ProbabilityTheory Set Real
open scoped RealInnerProductSpace

variable {n k : ℕ}

local notation "γ" => stdGaussian (EuclideanSpace ℝ (Fin n))

theorem kernelValue_eq_submatrix {m : ℕ} (B : Matrix (Fin k) (Fin k) ℝ) {τ : Fin m → Fin k}
    (hτ : Function.Injective τ) (A : Fin k → Set (EuclideanSpace ℝ (Fin n)))
    (h0 : ∀ i, i ∉ Set.range τ → moment (A i) = 0) :
    kernelValue B A = kernelValue (B.submatrix τ τ) (A ∘ τ) := by
  unfold kernelValue
  symm
  refine Fintype.sum_of_injective τ hτ _ _ (fun i hi ↦ ?_) fun p ↦ ?_
  · refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [h0 i hi, inner_zero_left, mul_zero]
  · refine Fintype.sum_of_injective τ hτ _ _ (fun j hj ↦ ?_) fun q ↦ rfl
    rw [h0 j hj, inner_zero_right, mul_zero]

theorem injective_vecCons_three {a b e : Fin k} (hab : a ≠ b) (hbe : b ≠ e) (hae : a ≠ e) :
    Function.Injective ![a, b, e] := by
  intro p q h
  fin_cases p <;> fin_cases q <;> simp_all

theorem near_maximal_of_maximal (hk : 3 ≤ k) (hn : 2 ≤ n) {B : Matrix (Fin k) (Fin k) ℝ}
    (hB : B.PosSemidef) {δ ε : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hε0 : 0 ≤ ε)
    (hεδ : ε ≤ δ ^ 2 / 64) (hε : ∀ i j, |B i j - if i = j then 1 else 0| ≤ ε)
    {A : Fin k → Set (EuclideanSpace ℝ (Fin n))} (hA : IsPartition A)
    (hmax : ∀ A' : Fin k → Set (EuclideanSpace ℝ (Fin n)), IsPartition A' →
      kernelValue B A' ≤ kernelValue B A) :
    9 / (8 * π) - δ ≤ ∑ l, ‖moment (A l)‖ ^ 2 := by
  have ho := (EuclideanSpace.basisFun (Fin n) ℝ).orthonormal
  have hu : ‖EuclideanSpace.basisFun (Fin n) ℝ ⟨0, by omega⟩‖ = 1 := ho.1 _
  have hv : ‖EuclideanSpace.basisFun (Fin n) ℝ ⟨1, by omega⟩‖ = 1 := ho.1 _
  have huv : ⟪EuclideanSpace.basisFun (Fin n) ℝ ⟨0, by omega⟩,
      EuclideanSpace.basisFun (Fin n) ℝ ⟨1, by omega⟩⟫ = 0 := ho.2 (by simp [Fin.ext_iff])
  obtain ⟨hP3, hF3⟩ := propeller_partition_value hu hv huv (Fin.castLEEmb hk)
  have ht0 : 0 < δ / 8 := by positivity
  have ht1 : δ / 8 < 1 := by linarith
  have h1 := abs_le.1 (abs_kernelValue_sub_le hA hB hε0 hε ht0 ht1)
  have h2 := abs_le.1 (abs_kernelValue_sub_le hP3 hB hε0 hε ht0 ht1)
  have h3 := hmax _ hP3
  have e1 : 2 * ε / (δ / 8) ≤ δ / 4 := by
    rw [div_le_iff₀ ht0]
    nlinarith
  have e2 : (1 + ε) * (δ / 8) ≤ δ / 4 := by
    have : ε ≤ 1 := by nlinarith
    nlinarith
  linarith [h1.1, h1.2, h2.1, h2.2]

theorem three_cells_of_maximal (hP : PropellerEquality) {δK : ℝ}
    (hδK : ∀ (n k : ℕ) (A : Fin k → Set (EuclideanSpace ℝ (Fin n))), IsPartition A →
      9 / (8 * π) - δK ≤ ∑ l, ‖moment (A l)‖ ^ 2 →
        ∃ a b e : Fin k, a ≠ b ∧ b ≠ e ∧ a ≠ e ∧
          9 / (8 * π) - ((1 / 2) ^ 74) ^ 5 ≤
            ‖moment (A a)‖ ^ 2 + ‖moment (A b)‖ ^ 2 + ‖moment (A e)‖ ^ 2 ∧
          27 / (256 * π ^ 2) - ((1 / 2) ^ 74) ^ 5 ≤
            ‖moment (A a)‖ ^ 2 * ‖moment (A b)‖ ^ 2 - ⟪moment (A a), moment (A b)⟫ ^ 2)
    {B : Matrix (Fin k) (Fin k) ℝ} (hB : B.PosSemidef) {ε : ℝ}
    (hε : ∀ i j, |B i j - if i = j then 1 else 0| ≤ ε) (hε24 : ε ≤ 1 / 24)
    {A : Fin k → Set (EuclideanSpace ℝ (Fin n))} (hA : IsPartition A)
    (hmax : ∀ A' : Fin k → Set (EuclideanSpace ℝ (Fin n)), IsPartition A' →
      kernelValue B A' ≤ kernelValue B A)
    (hF : 9 / (8 * π) - min (((1 / 2) ^ 74) ^ 5) δK ≤ ∑ l, ‖moment (A l)‖ ^ 2) :
    ∃ a b e : Fin k, a ≠ b ∧ b ≠ e ∧ a ≠ e ∧
      1 / 100 ≤ ‖moment (A a)‖ ^ 2 * ‖moment (A b)‖ ^ 2 - ⟪moment (A a), moment (A b)⟫ ^ 2 ∧
      ∀ m ∉ ({a, b, e} : Finset (Fin k)), γ (A m) = 0 := by
  have hm1 := min_le_left (((1 / 2 : ℝ) ^ 74) ^ 5) δK
  have hm2 := min_le_right (((1 / 2 : ℝ) ^ 74) ^ 5) δK
  obtain ⟨a, b, e, hab, hbe, hae, hS3, hD3⟩ := hδK n k A hA (by linarith)
  have hpi := pi_gt_three
  have hpi' := pi_lt_d2
  have hDc : 1 / 100 + ((1 / 2) ^ 74) ^ 5 ≤ 27 / (256 * π ^ 2) := by
    rw [le_div_iff₀ (by positivity)]
    have h1 : π ^ 2 ≤ 3.15 ^ 2 := pow_le_pow_left₀ pi_pos.le hpi'.le 2
    have h2 : (1 / 100 + ((1 / 2 : ℝ) ^ 74) ^ 5) ≤ 1 / 99 := by norm_num
    nlinarith
  have hD : 1 / 100 ≤ ‖moment (A a)‖ ^ 2 * ‖moment (A b)‖ ^ 2 -
      ⟪moment (A a), moment (A b)⟫ ^ 2 := by linarith
  have hC : ∀ (k' : ℕ) (B' : Fin k' → Set (EuclideanSpace ℝ (Fin n))),
      IsPartition B' → ∑ l, ‖moment (B' l)‖ ^ 2 ≤ 9 / (8 * π) :=
    fun k' B' hB' ↦ (hP n k' B' hB').1
  have hFC := hC k A hA
  have hT : ∑ l ∈ ({a, b, e} : Finset (Fin k)), ‖moment (A l)‖ ^ 2 =
      ‖moment (A a)‖ ^ 2 + ‖moment (A b)‖ ^ 2 + ‖moment (A e)‖ ^ 2 := by
    rw [Finset.sum_insert (by simp [hab, hae]), Finset.sum_pair hbe, add_assoc]
  have hσ : ‖moment (A a) + moment (A b) + moment (A e)‖ ^ 2 ≤ ((1 / 2) ^ 74) ^ 5 := by
    have h := norm_sum_compl_sq_le hA hC ({a, b, e} : Finset (Fin k))ᶜ
    rw [compl_compl, Finset.sum_insert (by simp [hab, hae]), Finset.sum_pair hbe, ← add_assoc,
      hT] at h
    linarith
  have hrest : ∑ l ∈ ({a, b, e} : Finset (Fin k))ᶜ, ‖moment (A l)‖ ^ 2 ≤ ((1 / 2) ^ 74) ^ 5 := by
    have h := Finset.sum_add_sum_compl ({a, b, e} : Finset (Fin k))
      fun l ↦ ‖moment (A l)‖ ^ 2
    rw [hT] at h
    linarith
  have hz1 : ∀ l, ‖moment (A l)‖ ≤ 1 := by
    intro l
    have h1 : ‖moment (A l)‖ ^ 2 ≤ ∑ m, ‖moment (A m)‖ ^ 2 :=
      Finset.single_le_sum (f := fun m ↦ ‖moment (A m)‖ ^ 2) (fun _ _ ↦ by positivity)
        (Finset.mem_univ l)
    have h2 := div_pi_le_one
    nlinarith [norm_nonneg (moment (A l))]
  have hD' : 0 < ‖moment (A a)‖ ^ 2 * ‖moment (A b)‖ ^ 2 -
      ⟪moment (A a), moment (A b)⟫ ^ 2 := by linarith
  have hτ : (0 : ℝ) < (1 / 2) ^ 36 := by positivity
  have h7 := sum_measureReal_compl_three_le hP hA (e := e) hD' hτ
  have hsqrt : (1 / 10 : ℝ) ≤ √(‖moment (A a)‖ ^ 2 * ‖moment (A b)‖ ^ 2 -
      ⟪moment (A a), moment (A b)⟫ ^ 2) := by
    have h : (1 / 10 : ℝ) = √(1 / 100) := by
      rw [show (1 / 100 : ℝ) = (1 / 10) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h]
    exact Real.sqrt_le_sqrt hD
  have t1 : 2 * (24 * (1 / 2) ^ 36) ^ 2 / (π * √(‖moment (A a)‖ ^ 2 * ‖moment (A b)‖ ^ 2 -
      ⟪moment (A a), moment (A b)⟫ ^ 2)) ≤ (1 / 2) ^ 60 := by
    have h5 : 3 * (1 / 10) ≤ π * √(‖moment (A a)‖ ^ 2 * ‖moment (A b)‖ ^ 2 -
        ⟪moment (A a), moment (A b)⟫ ^ 2) := mul_le_mul hpi.le hsqrt (by norm_num) pi_pos.le
    rw [div_le_iff₀ (by positivity)]
    have h6 := mul_le_mul_of_nonneg_left h5 (by positivity : (0 : ℝ) ≤ (1 / 2) ^ 60)
    have h8 : 2 * (24 * (1 / 2 : ℝ) ^ 36) ^ 2 ≤ (1 / 2) ^ 60 * (3 * (1 / 10)) := by norm_num
    linarith
  have t2 : 161280 * ‖moment (A a) + moment (A b) + moment (A e)‖ ^ 8 /
      (4 * (1 / 2) ^ 36) ^ 8 ≤ (1 / 2) ^ 60 := by
    have h1 : ‖moment (A a) + moment (A b) + moment (A e)‖ ^ 8 ≤ (((1 / 2) ^ 74) ^ 5) ^ 4 := by
      rw [show (8 : ℕ) = 2 * 4 from rfl, pow_mul]
      exact pow_le_pow_left₀ (by positivity) hσ 4
    rw [div_le_iff₀ (by positivity)]
    have h2 : 161280 * (((1 / 2 : ℝ) ^ 74) ^ 5) ^ 4 ≤ (1 / 2) ^ 60 * (4 * (1 / 2) ^ 36) ^ 8 := by
      norm_num
    linarith
  have t3 : ∑ l ∈ ({a, b, e} : Finset (Fin k))ᶜ, 161280 * ‖moment (A l)‖ ^ 8 /
      ((1 / 2) ^ 36) ^ 8 ≤ (1 / 2) ^ 60 := by
    have h1 : ∀ l ∈ ({a, b, e} : Finset (Fin k))ᶜ, 161280 * ‖moment (A l)‖ ^ 8 /
        ((1 / 2) ^ 36) ^ 8 ≤ 161280 / ((1 / 2) ^ 36) ^ 8 * ‖moment (A l)‖ ^ 2 := by
      intro l _
      have h8 : ‖moment (A l)‖ ^ 8 ≤ ‖moment (A l)‖ ^ 2 :=
        pow_le_pow_of_le_one (norm_nonneg _) (hz1 l) (by norm_num)
      rw [div_mul_eq_mul_div]
      exact (div_le_div_iff_of_pos_right (by positivity)).2
        (mul_le_mul_of_nonneg_left h8 (by norm_num))
    refine (Finset.sum_le_sum h1).trans ?_
    rw [← Finset.mul_sum]
    have h2 : 161280 / ((1 / 2 : ℝ) ^ 36) ^ 8 * ((1 / 2) ^ 74) ^ 5 ≤ (1 / 2) ^ 60 := by norm_num
    have h3 := mul_le_mul_of_nonneg_left hrest
      (by positivity : (0 : ℝ) ≤ 161280 / ((1 / 2) ^ 36) ^ 8)
    linarith
  have t4 : (9 / (8 * π) - ∑ l, ‖moment (A l)‖ ^ 2) / (2 * (1 / 2) ^ 36) ≤ (1 / 2) ^ 60 := by
    rw [div_le_iff₀ (by positivity)]
    have h2 : ((1 / 2 : ℝ) ^ 74) ^ 5 ≤ (1 / 2) ^ 60 * (2 * (1 / 2) ^ 36) := by norm_num
    linarith
  have hα : ∑ l ∈ ({a, b, e} : Finset (Fin k))ᶜ, (γ).real (A l) < (1 / 2) ^ 56 := by
    have h : (1 / 2 : ℝ) ^ 60 * 4 < (1 / 2) ^ 56 := by norm_num
    linarith
  have h0 := sum_measureReal_compl_three_eq_zero hB hε hε24 hA hmax hab hbe hae hD hα
  refine ⟨a, b, e, hab, hbe, hae, hD, fun m hm ↦ ?_⟩
  have hm0 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ measureReal_nonneg).1 h0 m
    (Finset.mem_compl.2 hm)
  exact (measureReal_eq_zero_iff).1 hm0
theorem threeLabelReduction_of (hP : PropellerEquality)
    (hC3 : Statements.ThreeLabelFormula) : Statements.ThreeLabelReduction := by
  obtain ⟨δK, hδK0, hδK⟩ := exists_three_cells_of_near_maximal hP
    (η := ((1 / 2) ^ 74) ^ 5) (by positivity)
  have hδ0 : 0 < min (((1 / 2 : ℝ) ^ 74) ^ 5) δK := lt_min (by positivity) hδK0
  have hδ1 : min (((1 / 2 : ℝ) ^ 74) ^ 5) δK ≤ 1 := (min_le_left _ _).trans (by norm_num)
  refine ⟨min (1 / 24) (min (((1 / 2 : ℝ) ^ 74) ^ 5) δK ^ 2 / 64),
    lt_min (by norm_num) (by positivity), (min_le_left _ _).trans (by norm_num), ?_, ?_⟩
  · intro k n B hk hn hB
    have : NeZero k := ⟨hk.ne'⟩
    exact ⟨exists_isMaximal_kernelValue hn hB,
      fun _ _ _ hA hε0 hε ht0 ht1 ↦ abs_kernelValue_sub_le hA hB hε0 hε ht0 ht1⟩
  intro k n B hk hn hB hε s tri Cmax
  have hε0 : 0 ≤ min (1 / 24 : ℝ) (min (((1 / 2 : ℝ) ^ 74) ^ 5) δK ^ 2 / 64) :=
    (abs_nonneg _).trans (hε ⟨0, by omega⟩ ⟨0, by omega⟩)
  have hε24 := min_le_left (1 / 24 : ℝ) (min (((1 / 2 : ℝ) ^ 74) ^ 5) δK ^ 2 / 64)
  have hεδ := min_le_right (1 / 24 : ℝ) (min (((1 / 2 : ℝ) ^ 74) ^ 5) δK ^ 2 / 64)
  have hε' : ∀ i j, |B i j - if i = j then 1 else 0| ≤ 1 / 24 := fun i j ↦ (hε i j).trans hε24
  have : NeZero k := ⟨by omega⟩
  obtain ⟨A₀, hA₀, hmax₀⟩ := exists_isMaximal_kernelValue (n := n) (by omega) hB
  have key : ∀ A : Fin k → Set (EuclideanSpace ℝ (Fin n)), IsPartition A →
      (∀ A' : Fin k → Set (EuclideanSpace ℝ (Fin n)), IsPartition A' →
        kernelValue B A' ≤ kernelValue B A) →
      ∃ a b e : Fin k, a ≠ b ∧ b ≠ e ∧ a ≠ e ∧
        1 / 100 ≤ ‖moment (A a)‖ ^ 2 * ‖moment (A b)‖ ^ 2 - ⟪moment (A a), moment (A b)⟫ ^ 2 ∧
        ∀ m ∉ ({a, b, e} : Finset (Fin k)), stdGaussian (EuclideanSpace ℝ (Fin n)) (A m) = 0 :=
    fun A hA hmax ↦ three_cells_of_maximal hP hδK hB hε' (le_refl _) hA hmax
      (near_maximal_of_maximal hk hn hB hδ0 hδ1 hε0 hεδ hε hA hmax)
  have htri : ∀ i j l : Fin k, i ≠ j → j ≠ l → i ≠ l →
      (∀ A3 : Fin 3 → Set (EuclideanSpace ℝ (Fin n)), IsPartition A3 →
        kernelValue (B.submatrix ![i, j, l] ![i, j, l]) A3 ≤ tri i j l) ∧
      ∃ A3 : Fin 3 → Set (EuclideanSpace ℝ (Fin n)), IsPartition A3 ∧
        kernelValue (B.submatrix ![i, j, l] ![i, j, l]) A3 = tri i j l := by
    intro i j l hij hjl hil
    have hτ := injective_vecCons_three hij hjl hil
    have hB' := hB.submatrix ![i, j, l]
    have hε3 : ∀ p q, |B.submatrix ![i, j, l] ![i, j, l] p q - if p = q then 1 else 0| ≤
        1 / 14 := by
      intro p q
      have h := hε' (![i, j, l] p) (![i, j, l] q)
      simp only [hτ.eq_iff] at h
      simp only [Matrix.submatrix_apply]
      linarith
    obtain ⟨h₁, h₂, h₃, r₁, r₂, r₃⟩ := formula_conditions_of_bounds _ (sqDist_bounds _ hε3)
    exact (hC3 n _ hn hB').2 ⟨h₁, h₂, h₃, r₁, r₂, r₃⟩
  have hbdd : BddAbove (Set.range fun p : {t : Fin k × Fin k × Fin k //
      t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ≠ t.1} ↦ tri p.1.1 p.1.2.1 p.1.2.2) :=
    (Set.finite_range _).bddAbove
  have hne : Nonempty {t : Fin k × Fin k × Fin k // t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ≠ t.1} :=
    ⟨⟨(⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩), by simp [Fin.ext_iff]⟩⟩
  have hle : ∀ A : Fin k → Set (EuclideanSpace ℝ (Fin n)), IsPartition A →
      (∀ A' : Fin k → Set (EuclideanSpace ℝ (Fin n)), IsPartition A' →
        kernelValue B A' ≤ kernelValue B A) → kernelValue B A ≤ Cmax := by
    intro A hA hmax
    obtain ⟨a, b, e, hab, hbe, hae, _, hnull⟩ := key A hA hmax
    have hτ := injective_vecCons_three hab hbe hae
    have hmem : ∀ i, i ∈ ({a, b, e} : Finset (Fin k)) → i ∈ Set.range ![a, b, e] := by
      intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
    have h0 : ∀ i, i ∉ Set.range ![a, b, e] → moment (A i) = 0 :=
      fun i hi ↦ moment_eq_zero_of_null (hnull i fun h ↦ hi (hmem i h))
    have hnull' : ∀ i, (∀ j, (⟨![a, b, e], hτ⟩ : Fin 3 ↪ Fin k) j ≠ i) →
        stdGaussian (EuclideanSpace ℝ (Fin n)) (A i) = 0 := by
      intro i hi
      refine hnull i fun h ↦ ?_
      obtain ⟨p, hp⟩ := hmem i h
      exact hi p hp
    have hpart := isPartition_comp hA ⟨![a, b, e], hτ⟩ hnull'
    rw [kernelValue_eq_submatrix B hτ A h0]
    exact ((htri a b e hab hbe hae).1 _ hpart).trans
      (le_ciSup hbdd ⟨(a, b, e), hab, hbe, Ne.symm hae⟩)
  have hge : Cmax ≤ kernelValue B A₀ := by
    refine ciSup_le fun p ↦ ?_
    obtain ⟨⟨i, j, l⟩, hij, hjl, hli⟩ := p
    show tri i j l ≤ kernelValue B A₀
    have hτ := injective_vecCons_three hij hjl (Ne.symm hli)
    obtain ⟨A3, hA3, hval⟩ := (htri i j l hij hjl (Ne.symm hli)).2
    have hext := isPartition_extend hA3 ⟨![i, j, l], hτ⟩
    have h0 : ∀ m, m ∉ Set.range ![i, j, l] →
        moment (Function.extend ![i, j, l] A3 (fun _ ↦ ∅) m) = 0 := by
      intro m hm
      rw [Function.extend_apply' _ _ _ fun ⟨p, hp⟩ ↦ hm ⟨p, hp⟩]
      simp [moment]
    have hcomp : (Function.extend ![i, j, l] A3 fun _ ↦ ∅) ∘ ![i, j, l] = A3 :=
      funext fun p ↦ hτ.extend_apply A3 _ p
    have h1 := kernelValue_eq_submatrix B hτ _ h0
    rw [hcomp, hval] at h1
    rw [← h1]
    exact hmax₀ _ hext
  refine ⟨fun A hA ↦ (hmax₀ A hA).trans (hle A₀ hA₀ hmax₀),
    ⟨A₀, hA₀, le_antisymm (hle A₀ hA₀ hmax₀) hge⟩, fun A hA hval ↦ ?_⟩
  have hmax : ∀ A' : Fin k → Set (EuclideanSpace ℝ (Fin n)), IsPartition A' →
      kernelValue B A' ≤ kernelValue B A := fun A' hA' ↦ by
    rw [hval]
    exact (hmax₀ A' hA').trans (hle A₀ hA₀ hmax₀)
  obtain ⟨a, b, e, hab, hbe, hae, hD, hnull⟩ := key A hA hmax
  exact kernel_structure hB hε' (le_refl _) hA hmax hab hbe hae hD hnull

end B0172
