module

public import B0156.Comparison.SquareRoot
public import B0156.Comparison.TranspositionEnergy
public import Mathlib.Tactic.FinCases

@[expose] public section

namespace B0156

open Matrix Equiv Finset
open scoped MatrixOrder ComplexOrder

section Frobenius

variable {m p : Type*} [Fintype m] [Fintype p]

lemma frobeniusSq_eq_euclideanNorm_sq (X : Matrix m p ℂ) :
    frobeniusSq X = euclideanNorm (fun q : m × p => X q.1 q.2) ^ 2 := by
  rw [euclideanNorm_sq, frobeniusSq, Fintype.sum_prod_type]

lemma sqrt_frobeniusSq (X : Matrix m p ℂ) :
    Real.sqrt (frobeniusSq X) = euclideanNorm (fun q : m × p => X q.1 q.2) := by
  rw [frobeniusSq_eq_euclideanNorm_sq, Real.sqrt_sq (euclideanNorm_nonneg _)]

lemma sqrt_frobeniusSq_add_le (X Y : Matrix m p ℂ) :
    Real.sqrt (frobeniusSq (X + Y)) ≤ Real.sqrt (frobeniusSq X) + Real.sqrt (frobeniusSq Y) := by
  rw [sqrt_frobeniusSq, sqrt_frobeniusSq, sqrt_frobeniusSq]
  exact euclideanNorm_add_le _ _

lemma frobeniusSq_mul_eq [DecidableEq m] {q : Type*} [Fintype q] {K : Matrix m m ℂ}
    {M : Matrix m p ℂ} {M' : Matrix m q ℂ} (h : M * Mᴴ = M' * M'ᴴ) :
    frobeniusSq (K * M) = frobeniusSq (K * M') := by
  rw [← frobeniusSq_conjTranspose (K * M), ← frobeniusSq_conjTranspose (K * M'),
    frobeniusSq_eq_re_trace, frobeniusSq_eq_re_trace, conjTranspose_conjTranspose,
    conjTranspose_conjTranspose, conjTranspose_mul, conjTranspose_mul]
  have e1 : K * M * (Mᴴ * Kᴴ) = K * (M * Mᴴ) * Kᴴ := by simp only [Matrix.mul_assoc]
  have e2 : K * M' * (M'ᴴ * Kᴴ) = K * (M' * M'ᴴ) * Kᴴ := by simp only [Matrix.mul_assoc]
  rw [e1, e2, h]

end Frobenius

variable {n : ℕ}

def slotConfig (x : Fin n) (A C : Config n) (b : Fin 2) : Config n :=
  A ∪ C ∪ (if b = 1 then {x} else ∅)

lemma mem_slotConfig {x y : Fin n} {A C : Config n} {b : Fin 2} :
    y ∈ slotConfig x A C b ↔ y ∈ A ∨ y ∈ C ∨ (b = 1 ∧ y = x) := by
  unfold slotConfig
  by_cases hb : b = 1
  · rw [ite_eq_left hb, mem_union, mem_union, mem_singleton]
    tauto
  · rw [ite_eq_right hb, mem_union, mem_union]
    simp only [notMem_empty]
    tauto

lemma sum_slotConfig {S : Finset (Fin n)} {x : Fin n} (hx : x ∉ S) (G : Config n → ℝ) :
    ∑ r : Config n × Fin 2, ∑ C : Config n,
      (if r.1 ⊆ S ∧ Disjoint C (insert x S) then G (slotConfig x r.1 C r.2) else 0) =
      ∑ U, G U := by
  rw [← Fintype.sum_prod_type' (fun (r : Config n × Fin 2) (C : Config n) =>
    if r.1 ⊆ S ∧ Disjoint C (insert x S) then G (slotConfig x r.1 C r.2) else 0)]
  rw [← Finset.sum_filter]
  refine Finset.sum_nbij' (fun q => slotConfig x q.1.1 q.2 q.1.2)
    (fun U => ((U ∩ S, if x ∈ U then 1 else 0), U \ insert x S)) (fun _ _ => mem_univ _)
    (fun U _ => ?_) (fun q hq => ?_) (fun U _ => ?_) (fun _ _ => rfl)
  · rw [mem_filter]
    exact ⟨mem_univ _, inter_subset_right, sdiff_disjoint⟩
  · obtain ⟨⟨A, b⟩, C⟩ := q
    rw [mem_filter] at hq
    obtain ⟨-, hA, hC⟩ := hq
    have hxA : x ∉ A := fun h => hx (hA h)
    have hxC : x ∉ C := fun h => Finset.disjoint_left.mp hC h (mem_insert_self x S)
    have hSC : ∀ y ∈ C, y ∉ S := fun y hy h =>
      Finset.disjoint_left.mp hC hy (mem_insert_of_mem h)
    refine Prod.ext (Prod.ext ?_ ?_) ?_
    · ext y
      rw [mem_inter, mem_slotConfig]
      constructor
      · rintro ⟨h | h | ⟨_, rfl⟩, hy⟩
        · exact h
        · exact absurd hy (hSC y h)
        · exact absurd hy hx
      · intro h
        exact ⟨Or.inl h, hA h⟩
    · fin_cases b <;> simp [mem_slotConfig, hxA, hxC]
    · ext y
      rw [mem_sdiff, mem_slotConfig, mem_insert]
      constructor
      · rintro ⟨h | h | ⟨_, rfl⟩, hy⟩
        · exact absurd (Or.inr (hA h)) hy
        · exact h
        · exact absurd (Or.inl rfl) hy
      · intro h
        refine ⟨Or.inr (Or.inl h), ?_⟩
        rintro (rfl | h')
        · exact hxC h
        · exact hSC y h h'
  · ext y
    rw [mem_slotConfig, mem_inter, mem_sdiff, mem_insert]
    by_cases hy : y = x
    · rw [hy]
      by_cases h : x ∈ U <;> simp [h, hx]
    · by_cases h : y ∈ S <;> simp [hy, h]

lemma mem_swap_finsetCongr_iff {x z : Fin n} (U : Config n) (y : Fin n) :
    y ∈ (swap x z).finsetCongr U ↔ swap x z y ∈ U := by
  rw [mem_finsetCongr, swap_inv]

section Coefficients

variable (ψ : Config n → ℂ) (S : Finset (Fin n))

noncomputable def coefficientMatrix (x : Fin n) : Matrix (Config n × Fin 2) (Config n) ℂ :=
  Matrix.of fun r C => if r.1 ⊆ S ∧ Disjoint C (insert x S) then ψ (slotConfig x r.1 C r.2) else 0

noncomputable def reducedDensitySqrt (x : Fin n) :
    Matrix (Config n × Fin 2) (Config n × Fin 2) ℂ :=
  hermitianFunction (posSemidef_self_mul_conjTranspose (coefficientMatrix ψ S x)).1 Real.sqrt

lemma reducedDensitySqrt_mul_conjTranspose (x : Fin n) :
    reducedDensitySqrt ψ S x * (reducedDensitySqrt ψ S x)ᴴ =
      coefficientMatrix ψ S x * (coefficientMatrix ψ S x)ᴴ := by
  have hH := isHermitian_hermitianFunction
    (posSemidef_self_mul_conjTranspose (coefficientMatrix ψ S x)).1 Real.sqrt
  unfold reducedDensitySqrt
  rw [hH.eq]
  exact hermitianFunction_sqrt_mul_self (posSemidef_self_mul_conjTranspose _)

end Coefficients

section SlotSwap

def slotSwap (z : Fin n) (r : Config n × Fin 2) : Config n × Fin 2 :=
  (if r.2 = 1 then insert z r.1 else r.1.erase z, if z ∈ r.1 then 1 else 0)

lemma slotSwap_slotSwap (z : Fin n) (r : Config n × Fin 2) : slotSwap z (slotSwap z r) = r := by
  obtain ⟨A, b⟩ := r
  unfold slotSwap
  fin_cases b <;> by_cases hz : z ∈ A <;> simp [hz]

def slotSwapEquiv (z : Fin n) : Perm (Config n × Fin 2) :=
  Function.Involutive.toPerm (slotSwap z) (slotSwap_slotSwap z)

noncomputable def slotSwapMatrix (z : Fin n) : Matrix (Config n × Fin 2) (Config n × Fin 2) ℂ :=
  Matrix.of fun r r' => (if r' = r then 1 else 0) - if r' = slotSwap z r then 1 else 0

lemma slotSwapMatrix_mul_apply {β : Type*} [Fintype β] (z : Fin n)
    (M : Matrix (Config n × Fin 2) β ℂ) (r : Config n × Fin 2) (c : β) :
    (slotSwapMatrix z * M) r c = M r c - M (slotSwap z r) c := by
  simp only [slotSwapMatrix, Matrix.mul_apply, of_apply, sub_mul, sum_sub_distrib, ite_mul, one_mul,
    zero_mul, sum_ite_eq', mem_univ, ↓reduceIte]

lemma frobeniusSq_slotSwapMatrix_mul_le {β : Type*} [Fintype β] (z : Fin n)
    (M : Matrix (Config n × Fin 2) β ℂ) :
    frobeniusSq (slotSwapMatrix z * M) ≤ 4 * frobeniusSq M := by
  unfold frobeniusSq
  simp only [slotSwapMatrix_mul_apply]
  have h1 : ∀ r c, Complex.normSq (M r c - M (slotSwap z r) c) ≤
      2 * Complex.normSq (M r c) + 2 * Complex.normSq (M (slotSwap z r) c) := by
    intro r c
    rw [Complex.normSq_sub]
    have h := Complex.normSq_nonneg (M r c + M (slotSwap z r) c)
    rw [Complex.normSq_add] at h
    linarith
  have h2 : ∑ r, ∑ c, Complex.normSq (M (slotSwap z r) c) = ∑ r, ∑ c, Complex.normSq (M r c) :=
    Equiv.sum_comp (slotSwapEquiv z) (fun r => ∑ c, Complex.normSq (M r c))
  calc ∑ r, ∑ c, Complex.normSq (M r c - M (slotSwap z r) c) ≤
        ∑ r, ∑ c, (2 * Complex.normSq (M r c) + 2 * Complex.normSq (M (slotSwap z r) c)) :=
          sum_le_sum fun r _ => sum_le_sum fun c _ => h1 r c
    _ = 2 * ∑ r, ∑ c, Complex.normSq (M r c) +
          2 * ∑ r, ∑ c, Complex.normSq (M (slotSwap z r) c) := by
          simp only [sum_add_distrib, mul_sum]
    _ = 4 * ∑ r, ∑ c, Complex.normSq (M r c) := by
          rw [h2]
          ring

lemma slotConfig_slotSwap {S : Finset (Fin n)} {x z : Fin n} (hx : x ∉ S) (hz : z ∈ S)
    {A C : Config n} (hA : A ⊆ S) (hC : Disjoint C (insert x S)) (b : Fin 2) :
    slotConfig x (slotSwap z (A, b)).1 C (slotSwap z (A, b)).2 =
      (swap x z).finsetCongr (slotConfig x A C b) := by
  have hxz : x ≠ z := fun h => hx (h ▸ hz)
  have hzC : z ∉ C := fun h => Finset.disjoint_left.mp hC h (mem_insert_of_mem hz)
  have hxA : x ∉ A := fun h => hx (hA h)
  have hxC : x ∉ C := fun h => Finset.disjoint_left.mp hC h (mem_insert_self x S)
  ext y
  rw [mem_swap_finsetCongr_iff, mem_slotConfig, mem_slotConfig]
  unfold slotSwap
  dsimp only
  by_cases hyx : y = x
  · rw [hyx, swap_apply_left]
    by_cases hzA : z ∈ A <;> fin_cases b <;> simp [hzA, hzC, hxz, hxz.symm, hxA, hxC]
  by_cases hyz : y = z
  · rw [hyz, swap_apply_right]
    fin_cases b <;> simp [hxA, hxC, hzC, hxz.symm]
  rw [swap_apply_of_ne_of_ne hyx hyz]
  fin_cases b <;> simp [hyx, hyz]

end SlotSwap

section Inequalities

variable (ψ : Config n → ℂ) {S : Finset (Fin n)}

lemma frobeniusSq_slotSwapMatrix_mul_coefficientMatrix {x z : Fin n} (hx : x ∉ S) (hz : z ∈ S) :
    frobeniusSq (slotSwapMatrix z * coefficientMatrix ψ S x) = 2 * transpositionEnergy ψ x z := by
  rw [transpositionEnergy_eq, euclideanNorm_sq]
  have e : ∀ (r : Config n × Fin 2) (C : Config n),
      Complex.normSq ((slotSwapMatrix z * coefficientMatrix ψ S x) r C) =
        if r.1 ⊆ S ∧ Disjoint C (insert x S) then
          Complex.normSq (swapDifference ψ x z (slotConfig x r.1 C r.2)) else 0 := by
    rintro ⟨A, b⟩ C
    rw [slotSwapMatrix_mul_apply]
    simp only [coefficientMatrix, of_apply]
    have hS : (slotSwap z (A, b)).1 ⊆ S ↔ A ⊆ S := by
      unfold slotSwap
      constructor
      · intro h y hy
        by_cases hyz : y = z
        · rw [hyz]
          exact hz
        · fin_cases b
          · exact h (mem_erase.mpr ⟨hyz, hy⟩)
          · exact h (mem_insert_of_mem hy)
      · intro h y hy
        fin_cases b
        · exact h (mem_of_mem_erase hy)
        · rcases mem_insert.mp hy with rfl | hy'
          · exact hz
          · exact h hy'
    by_cases hv : A ⊆ S ∧ Disjoint C (insert x S)
    · have hv' : (slotSwap z (A, b)).1 ⊆ S ∧ Disjoint C (insert x S) := ⟨hS.mpr hv.1, hv.2⟩
      rw [ite_eq_left hv, ite_eq_left hv, ite_eq_left hv', slotConfig_slotSwap hx hz hv.1 hv.2 b]
      rfl
    · rw [ite_eq_right hv, ite_eq_right hv]
      have hv' : ¬ ((slotSwap z (A, b)).1 ⊆ S ∧ Disjoint C (insert x S)) := fun h =>
        hv ⟨hS.mp h.1, h.2⟩
      rw [ite_eq_right hv', sub_zero, Complex.normSq_zero]
  unfold frobeniusSq
  simp only [e]
  rw [sum_slotConfig hx (fun U => Complex.normSq (swapDifference ψ x z U))]
  ring

lemma sqrt_two_mul_transpositionDistance {x z : Fin n} (hx : x ∉ S) (hz : z ∈ S) :
    Real.sqrt (frobeniusSq (slotSwapMatrix z * reducedDensitySqrt ψ S x)) =
      Real.sqrt 2 * transpositionDistance ψ x z := by
  rw [frobeniusSq_mul_eq (reducedDensitySqrt_mul_conjTranspose ψ S x),
    frobeniusSq_slotSwapMatrix_mul_coefficientMatrix ψ hx hz, transpositionDistance,
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]

theorem sq_sub_transpositionDistance_le {x y z : Fin n} (hx : x ∉ S) (hy : y ∉ S) (hz : z ∈ S) :
    (transpositionDistance ψ x z - transpositionDistance ψ y z) ^ 2 ≤
      2 * frobeniusSq (reducedDensitySqrt ψ S x - reducedDensitySqrt ψ S y) := by
  set D := reducedDensitySqrt ψ S x - reducedDensitySqrt ψ S y with hD
  have hK : Real.sqrt (frobeniusSq (slotSwapMatrix z * D)) ≤ 2 * Real.sqrt (frobeniusSq D) := by
    have h := Real.sqrt_le_sqrt (frobeniusSq_slotSwapMatrix_mul_le z D)
    rwa [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      at h
  have h1 := sqrt_frobeniusSq_add_le (slotSwapMatrix z * reducedDensitySqrt ψ S y)
    (slotSwapMatrix z * D)
  have h2 := sqrt_frobeniusSq_add_le (slotSwapMatrix z * reducedDensitySqrt ψ S x)
    (slotSwapMatrix z * -D)
  have hneg : frobeniusSq (slotSwapMatrix z * -D) = frobeniusSq (slotSwapMatrix z * D) := by
    rw [Matrix.mul_neg]
    simp only [frobeniusSq, Matrix.neg_apply, Complex.normSq_neg]
  rw [← Matrix.mul_add, show reducedDensitySqrt ψ S y + D = reducedDensitySqrt ψ S x by
    rw [hD]; abel] at h1
  rw [← Matrix.mul_add, show reducedDensitySqrt ψ S x + -D = reducedDensitySqrt ψ S y by
    rw [hD]; abel, hneg] at h2
  rw [sqrt_two_mul_transpositionDistance ψ hx hz] at h1 h2
  rw [sqrt_two_mul_transpositionDistance ψ hy hz] at h1 h2
  have hs : 0 < Real.sqrt 2 := by positivity
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have habs : Real.sqrt 2 * |transpositionDistance ψ x z - transpositionDistance ψ y z| ≤
      2 * Real.sqrt (frobeniusSq D) := by
    rw [← abs_of_pos hs, ← abs_mul, abs_le]
    constructor <;> nlinarith
  have hF := Real.sq_sqrt (frobeniusSq_nonneg D)
  have hsq : (Real.sqrt 2 * |transpositionDistance ψ x z - transpositionDistance ψ y z|) ^ 2 ≤
      (2 * Real.sqrt (frobeniusSq D)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) habs 2
  rw [mul_pow, mul_pow, hs2, sq_abs, hF] at hsq
  nlinarith

end Inequalities

section Transposed

variable (ψ : Config n → ℂ) (S : Finset (Fin n))

noncomputable def swappedCoefficientMatrix (x y : Fin n) :
    Matrix (Config n × Fin 2) (Config n) ℂ :=
  Matrix.of fun r C => if r.1 ⊆ S ∧ Disjoint C (insert x S) then
    ψ ((swap x y).finsetCongr (slotConfig x r.1 C r.2)) else 0

variable {ψ S}

lemma slotConfig_swap {x y : Fin n} (hx : x ∉ S) (hy : y ∉ S) {A : Config n} (hA : A ⊆ S)
    (C : Config n) (b : Fin 2) :
    (swap x y).finsetCongr (slotConfig x A C b) =
      slotConfig y A ((swap x y).finsetCongr C) b := by
  ext t
  rw [mem_swap_finsetCongr_iff, mem_slotConfig, mem_slotConfig, mem_swap_finsetCongr_iff]
  by_cases htx : t = x
  · rw [htx, swap_apply_left]
    have hyA : y ∉ A := fun h => hy (hA h)
    have hxA : x ∉ A := fun h => hx (hA h)
    by_cases hxy : x = y
    · subst hxy
      simp
    · simp [hyA, hxA, hxy, Ne.symm hxy]
  by_cases hty : t = y
  · rw [hty, swap_apply_right]
    have hyA : y ∉ A := fun h => hy (hA h)
    have hxA : x ∉ A := fun h => hx (hA h)
    simp [hyA, hxA]
  have htA : t ∈ A ↔ swap x y t ∈ A := by rw [swap_apply_of_ne_of_ne htx hty]
  rw [swap_apply_of_ne_of_ne htx hty]
  simp [htx, hty]

lemma disjoint_swap_iff {x y : Fin n} (hx : x ∉ S) (hy : y ∉ S) (C : Config n) :
    Disjoint ((swap x y).finsetCongr C) (insert y S) ↔ Disjoint C (insert x S) := by
  rw [Finset.disjoint_left, Finset.disjoint_left]
  constructor
  · intro h t ht hts
    apply h (a := swap x y t)
    · rw [mem_swap_finsetCongr_iff, swap_apply_self]
      exact ht
    · rcases mem_insert.mp hts with rfl | hts'
      · rw [swap_apply_left]
        exact mem_insert_self _ _
      · have htx : t ≠ x := fun h => hx (h ▸ hts')
        have hty : t ≠ y := fun h => hy (h ▸ hts')
        rw [swap_apply_of_ne_of_ne htx hty]
        exact mem_insert_of_mem hts'
  · intro h t ht hts
    rw [mem_swap_finsetCongr_iff] at ht
    apply h ht
    rcases mem_insert.mp hts with rfl | hts'
    · rw [swap_apply_right]
      exact mem_insert_self _ _
    · have htx : t ≠ x := fun h => hx (h ▸ hts')
      have hty : t ≠ y := fun h => hy (h ▸ hts')
      rw [swap_apply_of_ne_of_ne htx hty]
      exact mem_insert_of_mem hts'

lemma swappedCoefficientMatrix_mul_conjTranspose {x y : Fin n} (hx : x ∉ S) (hy : y ∉ S) :
    swappedCoefficientMatrix ψ S x y * (swappedCoefficientMatrix ψ S x y)ᴴ =
      coefficientMatrix ψ S y * (coefficientMatrix ψ S y)ᴴ := by
  ext r r'
  simp only [Matrix.mul_apply, conjTranspose_apply, swappedCoefficientMatrix, coefficientMatrix,
    of_apply]
  rw [← Equiv.sum_comp (swap x y).finsetCongr]
  refine sum_congr rfl fun C _ => ?_
  have hCC : (swap x y).finsetCongr ((swap x y).finsetCongr C) = C := by
    rw [← finsetCongr_mul, swap_mul_self, finsetCongr_one]
  have hd := disjoint_swap_iff hx hy ((swap x y).finsetCongr C)
  rw [hCC] at hd
  by_cases hr : r.1 ⊆ S
  · by_cases hr' : r'.1 ⊆ S
    · rw [slotConfig_swap hx hy hr, slotConfig_swap hx hy hr', hCC]
      simp only [← hd]
    · simp only [hr', false_and, ↓reduceIte, star_zero, mul_zero]
  · simp only [hr, false_and, ↓reduceIte, zero_mul]

lemma frobeniusSq_coefficientMatrix_sub_swapped {x y : Fin n} (hx : x ∉ S) :
    frobeniusSq (coefficientMatrix ψ S x - swappedCoefficientMatrix ψ S x y) =
      2 * transpositionEnergy ψ x y := by
  rw [transpositionEnergy_eq, euclideanNorm_sq]
  have e : ∀ (r : Config n × Fin 2) (C : Config n),
      Complex.normSq ((coefficientMatrix ψ S x - swappedCoefficientMatrix ψ S x y) r C) =
        if r.1 ⊆ S ∧ Disjoint C (insert x S) then
          Complex.normSq (swapDifference ψ x y (slotConfig x r.1 C r.2)) else 0 := by
    intro r C
    simp only [Matrix.sub_apply, coefficientMatrix, swappedCoefficientMatrix, of_apply]
    split_ifs
    · rfl
    · rw [sub_zero, Complex.normSq_zero]
  unfold frobeniusSq
  simp only [e]
  rw [sum_slotConfig hx (fun U => Complex.normSq (swapDifference ψ x y U))]
  ring

lemma hermitianFunction_congr {ι : Type*} [Fintype ι] [DecidableEq ι] {A B : Matrix ι ι ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (h : A = B) (f : ℝ → ℝ) :
    hermitianFunction hA f = hermitianFunction hB f := by
  subst h
  rfl

theorem frobeniusSq_reducedDensitySqrt_sub_le {x y : Fin n} (hx : x ∉ S) (hy : y ∉ S) :
    frobeniusSq (reducedDensitySqrt ψ S x - reducedDensitySqrt ψ S y) ≤
      4 * transpositionEnergy ψ x y := by
  have h := frobeniusSq_sqrt_sub_le (coefficientMatrix ψ S x) (swappedCoefficientMatrix ψ S x y)
  rw [frobeniusSq_coefficientMatrix_sub_swapped hx,
    hermitianFunction_congr _ (posSemidef_self_mul_conjTranspose (coefficientMatrix ψ S y)).1
      (swappedCoefficientMatrix_mul_conjTranspose hx hy)] at h
  unfold reducedDensitySqrt
  linarith

end Transposed

end B0156
