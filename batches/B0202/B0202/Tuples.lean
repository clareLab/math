module

public import B0202.SingleTuple

@[expose] public section

namespace B0202

noncomputable section

open B0191 Statements Filter Topology Matrix
open scoped InnerProductSpace ComplexOrder

section Signs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (A : Module.End ℂ E)

theorem re_inner_le_norm' (a b : E) : (⟪a, b⟫_ℂ).re ≤ ‖a‖ * ‖b‖ := by
  have h := re_inner_le_norm (𝕜 := ℂ) a b
  simpa using h

theorem re_inner_parallelogram (a b : E) :
    (⟪a + b, A (a + b)⟫_ℂ).re + (⟪a - b, A (a - b)⟫_ℂ).re =
      2 * (⟪a, A a⟫_ℂ).re + 2 * (⟪b, A b⟫_ℂ).re := by
  simp only [map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
    Complex.add_re, Complex.sub_re]
  ring

theorem exists_signs {ι : Type*} (s : Finset ι) (x : ι → E) :
    ∃ σ : ι → ℂ, (∀ i, σ i = 1 ∨ σ i = -1) ∧
      ∑ i ∈ s, (⟪x i, A (x i)⟫_ℂ).re ≤
        (⟪∑ i ∈ s, σ i • x i, A (∑ i ∈ s, σ i • x i)⟫_ℂ).re := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 1, fun _ => Or.inl rfl, by simp⟩
  | @insert k s hk ih =>
    obtain ⟨σ, hσ, hle⟩ := ih
    set a := ∑ i ∈ s, σ i • x i
    have hpar := re_inner_parallelogram A a (x k)
    have hs (c : ℂ) : ∑ i ∈ insert k s, Function.update σ k c i • x i = c • x k + a := by
      rw [Finset.sum_insert hk, Function.update_self]
      congr 1
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Function.update_of_ne (ne_of_mem_of_not_mem hi hk)]
    have hσ' (c : ℂ) (hc : c = 1 ∨ c = -1) (i : ι) :
        Function.update σ k c i = 1 ∨ Function.update σ k c i = -1 := by
      by_cases hi : i = k
      · rw [hi, Function.update_self]
        exact hc
      · rw [Function.update_of_ne hi]
        exact hσ i
    rw [Finset.sum_insert hk]
    by_cases hc : (⟪a, A a⟫_ℂ).re + (⟪x k, A (x k)⟫_ℂ).re ≤ (⟪a + x k, A (a + x k)⟫_ℂ).re
    · refine ⟨Function.update σ k 1, hσ' 1 (Or.inl rfl), ?_⟩
      rw [hs, one_smul, add_comm (x k)]
      linarith
    · refine ⟨Function.update σ k (-1), hσ' (-1) (Or.inr rfl), ?_⟩
      rw [hs, neg_one_smul, neg_add_eq_sub]
      linarith

end Signs

variable {d : ℕ}

theorem isContraction_signed_sum {ι : Type} [Fintype ι] {p : ι → ComplexMatrix d}
    (hp : IsOrthogonalFamily p) {σ : ι → ℂ} (hσ : ∀ i, σ i = 1 ∨ σ i = -1) :
    Spectral.IsContraction (∑ i, σ i • p i) := by
  have hs (i : ι) : star (σ i) = σ i := by
    rcases hσ i with h | h <;> rw [h] <;> simp
  have hss (i : ι) : σ i * σ i = 1 := by
    rcases hσ i with h | h <;> rw [h] <;> norm_num
  have hX : (∑ i, σ i • p i)ᴴ = ∑ i, σ i • p i := by
    rw [← star_eq_conjTranspose, star_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [star_smul, hs, hp.1]
  have hXX : (∑ i, σ i • p i)ᴴ * (∑ i, σ i • p i) = ∑ i, p i := by
    rw [hX, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i (fun j _ hji => by rw [smul_mul_smul_comm, hp.2.2 i j hji.symm,
      smul_zero]) (by simp), smul_mul_smul_comm, hss, one_smul, hp.2.1 i]
  refine Spectral.isContraction_of_isIdempotentElem ?_ ?_
  · rw [hXX, ← star_eq_conjTranspose]
    exact hp.sum_star
  · rw [hXX]
    exact hp.sum_idempotent

theorem matrixVector_sq_le_one_of_isContraction (hd : 0 < d) {X : ComplexMatrix d}
    (hX : Spectral.IsContraction X) : ‖matrixVector X‖ ≤ 1 := by
  have h := hX.hilbertSchmidtSq_mul_le (1 : ComplexMatrix d)
  rw [mul_one] at h
  have h1 := matrixVector_unitary_norm hd 1
  have h2 : ‖matrixVector X‖ ^ 2 ≤
      ‖matrixVector ((1 : UnitaryMatrix d) : ComplexMatrix d)‖ ^ 2 := by
    rw [matrixVector_sq_eq, matrixVector_sq_eq]
    exact div_le_div_of_nonneg_right h (Nat.cast_nonneg _)
  rw [h1, one_pow] at h2
  nlinarith [norm_nonneg (matrixVector X)]

theorem norm_conjugationEquiv_sub (U : UnitaryMatrix d) (X : ComplexMatrix d) :
    ‖conjugationEquiv U (matrixVector X) - matrixVector X‖ =
      ‖matrixVector (U.val * X - X * U.val)‖ := by
  have e : U.val * X * (U⁻¹).val - X = (U.val * X - X * U.val) * (U⁻¹).val := by
    rw [sub_mul, mul_assoc X, unitary_mul_inv, mul_one]
  rw [conjugationEquiv_apply, ← matrixVector_sub, e, matrixVector_mul_right_norm]

variable {ι : Type} [Fintype ι] [Nonempty ι] (u : ι → UnitaryMatrix d) (κ : ℝ) (m : ℕ)

def quadraticDefect : Module.End ℂ (MatrixSpace d) :=
  (1 - lazyAverage (fun j => conjugationEquiv (u j)) ^ m) -
    ((κ⁻¹ : ℝ) : ℂ) • (1 - lazyAverage (fun j => conjugationEquiv (u j)))

theorem re_inner_quadraticDefect (X : ComplexMatrix d) :
    (⟪matrixVector X, quadraticDefect u κ m (matrixVector X)⟫_ℂ).re =
      (⟪matrixVector X, matrixVector X -
        matrixVector ((matrixLazyAverage u ^ m) X)⟫_ℂ).re -
      κ⁻¹ * Spectral.commutatorEnergy (fun j => (u j).val) X := by
  rw [commutatorEnergy_eq_lazyEnergy, ← re_inner_sub_lazyAverage,
    matrixVector_matrixLazyAverage_pow]
  simp only [quadraticDefect, LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self,
    inner_sub_right, inner_smul_right, Complex.sub_re, Complex.re_ofReal_mul]

theorem re_inner_quadraticDefect_le (hd : 0 < d) {X : ComplexMatrix d}
    (hX : Spectral.IsContraction X) (C : ComplexMatrix d) :
    (⟪matrixVector X, quadraticDefect u κ m (matrixVector X)⟫_ℂ).re ≤
      ‖matrixVector (X - C)‖ ^ 2 - κ⁻¹ * Spectral.commutatorEnergy (fun j => (u j).val) X +
        (2 + ‖matrixVector C‖) * (m * ((2 * Fintype.card ι : ℝ)⁻¹ *
          ∑ j, ‖matrixVector ((u j).val * C - C * (u j).val)‖)) := by
  set T := lazyAverage (fun j => conjugationEquiv (u j))
  set x := matrixVector X
  set y := matrixVector C
  have hx : ‖x‖ ≤ 1 := matrixVector_sq_le_one_of_isContraction hd hX
  have hT : ∀ a b, ⟪a, T b⟫_ℂ = ⟪T a, b⟫_ℂ := inner_lazyAverage _
  have hTp : ∀ a, 0 ≤ (⟪a, T a⟫_ℂ).re := re_inner_lazyAverage_nonneg _
  have hTn : ∀ a, ‖T a‖ ≤ ‖a‖ := norm_lazyAverage_le _
  rw [re_inner_quadraticDefect, matrixVector_matrixLazyAverage_pow, matrixVector_sub]
  change (⟪x, x - (T ^ m) x⟫_ℂ).re - _ ≤ ‖x - y‖ ^ 2 - _ + _
  set w := x - y with hwdef
  have hab : x - (T ^ m) x = (w - (T ^ m) w) + (y - (T ^ m) y) := by
    rw [hwdef, map_sub]
    abel
  have hy : ⟪y, x - (T ^ m) x⟫_ℂ = ⟪y - (T ^ m) y, x⟫_ℂ := by
    rw [inner_sub_right, inner_sub_left, inner_pow_apply T hT]
  have hsplit : ⟪x, x - (T ^ m) x⟫_ℂ = ⟪w, w - (T ^ m) w⟫_ℂ + ⟪w, y - (T ^ m) y⟫_ℂ +
      ⟪y - (T ^ m) y, x⟫_ℂ := by
    have hx' : ⟪x, x - (T ^ m) x⟫_ℂ = ⟪w, x - (T ^ m) x⟫_ℂ + ⟪y, x - (T ^ m) x⟫_ℂ := by
      rw [← inner_add_left, hwdef, sub_add_cancel]
    rw [hx', hy, hab, inner_add_right]
  have h1 : (⟪w, w - (T ^ m) w⟫_ℂ).re ≤ ‖w‖ ^ 2 := by
    rw [inner_sub_right, Complex.sub_re, re_inner_self]
    linarith [re_inner_pow_nonneg T hT hTp m w]
  have hw : ‖w‖ ≤ 1 + ‖y‖ := (norm_sub_le _ _).trans (by linarith)
  have hd1 : ‖y - (T ^ m) y‖ ≤ m * ((2 * Fintype.card ι : ℝ)⁻¹ *
      ∑ j, ‖matrixVector ((u j).val * C - C * (u j).val)‖) := by
    refine (norm_sub_pow_apply_le T hTn m y).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    refine (norm_sub_lazyAverage_le _ y).trans (le_of_eq ?_)
    simp only [y, norm_conjugationEquiv_sub]
  have h2 : (⟪w, y - (T ^ m) y⟫_ℂ).re ≤ (1 + ‖y‖) * ‖y - (T ^ m) y‖ :=
    (re_inner_le_norm' w _).trans (mul_le_mul_of_nonneg_right hw (norm_nonneg _))
  have h3 : (⟪y - (T ^ m) y, x⟫_ℂ).re ≤ ‖y - (T ^ m) y‖ :=
    (re_inner_le_norm' _ x).trans (mul_le_of_le_one_right (norm_nonneg _) hx)
  rw [hsplit, Complex.add_re, Complex.add_re]
  nlinarith [norm_nonneg y, norm_nonneg (y - (T ^ m) y)]

theorem isContraction_zero : Spectral.IsContraction (0 : ComplexMatrix d) := by
  intro v
  have h0 : Spectral.euclideanSq ((0 : ComplexMatrix d) *ᵥ v) = 0 := by
    simp [Spectral.euclideanSq]
  rw [h0]
  exact Spectral.euclideanSq_nonneg v

theorem tupleImprovement : TupleImprovement := by
  intro ω h hh d hd u κ hκ hgap α ε η hα hε hη
  have : Nonempty (Fin h) := ⟨⟨0, hh⟩⟩
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / (2 * α ^ 2 * (η / (8 + 4 * η)) ^ 3))
  have hm' : 1 / (2 * α ^ 2 * (η / (8 + 4 * η)) ^ 3) < 2 * (m : ℝ) + 1 := by
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  set c := α * η / 8 * ε / κ with hcdef
  have hc : 0 < c := by positivity
  let Q (n : ℕ) (X : ComplexMatrix (d n)) : ℝ :=
    (⟪matrixVector X, quadraticDefect (u n) κ m (matrixVector X)⟫_ℂ).re
  have key : ∀ᶠ n in (ω : Filter ℕ), ∀ X : ComplexMatrix (d n), Spectral.IsContraction X →
      Q n X ≤ c := by
    by_contra hne
    rw [← Ultrafilter.eventually_not] at hne
    have aux (n : ℕ) : ∃ X : ComplexMatrix (d n), Spectral.IsContraction X ∧
        ((∃ Y, Spectral.IsContraction Y ∧ c < Q n Y) → c < Q n X) := by
      by_cases hb : ∃ Y, Spectral.IsContraction Y ∧ c < Q n Y
      · obtain ⟨Y, hY, hY'⟩ := hb
        exact ⟨Y, hY, fun _ => hY'⟩
      · exact ⟨0, isContraction_zero, fun h' => absurd h' hb⟩
    choose X hX hXbad using aux
    obtain ⟨C, ⟨B, hB⟩, hcomm, hclose⟩ := hgap X hX (c / 2) (by positivity)
    have herr : Tendsto (fun n => (2 + B) * (m * ((2 * Fintype.card (Fin h) : ℝ)⁻¹ *
        ∑ j, ‖matrixVector ((u n j).val * C n - C n * (u n j).val)‖))) (ω : Filter ℕ)
          (𝓝 0) := by
      have h0 := (((tendsto_finsetSum Finset.univ fun j _ => hcomm j).const_mul
        (2 * Fintype.card (Fin h) : ℝ)⁻¹).const_mul (m : ℝ)).const_mul (2 + B)
      simpa using h0
    have hsmall := herr.eventually_lt_const (show (0 : ℝ) < c / 2 by positivity)
    have hbad : ∀ᶠ n in (ω : Filter ℕ), c < Q n (X n) := by
      filter_upwards [hne] with n hn
      push Not at hn
      obtain ⟨Y, hY, hY'⟩ := hn
      exact hXbad n ⟨Y, hY, hY'⟩
    obtain ⟨n, h1, h2, h3⟩ := (hbad.and (hclose.and hsmall)).exists
    have h4 := re_inner_quadraticDefect_le (u n) κ m (hd n) (hX n) (C n)
    have herr0 : 0 ≤ (m : ℝ) * ((2 * Fintype.card (Fin h) : ℝ)⁻¹ *
        ∑ j, ‖matrixVector ((u n j).val * C n - C n * (u n j).val)‖) := by positivity
    have h5 := mul_le_mul_of_nonneg_right (by linarith [hB n] :
      2 + ‖matrixVector (C n)‖ ≤ 2 + B) herr0
    change c < (⟪matrixVector (X n), quadraticDefect (u n) κ m (matrixVector (X n))⟫_ℂ).re at h1
    linarith
  filter_upwards [key] with n hn
  refine hasImprovement_of_orthogonal_bound (u n) (hd n) hκ hα hη hm' fun ι' _ p hp => ?_
  obtain ⟨σ, hσ, hle⟩ := exists_signs (quadraticDefect (u n) κ m) Finset.univ
    (fun i => matrixVector (p i))
  have hXσ := hn (∑ i, σ i • p i) (isContraction_signed_sum hp hσ)
  have hmv : matrixVector (∑ i, σ i • p i) = ∑ i, σ i • matrixVector (p i) := by
    rw [← matrixVectorMap_apply, map_sum]
    simp only [map_smul, matrixVectorMap_apply]
  have hsum : ∑ i, (⟪matrixVector (p i), quadraticDefect (u n) κ m (matrixVector (p i))⟫_ℂ).re
      ≤ c := by
    refine hle.trans ?_
    change (⟪matrixVector (∑ i, σ i • p i), quadraticDefect (u n) κ m
      (matrixVector (∑ i, σ i • p i))⟫_ℂ).re ≤ c at hXσ
    rwa [hmv] at hXσ
  simp only [re_inner_quadraticDefect] at hsum
  have he : ∑ i, (κ * (⟪matrixVector (p i), matrixVector (p i) -
      matrixVector ((matrixLazyAverage (u n) ^ m) (p i))⟫_ℂ).re -
        Spectral.commutatorEnergy (fun j => (u n j).val) (p i)) =
      κ * ∑ i, ((⟪matrixVector (p i), matrixVector (p i) -
        matrixVector ((matrixLazyAverage (u n) ^ m) (p i))⟫_ℂ).re -
          κ⁻¹ * Spectral.commutatorEnergy (fun j => (u n j).val) (p i)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ hκ.ne', one_mul]
  rw [he]
  calc _ ≤ κ * c := mul_le_mul_of_nonneg_left hsum hκ.le
    _ = α * η / 8 * ε := by rw [hcdef]; field_simp

end

end B0202
