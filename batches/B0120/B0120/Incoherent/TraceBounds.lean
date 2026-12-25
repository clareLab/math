module

public import B0120.Incoherent.Balanced

@[expose] public section

namespace B0120

open Module Matrix

section Rank

variable {a b w ι : Type*} [Fintype a] [Fintype b] [Fintype w] [Fintype ι]

theorem rank_smul_le (c : ℂ) (A : Matrix a b ℂ) : (c • A).rank ≤ A.rank := by
  classical
  have e : c • A = (c • (1 : Matrix a a ℂ)) * A := by rw [Matrix.smul_mul, Matrix.one_mul]
  rw [e]
  exact rank_mul_le_right _ _

theorem rank_sum_mul_conjTranspose_le (F : ι → Matrix a b ℂ) (G : Matrix a w ℂ)
    (H : ι → Matrix w b ℂ) (h : ∀ j, F j = G * H j) :
    (∑ j, F j * (F j)ᴴ).rank ≤ Fintype.card w := by
  have e : ∑ j, F j * (F j)ᴴ = G * ∑ j, H j * (F j)ᴴ := by
    rw [Matrix.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [← Matrix.mul_assoc, ← h j]
  rw [e]
  exact (rank_mul_le_left _ _).trans (rank_le_card_width _)

theorem rank_add_sum_mul_conjTranspose_le {κ : Type*} [Fintype κ] (F : ι → Matrix a b ℂ)
    (F' : κ → Matrix a b ℂ) (G : Matrix a w ℂ) (H : ι → Matrix w b ℂ) (H' : κ → Matrix w b ℂ)
    (h : ∀ j, F j = G * H j) (h' : ∀ j, F' j = G * H' j) :
    (∑ j, F j * (F j)ᴴ + ∑ j, F' j * (F' j)ᴴ).rank ≤ Fintype.card w := by
  have e : ∑ j, F j * (F j)ᴴ + ∑ j, F' j * (F' j)ᴴ =
      G * (∑ j, H j * (F j)ᴴ + ∑ j, H' j * (F' j)ᴴ) := by
    rw [Matrix.mul_add, Matrix.mul_sum, Matrix.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun j _ => by rw [← Matrix.mul_assoc, ← h j]
    · exact Finset.sum_congr rfl fun j _ => by rw [← Matrix.mul_assoc, ← h' j]
  rw [e]
  exact (rank_mul_le_left _ _).trans (rank_le_card_width _)

end Rank

section Traces

variable {n p q I K : Type*} [Fintype n] [Fintype p] [Fintype q] [Fintype I] [Fintype K]
  [DecidableEq n]

omit [DecidableEq n] in
theorem re_dotProduct_sum_mulVec (A : I → Matrix n p ℂ) (v : n → ℂ) :
    (star v ⬝ᵥ ((∑ i, A i * (A i)ᴴ) *ᵥ v)).re = ∑ i, vectorNormSq ((A i)ᴴ *ᵥ v) := by
  simp only [Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum,
    re_dotProduct_mulVec_mul_conjTranspose]

theorem sum_frobeniusSq_le_rank (A : I → Matrix n p ℂ) (B : K → Matrix n q ℂ)
    (h : ∑ i, A i * (A i)ᴴ + ∑ j, B j * (B j)ᴴ = 1) :
    ∑ i, frobeniusSq (A i) ≤ (∑ i, A i * (A i)ᴴ).rank := by
  have h1 := re_trace_le_rank (isHermitian_sum_mul_conjTranspose A) fun v => by
    have e := congrArg (fun G : Matrix n n ℂ => (star v ⬝ᵥ (G *ᵥ v)).re) h
    simp only [add_mulVec, dotProduct_add, Complex.add_re, one_mulVec, re_star_dotProduct_self,
      re_dotProduct_sum_mulVec] at e
    rw [re_dotProduct_sum_mulVec]
    have h0 : 0 ≤ ∑ j, vectorNormSq ((B j)ᴴ *ᵥ v) :=
      Finset.sum_nonneg fun j _ => vectorNormSq_nonneg _
    linarith
  rwa [re_trace_sum_mul_conjTranspose] at h1

end Traces

section Pairs

variable {n n' p I K : Type*} [Fintype n] [Fintype n'] [Fintype p] [Fintype I] [Fintype K]
  [DecidableEq n] [DecidableEq n']

theorem sum_sum_frobeniusSq_conjTranspose_mul_le (X : I ⊕ K → Matrix n p ℂ)
    (hX : ∑ j, X j * (X j)ᴴ = 1) :
    ∑ i, ∑ i', frobeniusSq ((X (Sum.inl i))ᴴ * X (Sum.inl i')) ≤
      ∑ i, frobeniusSq (X (Sum.inl i)) := by
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← sum_frobeniusSq_conjTranspose_mul X hX (Sum.inl i), Fintype.sum_sum_type]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => frobeniusSq_nonneg _)

theorem sum_norm_trace_le (X : I ⊕ K → Matrix n p ℂ) (Y : I ⊕ K → Matrix n' p ℂ)
    (hX : ∑ j, X j * (X j)ᴴ = 1) (hY : ∑ j, Y j * (Y j)ᴴ = 1)
    (hXY : ∀ j, (X j)ᴴ * X j = (Y j)ᴴ * Y j) :
    ∑ i, ∑ i', ‖(X (Sum.inl i) * (Y (Sum.inl i))ᴴ *
      (X (Sum.inl i') * (Y (Sum.inl i'))ᴴ)ᴴ).trace‖ ≤ ∑ i, frobeniusSq (X (Sum.inl i)) := by
  have e : ∀ i i', (X (Sum.inl i) * (Y (Sum.inl i))ᴴ *
      (X (Sum.inl i') * (Y (Sum.inl i'))ᴴ)ᴴ).trace =
      ((X (Sum.inl i'))ᴴ * X (Sum.inl i) * ((Y (Sum.inl i))ᴴ * Y (Sum.inl i'))).trace := by
    intro i i'
    rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc _ (X (Sum.inl i)),
      trace_mul_comm ((X (Sum.inl i'))ᴴ)]
    simp only [Matrix.mul_assoc]
  have h1 : ∀ i i', ‖(X (Sum.inl i) * (Y (Sum.inl i))ᴴ *
      (X (Sum.inl i') * (Y (Sum.inl i'))ᴴ)ᴴ).trace‖ ≤
      (frobeniusSq ((X (Sum.inl i'))ᴴ * X (Sum.inl i)) +
        frobeniusSq ((Y (Sum.inl i))ᴴ * Y (Sum.inl i'))) / 2 := fun i i' => by
    rw [e]
    exact norm_trace_mul_le _ _
  have hsplit : ∑ i, ∑ i', (frobeniusSq ((X (Sum.inl i'))ᴴ * X (Sum.inl i)) +
      frobeniusSq ((Y (Sum.inl i))ᴴ * Y (Sum.inl i'))) / 2 =
      (∑ i, ∑ i', frobeniusSq ((X (Sum.inl i'))ᴴ * X (Sum.inl i)) +
        ∑ i, ∑ i', frobeniusSq ((Y (Sum.inl i))ᴴ * Y (Sum.inl i'))) / 2 := by
    simp only [add_div, Finset.sum_add_distrib, Finset.sum_div]
  have ha : ∑ i, ∑ i', frobeniusSq ((X (Sum.inl i'))ᴴ * X (Sum.inl i)) ≤
      ∑ i, frobeniusSq (X (Sum.inl i)) := by
    rw [Finset.sum_comm]
    exact sum_sum_frobeniusSq_conjTranspose_mul_le X hX
  have hb := sum_sum_frobeniusSq_conjTranspose_mul_le Y hY
  have hXY' : ∑ i, frobeniusSq (Y (Sum.inl i)) = ∑ i, frobeniusSq (X (Sum.inl i)) :=
    Finset.sum_congr rfl fun i _ => by
      rw [frobeniusSq_eq_re_trace, frobeniusSq_eq_re_trace, hXY]
  have h2 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
    Finset.sum_le_sum fun i' (_ : i' ∈ Finset.univ) => h1 i i'
  rw [hsplit] at h2
  linarith

omit [DecidableEq n] [DecidableEq n'] in
theorem frobeniusSq_conjTranspose_mul_self_eq [DecidableEq p] (X : Matrix n p ℂ)
    (Y : Matrix n' p ℂ) (h : Xᴴ * X = Yᴴ * Y) :
    frobeniusSq (Xᴴ * X) = frobeniusSq (X * Yᴴ) := by
  have e : (frobeniusSq (Xᴴ * X) : ℂ) = (frobeniusSq (X * Yᴴ) : ℂ) := by
    rw [← trace_conjTranspose_mul, ← trace_conjTranspose_mul]
    simp only [conjTranspose_mul, conjTranspose_conjTranspose]
    rw [Matrix.mul_assoc Y, trace_mul_comm Y]
    simp only [Matrix.mul_assoc]
    rw [← h]
  exact_mod_cast e

omit [DecidableEq n] [DecidableEq n'] in
theorem sq_sum_frobeniusSq_le [DecidableEq p] (X : I → Matrix n p ℂ) (Y : I → Matrix n' p ℂ)
    (hXY : ∀ i, (X i)ᴴ * X i = (Y i)ᴴ * Y i) :
    (∑ i, frobeniusSq (X i)) ^ 2 ≤
      (∑ i, ((X i * (Y i)ᴴ).rank : ℝ)) * ∑ i, frobeniusSq (X i * (Y i)ᴴ) := by
  refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun i _ => Nat.cast_nonneg _)
    (fun i _ => frobeniusSq_nonneg _) fun i _ => ?_
  have h1 := sq_re_trace_le (isHermitian_conjTranspose_mul_self (X i))
  rw [← frobeniusSq_eq_re_trace (X i), frobeniusSq_conjTranspose_mul_self_eq _ _ (hXY i)] at h1
  have h3 : (((X i)ᴴ * X i).rank : ℝ) ≤ (X i * (Y i)ᴴ).rank := by
    exact_mod_cast rank_conjTranspose_mul_le_of_eq _ _ (hXY i)
  exact h1.trans (mul_le_mul_of_nonneg_right h3 (frobeniusSq_nonneg _))

end Pairs

end B0120
