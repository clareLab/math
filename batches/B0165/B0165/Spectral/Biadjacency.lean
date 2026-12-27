module

public import B0165.Spectral.Eigenvalues
public import B0165.Statements.Main

@[expose] public section

namespace B0165

open Finset Module LinearMap InnerProductSpace Classical

noncomputable section

variable {L R : Type} [Fintype L] [Fintype R] (E : L → R → Prop)

omit [Fintype L] [Fintype R] in
theorem biadjacency_apply (x : L) (y : R) :
    biadjacency E x y = if E x y then 1 else 0 := rfl

omit [Fintype L] [Fintype R] in
theorem biadjacency_nonneg (x : L) (y : R) : 0 ≤ biadjacency E x y := by
  rw [biadjacency_apply]
  split_ifs <;> norm_num

omit [Fintype L] [Fintype R] in
theorem biadjacency_mul_self (x : L) (y : R) :
    biadjacency E x y * biadjacency E x y = biadjacency E x y := by
  rw [biadjacency_apply]
  split_ifs <;> norm_num

omit [Fintype R] in
theorem sum_biadjacency_left (y : R) :
    ∑ x, biadjacency E x y = ((univ.filter fun x => E x y).card : ℝ) := by
  simp only [biadjacency_apply]
  rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, mul_one]

omit [Fintype L] in
theorem sum_biadjacency_right (x : L) :
    ∑ y, biadjacency E x y = ((univ.filter (E x)).card : ℝ) := by
  simp only [biadjacency_apply]
  rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, mul_one]

omit [Fintype L] in
theorem sum_biadjacency_mul (x x' : L) :
    ∑ y, biadjacency E x y * biadjacency E x' y =
      ((univ.filter fun y => E x y ∧ E x' y).card : ℝ) := by
  simp only [biadjacency_apply, ite_mul, one_mul, zero_mul]
  rw [← sum_filter, sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, mul_one,
    filter_filter]

abbrev gramMap : EuclideanSpace ℝ L →ₗ[ℝ] EuclideanSpace ℝ R :=
  Matrix.toEuclideanLin (biadjacency E).transpose

theorem singularValue_eq (i : ℕ) : singularValue E i = (gramMap E).singularValues i := rfl

omit [Fintype R] in
theorem gramMap_apply (f : EuclideanSpace ℝ L) (y : R) :
    gramMap E f y = ∑ x, biadjacency E x y * f x := by
  simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

theorem inner_euclidean {ι : Type} [Fintype ι] (f g : EuclideanSpace ℝ ι) :
    inner ℝ f g = ∑ x, f x * g x := by
  simp [PiLp.inner_apply, mul_comm]

theorem norm_sq_euclidean {ι : Type} [Fintype ι] (f : EuclideanSpace ℝ ι) :
    ‖f‖ ^ 2 = ∑ x, f x ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_euclidean]
  simp [sq]

def onesVec (ι : Type) : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun _ => 1)

theorem onesVec_apply {ι : Type} (x : ι) : onesVec ι x = 1 := rfl

theorem onesVec_ne_zero {ι : Type} [Nonempty ι] : onesVec ι ≠ 0 := by
  intro h
  have := congrArg (fun v : EuclideanSpace ℝ ι => v (Classical.arbitrary ι)) h
  simp [onesVec_apply] at this

theorem inner_onesVec {ι : Type} [Fintype ι] (f : EuclideanSpace ℝ ι) :
    inner ℝ (onesVec ι) f = ∑ x, f x := by
  rw [inner_euclidean]
  simp [onesVec_apply]

variable {E} {d₁ d₂ : ℕ}

theorem norm_sq_gramMap_le (hb : IsBiregular E d₁ d₂) (f : EuclideanSpace ℝ L) :
    ‖gramMap E f‖ ^ 2 ≤ (d₁ * d₂ : ℝ) * ‖f‖ ^ 2 := by
  rw [norm_sq_euclidean, norm_sq_euclidean]
  simp only [gramMap_apply]
  calc ∑ y, (∑ x, biadjacency E x y * f x) ^ 2
      ≤ ∑ y, (∑ x, biadjacency E x y ^ 2) * ∑ x, (biadjacency E x y * f x) ^ 2 := by
        refine sum_le_sum fun y _ => ?_
        have h := sum_mul_sq_le_sq_mul_sq univ (fun x => biadjacency E x y)
          (fun x => biadjacency E x y * f x)
        simp only at h
        calc (∑ x, biadjacency E x y * f x) ^ 2
            = (∑ x, biadjacency E x y * (biadjacency E x y * f x)) ^ 2 := by
              congr 1
              refine sum_congr rfl fun x _ => ?_
              rw [← mul_assoc, biadjacency_mul_self]
          _ ≤ _ := h
    _ = ∑ y, (d₂ : ℝ) * ∑ x, biadjacency E x y * f x ^ 2 := by
        refine sum_congr rfl fun y _ => ?_
        have e1 : ∑ x, biadjacency E x y ^ 2 = d₂ := by
          simp only [sq, biadjacency_mul_self]
          rw [sum_biadjacency_left, hb.2 y]
        have e2 : ∑ x, (biadjacency E x y * f x) ^ 2 = ∑ x, biadjacency E x y * f x ^ 2 := by
          refine sum_congr rfl fun x _ => ?_
          rw [mul_pow, sq (biadjacency E x y), biadjacency_mul_self]
        rw [e1, e2]
    _ = (d₁ * d₂ : ℝ) * ∑ x, f x ^ 2 := by
        rw [← mul_sum, sum_comm]
        simp only [← sum_mul, sum_biadjacency_right, hb.1]
        rw [mul_sum, mul_sum]
        refine sum_congr rfl fun x _ => ?_
        ring

theorem gramMap_onesVec (hb : IsBiregular E d₁ d₂) (y : R) :
    gramMap E (onesVec L) y = d₂ := by
  rw [gramMap_apply]
  simp only [onesVec_apply, mul_one]
  rw [sum_biadjacency_left, hb.2 y]

theorem gram_onesVec (hb : IsBiregular E d₁ d₂) :
    (adjoint (gramMap E) ∘ₗ gramMap E) (onesVec L) = ((d₁ * d₂ : ℕ) : ℝ) • onesVec L := by
  refine ext_inner_right ℝ fun g => ?_
  rw [inner_adjoint_comp_self, real_inner_smul_left, inner_onesVec, inner_euclidean]
  simp only [gramMap_onesVec hb, gramMap_apply]
  have h1 : ∀ x, ∑ y, biadjacency E x y * g x = d₁ * g x := fun x => by
    rw [← sum_mul, sum_biadjacency_right, hb.1]
  calc ∑ y, (d₂ : ℝ) * ∑ x, biadjacency E x y * g x
      = (d₂ : ℝ) * ∑ x, ∑ y, biadjacency E x y * g x := by rw [← mul_sum, sum_comm]
    _ = (d₂ : ℝ) * ∑ x, d₁ * g x := by simp only [h1]
    _ = ((d₁ * d₂ : ℕ) : ℝ) * ∑ x, g x := by
        rw [← mul_sum]
        push_cast
        ring

theorem finrank_euclidean : finrank ℝ (EuclideanSpace ℝ L) = Fintype.card L :=
  finrank_euclideanSpace

theorem singularValue_zero_sq (hb : IsBiregular E d₁ d₂) [Nonempty L] :
    singularValue E 0 ^ 2 = d₁ * d₂ := by
  have hn : 0 < Fintype.card L := Fintype.card_pos
  rw [singularValue_eq, (gramMap E).sq_singularValues_of_lt finrank_euclidean hn]
  have := eigenvalues_zero_eq (gramMap E) finrank_euclidean hn onesVec_ne_zero
    (gram_onesVec hb) (fun f => by exact_mod_cast norm_sq_gramMap_le hb f)
  rw [this]
  push_cast
  ring

theorem norm_sq_gramMap_le_of_sum_eq_zero (hb : IsBiregular E d₁ d₂)
    (hL : 1 < Fintype.card L) (f : EuclideanSpace ℝ L) (hf : ∑ x, f x = 0) :
    ‖gramMap E f‖ ^ 2 ≤ singularValue E 1 ^ 2 * ‖f‖ ^ 2 := by
  have : Nonempty L := Fintype.card_pos_iff.1 (by omega)
  rw [singularValue_eq, (gramMap E).sq_singularValues_of_lt finrank_euclidean hL]
  exact norm_sq_le_eigenvalues_one (gramMap E) finrank_euclidean hL onesVec_ne_zero
    (gram_onesVec hb) (fun f => by exact_mod_cast norm_sq_gramMap_le hb f) f
    (by rw [inner_onesVec]; exact hf)

theorem inner_gramMap_eq_codegree (f g : EuclideanSpace ℝ L) :
    inner ℝ (gramMap E f) (gramMap E g) =
      ∑ x, ∑ x', f x * g x' * ((univ.filter fun y => E x y ∧ E x' y).card : ℝ) := by
  rw [inner_euclidean]
  simp only [gramMap_apply, sum_mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun x' _ => ?_
  rw [← sum_biadjacency_mul, mul_sum]
  refine sum_congr rfl fun y _ => ?_
  ring

theorem singularValue_one_sq_of_codegree (hb : IsBiregular E d₁ d₂) (hd₂ : 0 < d₂)
    (hL : 1 < Fintype.card L) (c : ℕ)
    (hc : ∀ x x', x ≠ x' → (univ.filter fun y => E x y ∧ E x' y).card = c) :
    singularValue E 1 ^ 2 = d₁ - c := by
  have : Nonempty L := Fintype.card_pos_iff.1 (by omega)
  have hdiag : ∀ x, (univ.filter fun y => E x y ∧ E x y).card = d₁ := by
    intro x
    simp only [and_self]
    exact hb.1 x
  have hcd : (c : ℝ) ≤ d₁ := by
    obtain ⟨x, x', hxx'⟩ := Fintype.exists_pair_of_one_lt_card hL
    rw [← hc x x' hxx', ← hb.1 x]
    exact_mod_cast card_le_card (fun y hy => by
      simp only [mem_filter] at hy ⊢
      exact ⟨hy.1, hy.2.1⟩)
  rw [singularValue_eq, (gramMap E).sq_singularValues_of_lt finrank_euclidean hL]
  refine eigenvalues_one_eq_of_split (gramMap E) finrank_euclidean hL onesVec_ne_zero ?_
    (gram_onesVec hb) ?_
  · push_cast
    have : (1 : ℝ) ≤ d₂ := by exact_mod_cast hd₂
    nlinarith [(Nat.cast_nonneg c : (0 : ℝ) ≤ c), (Nat.cast_nonneg d₁ : (0 : ℝ) ≤ d₁)]
  · intro w hw
    rw [inner_onesVec] at hw
    refine ext_inner_right ℝ fun g => ?_
    rw [inner_adjoint_comp_self, inner_gramMap_eq_codegree, real_inner_smul_left,
      inner_euclidean]
    have key : ∀ x, ∑ x', w x * g x' * ((univ.filter fun y => E x y ∧ E x' y).card : ℝ) =
        w x * g x * (d₁ - c) + w x * c * ∑ x', g x' := by
      intro x
      rw [← add_sum_erase _ _ (mem_univ x), hdiag x, mul_sum, ← add_sum_erase _ _ (mem_univ x)]
      have : ∀ x' ∈ univ.erase x, w x * g x' * ((univ.filter fun y => E x y ∧ E x' y).card : ℝ) =
          w x * c * g x' := by
        intro x' hx'
        rw [hc x x' (Ne.symm (ne_of_mem_erase hx'))]
        ring
      rw [sum_congr rfl this]
      ring
    rw [sum_congr rfl fun x _ => key x, sum_add_distrib]
    have h2 : ∑ x, w x * c * ∑ x', g x' = 0 := by
      rw [← sum_mul, ← sum_mul, hw, zero_mul, zero_mul]
    rw [h2, add_zero, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    ring

end

end B0165
