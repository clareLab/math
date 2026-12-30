module

public import B0191.Hyperlinear.Energy

@[expose] public section

namespace B0191.Spectral

open Matrix

variable {α : Type*} [Fintype α] [DecidableEq α]

theorem exists_isometry_of_finset (T : Finset α) :
    ∃ E : Matrix α (Fin T.card) ℂ, Eᴴ * E = 1 ∧
      E * Eᴴ = diagonal fun i => if i ∈ T then 1 else 0 := by
  set f : Fin T.card → α := fun j => (T.equivFin.symm j : α)
  have hf : Function.Injective f := Subtype.val_injective.comp T.equivFin.symm.injective
  have hfT : ∀ j, f j ∈ T := fun j => (T.equivFin.symm j).2
  refine ⟨of fun i j => if i = f j then 1 else 0, ?_, ?_⟩
  · ext j j'
    simp only [Matrix.mul_apply, conjTranspose_apply, of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (f j)]
    · simp [hf.eq_iff]
    · intro i _ hi; simp [hi]
    · simp
  · ext i i'
    simp only [Matrix.mul_apply, conjTranspose_apply, of_apply, diagonal_apply]
    by_cases hi : i ∈ T
    · obtain ⟨j, hj⟩ : ∃ j, f j = i := ⟨T.equivFin ⟨i, hi⟩, by simp [f]⟩
      rw [Finset.sum_eq_single j]
      · subst hj
        by_cases h : f j = i' <;> simp [h, eq_comm] <;>
          first | exact h ▸ hfT j | exact fun h' => h h'.symm
      · intro j' _ hj'
        have : i ≠ f j' := fun h => hj' (hf (h ▸ hj.symm ▸ rfl))
        simp [this]
      · simp
    · have : ∀ j, i ≠ f j := fun j h => hi (h ▸ hfT j)
      simp [this, hi]

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem exists_isometry_of_isProjection {q : Matrix n n ℂ} (hq : qᴴ = q) (hq2 : q * q = q) :
    ∃ (r : ℕ) (V : Matrix n (Fin r) ℂ), Vᴴ * V = 1 ∧ V * Vᴴ = q := by
  have hH : q.IsHermitian := hq
  set U : Matrix n n ℂ := hH.eigenvectorUnitary.1
  have hU : U * Uᴴ = 1 := by
    rw [← star_eq_conjTranspose]
    exact mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.2
  have hU' : Uᴴ * U = 1 := by
    rw [← star_eq_conjTranspose]
    exact mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.2
  obtain ⟨E, hE1, hE2⟩ :=
    exists_isometry_of_finset (Finset.univ.filter fun k => hH.eigenvalues k = 1)
  refine ⟨_, U * E, ?_, ?_⟩
  · rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ, hU', Matrix.one_mul, hE1]
  · have hdiag : (diagonal fun i => if i ∈ Finset.univ.filter (fun k => hH.eigenvalues k = 1)
        then (1 : ℂ) else 0) = diagonal fun i => ((hH.eigenvalues i : ℝ) : ℂ) := by
      congr 1
      funext k
      rcases eigenvalues_eq_zero_or_one hH hq2 k with h | h
      · simp [h]
      · simp [h]
    calc U * E * (U * E)ᴴ = U * (E * Eᴴ) * Uᴴ := by
          rw [conjTranspose_mul]
          simp only [Matrix.mul_assoc]
      _ = U * (Uᴴ * q * U) * Uᴴ := by
          rw [hE2, hdiag, eigenvectorUnitary_conj_eq_diagonal hH]
      _ = q := by
          simp only [← Matrix.mul_assoc]
          rw [hU, Matrix.one_mul, Matrix.mul_assoc, hU, Matrix.mul_one]

variable {r : Type*} [Fintype r] [DecidableEq r]

omit [DecidableEq n] in
theorem hilbertSchmidtSq_isometry_mul {V : Matrix n r ℂ} (hV : Vᴴ * V = 1) {m : Type*}
    [Fintype m] (X : Matrix r m ℂ) : hilbertSchmidtSq (V * X) = hilbertSchmidtSq X := by
  rw [hilbertSchmidtSq_eq_trace, hilbertSchmidtSq_eq_trace, conjTranspose_mul,
    Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ, hV, Matrix.one_mul]

omit [DecidableEq n] in
theorem hilbertSchmidtSq_mul_isometry_conjTranspose {V : Matrix n r ℂ} (hV : Vᴴ * V = 1)
    {m : Type*} [Fintype m] (X : Matrix m r ℂ) :
    hilbertSchmidtSq (X * Vᴴ) = hilbertSchmidtSq X := by
  rw [← hilbertSchmidtSq_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose,
    hilbertSchmidtSq_isometry_mul hV, hilbertSchmidtSq_conjTranspose]

omit [DecidableEq n] in
theorem hilbertSchmidtSq_isometry (V : Matrix n r ℂ) (hV : Vᴴ * V = 1) :
    hilbertSchmidtSq V = Fintype.card r := by
  rw [hilbertSchmidtSq_eq_trace, hV, trace_one]
  simp

omit [DecidableEq n] in
theorem hilbertSchmidtSq_add_of_mul_right {q : Matrix n n ℂ} (hq : qᴴ = q) {m : Type*}
    [Fintype m] {P Q : Matrix m n ℂ} (hP : P * q = P) (hQ : Q * q = 0) :
    hilbertSchmidtSq (P + Q) = hilbertSchmidtSq P + hilbertSchmidtSq Q := by
  have h : (Qᴴ * P).trace = 0 := by
    rw [← hP, ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← hq,
      ← conjTranspose_mul, hQ, conjTranspose_zero, Matrix.zero_mul, trace_zero]
  rw [hilbertSchmidtSq_add, h]
  simp

omit [DecidableEq n] in
theorem hilbertSchmidtSq_add_of_mul_left {q : Matrix n n ℂ} (hq : qᴴ = q) {m : Type*}
    [Fintype m] {P Q : Matrix n m ℂ} (hP : q * P = P) (hQ : q * Q = 0) :
    hilbertSchmidtSq (P + Q) = hilbertSchmidtSq P + hilbertSchmidtSq Q := by
  have h : Qᴴ * P = 0 := by
    rw [← hP, ← Matrix.mul_assoc, ← hq, ← conjTranspose_mul, hQ, conjTranspose_zero,
      Matrix.zero_mul]
  rw [hilbertSchmidtSq_add, h]
  simp

end B0191.Spectral
