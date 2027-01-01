module

public import B0177.Profile.Projection
public import B0179.Statements.Main
public import B0177.PositivePrimitive.Calculus

@[expose] public noncomputable section

namespace B0179

open B0177

open Matrix PPFormula

universe u

variable {R : Type u} [Ring R]

theorem IsVonNeumannRegular.inner_inverse (h : IsVonNeumannRegular R) {ι κ : Type*} [Fintype ι]
    [Fintype κ] (A : Matrix ι κ R) : ∃ B : Matrix κ ι R, A * B * A = A := by
  let e₁ := Fintype.equivFin ι
  let e₂ := Fintype.equivFin κ
  obtain ⟨B, hB⟩ := h.matrix_inverse (A.submatrix e₁.symm e₂.symm)
  refine ⟨B.submatrix e₂ e₁, ?_⟩
  have hA : A = (A.submatrix e₁.symm e₂.symm).submatrix e₁ e₂ := by
    ext i j
    simp
  calc A * B.submatrix e₂ e₁ * A
      = (A.submatrix e₁.symm e₂.symm).submatrix e₁ e₂ * B.submatrix e₂ e₁ *
          (A.submatrix e₁.symm e₂.symm).submatrix e₁ e₂ := by rw [← hA]
    _ = (A.submatrix e₁.symm e₂.symm * B * A.submatrix e₁.symm e₂.symm).submatrix e₁ e₂ := by
      rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
    _ = A := by rw [hB, ← hA]

section Action

variable {ι κ : Type*} [Fintype κ] {M : Type*} [AddCommGroup M] [Module R M]

theorem sub_matrix_smulVec (A B : Matrix ι κ R) (y : κ → M) :
    smulVec (A - B) y = smulVec A y - smulVec B y := by
  rw [sub_eq_add_neg, add_smulVec, neg_smulVec, sub_eq_add_neg]

end Action

namespace PPFormula

open B0177.PPFormula

variable {ν : Type} [Fintype ν] [DecidableEq ν]

theorem exists_idempotent (h : IsVonNeumannRegular R) (φ : PPFormula R ν) :
    ∃ f : Matrix ν ν R, f * f = f ∧ ∀ (M : Type*) [AddCommGroup M] [Module R M],
      φ.sol M = {x | ∃ z, smulVec f z = x} := by
  classical
  obtain ⟨B', hB⟩ := IsVonNeumannRegular.inner_inverse h φ.B
  obtain ⟨K', hK⟩ := IsVonNeumannRegular.inner_inverse h ((1 - φ.B * B') * φ.A)
  set K := (1 - φ.B * B') * φ.A with hKdef
  have hK' : K * (K' * K) = K := by rw [← Matrix.mul_assoc, hK]
  refine ⟨1 - K' * K, ?_, fun M _ _ => ?_⟩
  · simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc,
      hK']
    abel
  have hK₀ (z : ν → M) : smulVec K (smulVec (1 - K' * K) z) = 0 := by
    rw [← mul_smulVec, Matrix.mul_sub, Matrix.mul_one, hK', sub_self, zero_smulVec]
  have hKx (x : ν → M) : smulVec K x = smulVec φ.A x +
      smulVec φ.B (-smulVec B' (smulVec φ.A x)) := by
    calc smulVec K x = smulVec (1 - φ.B * B') (smulVec φ.A x) := by rw [hKdef, mul_smulVec]
      _ = smulVec φ.A x - smulVec φ.B (smulVec B' (smulVec φ.A x)) := by
        rw [sub_matrix_smulVec, one_smulVec, mul_smulVec]
      _ = _ := by rw [smulVec_neg, sub_eq_add_neg]
  ext x
  constructor
  · rintro ⟨y, hy⟩
    have hA : smulVec φ.A x = -smulVec φ.B y := eq_neg_of_add_eq_zero_left hy
    have hk : smulVec K x = 0 := by
      rw [hKdef, mul_smulVec, hA, smulVec_neg, ← mul_smulVec, Matrix.sub_mul, Matrix.one_mul,
        hB, sub_self, zero_smulVec, neg_zero]
    refine ⟨x, ?_⟩
    rw [sub_matrix_smulVec, one_smulVec, mul_smulVec, hk, smulVec_zero, sub_zero]
  · rintro ⟨z, rfl⟩
    exact ⟨_, (hKx _).symm.trans (hK₀ z)⟩

theorem dim_eq_rankOn_idempotent (r : SylvesterRank R) (φ : PPFormula R ν) (f : Matrix ν ν R)
    (hf : ∀ (M : Type u) [AddCommGroup M] [Module R M], φ.sol M = {x | ∃ z, smulVec f z = x}) :
    φ.dim r = r.rankOn f := by
  rw [← dim_map_top r f]
  refine dim_eq_of_sol_eq r fun M _ _ => ?_
  rw [hf M]
  ext x
  rw [mem_map_sol]
  exact ⟨fun ⟨z, hz⟩ => ⟨z, mem_top_sol z, hz⟩, fun ⟨z, _, hz⟩ => ⟨z, hz⟩⟩

omit [DecidableEq ν] in
theorem rankOn_le_of_kernel (r : SylvesterRank R) (P : Matrix ν ν R) (φ : PPFormula R ν)
    (h : ∀ (M : Type u) [AddCommGroup M] [Module R M] (x : ν → M), x ∈ φ.sol M →
      smulVec P x = 0) :
    r.rankOn P ≤ Fintype.card ν - φ.dim r := by
  have h₁ := dim_ker r P
  have h₂ : φ.dim r ≤ (ker P).dim r :=
    dim_le_of_implies r fun M _ _ x hx => (mem_ker_sol P x).2 (h M x hx)
  linarith

end PPFormula

end B0179
