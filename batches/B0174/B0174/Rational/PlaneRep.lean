module

public import B0174.Rational.Plane
public import B0174.Rational.Permutation

@[expose] public section

namespace B0174

open Matrix Finset

noncomputable section

variable (p : ℕ) [Fact p.Prime]

abbrev planeDim : ℕ := Fintype.card (ProjPlane p) - 1

theorem planeDim_eq : planeDim p = p ^ 2 + p := by
  simp [planeDim, card_projPlane]

def planeBasis : Matrix (ProjPlane p) (Fin (planeDim p)) ℂ :=
  (exists_orthonormal_sum_zero (ProjPlane p)).choose

theorem planeBasis_conjTranspose_mul : (planeBasis p)ᴴ * planeBasis p = 1 :=
  (exists_orthonormal_sum_zero (ProjPlane p)).choose_spec.1

theorem planeBasis_mul_conjTranspose :
    planeBasis p * (planeBasis p)ᴴ =
      1 - ((Fintype.card (ProjPlane p) : ℂ)⁻¹) • allOnes (ProjPlane p) :=
  (exists_orthonormal_sum_zero (ProjPlane p)).choose_spec.2.1

theorem allOnes_mul_planeBasis : allOnes (ProjPlane p) * planeBasis p = 0 := by
  ext x k
  simp only [allOnes, Matrix.mul_apply, Matrix.of_apply, one_mul, Matrix.zero_apply]
  exact (exists_orthonormal_sum_zero (ProjPlane p)).choose_spec.2.2 k

theorem conjTranspose_planeBasis_mul_allOnes :
    (planeBasis p)ᴴ * allOnes (ProjPlane p) = 0 := by
  have h : (allOnes (ProjPlane p))ᴴ = allOnes (ProjPlane p) := by
    ext x y
    simp [allOnes]
  rw [← h, ← Matrix.conjTranspose_mul, allOnes_mul_planeBasis, Matrix.conjTranspose_zero]

theorem planeBasis_mul_add : planeBasis p * (planeBasis p)ᴴ +
    ((Fintype.card (ProjPlane p) : ℂ)⁻¹) • allOnes (ProjPlane p) = 1 := by
  rw [planeBasis_mul_conjTranspose, sub_add_cancel]

variable {p}

def planeRep (g : Matrix.SpecialLinearGroup (Fin 3) (ZMod p)) :
    Matrix (Fin (planeDim p)) (Fin (planeDim p)) ℂ :=
  (planeBasis p)ᴴ * permMat (Ω := ProjPlane p) g * planeBasis p

theorem permMat_mul_planeBasis (g : Matrix.SpecialLinearGroup (Fin 3) (ZMod p)) :
    permMat (Ω := ProjPlane p) g * planeBasis p = planeBasis p * planeRep g := by
  unfold planeRep
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, planeBasis_mul_conjTranspose, Matrix.sub_mul,
    Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, allOnes_mul_permMat, Matrix.smul_mul,
    allOnes_mul_planeBasis, smul_zero, sub_zero]

theorem conjTranspose_planeBasis_mul_permMat (g : Matrix.SpecialLinearGroup (Fin 3) (ZMod p)) :
    (planeBasis p)ᴴ * permMat (Ω := ProjPlane p) g = planeRep g * (planeBasis p)ᴴ := by
  unfold planeRep
  have h := congrArg (fun M => (planeBasis p)ᴴ * permMat (Ω := ProjPlane p) g * M)
    (planeBasis_mul_add p)
  simp only [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul] at h
  rw [Matrix.mul_assoc ((planeBasis p)ᴴ) (permMat (Ω := ProjPlane p) g) (allOnes _),
    permMat_mul_allOnes,
    conjTranspose_planeBasis_mul_allOnes, smul_zero, add_zero] at h
  rw [Matrix.mul_assoc ((planeBasis p)ᴴ * permMat (Ω := ProjPlane p) g) (planeBasis p)
    (planeBasis p)ᴴ]
  exact h.symm

theorem planeRep_mul (g h : Matrix.SpecialLinearGroup (Fin 3) (ZMod p)) :
    planeRep (g * h) = planeRep g * planeRep h := by
  calc planeRep (g * h)
      = (planeBasis p)ᴴ * permMat (Ω := ProjPlane p) g *
          (permMat (Ω := ProjPlane p) h * planeBasis p) := by
        rw [planeRep, permMat_mul]
        simp only [Matrix.mul_assoc]
    _ = (planeBasis p)ᴴ * permMat (Ω := ProjPlane p) g * (planeBasis p * planeRep h) := by
        rw [permMat_mul_planeBasis]
    _ = planeRep g * planeRep h := by
        simp only [planeRep, Matrix.mul_assoc]

theorem planeRep_one : planeRep (1 : Matrix.SpecialLinearGroup (Fin 3) (ZMod p)) = 1 := by
  rw [planeRep, permMat_one, Matrix.mul_one, planeBasis_conjTranspose_mul]

theorem conjTranspose_planeRep (g : Matrix.SpecialLinearGroup (Fin 3) (ZMod p)) :
    (planeRep g)ᴴ = planeRep g⁻¹ := by
  rw [planeRep, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, conjTranspose_permMat, planeRep, Matrix.mul_assoc]

theorem conjTranspose_planeRep_mul (g : Matrix.SpecialLinearGroup (Fin 3) (ZMod p)) :
    (planeRep g)ᴴ * planeRep g = 1 := by
  rw [conjTranspose_planeRep, ← planeRep_mul, inv_mul_cancel, planeRep_one]

theorem planeRep_mul_conjTranspose (g : Matrix.SpecialLinearGroup (Fin 3) (ZMod p)) :
    planeRep g * (planeRep g)ᴴ = 1 := by
  rw [conjTranspose_planeRep, ← planeRep_mul, mul_inv_cancel, planeRep_one]

theorem trace_planeRep (g : Matrix.SpecialLinearGroup (Fin 3) (ZMod p)) :
    (planeRep g).trace = ((univ.filter fun x : ProjPlane p => g • x = x).card : ℂ) - 1 := by
  rw [planeRep, Matrix.trace_mul_comm, ← Matrix.mul_assoc, planeBasis_mul_conjTranspose,
    Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, Matrix.smul_mul, Matrix.trace_smul,
    allOnes_mul_permMat, trace_permMat]
  have h : (allOnes (ProjPlane p)).trace = (Fintype.card (ProjPlane p) : ℂ) := by
    simp [allOnes, Matrix.trace]
  have hc : (Fintype.card (ProjPlane p) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [h, smul_eq_mul, inv_mul_cancel₀ hc]

theorem exists_two_points : ∃ x y : ProjPlane p, x ≠ y := by
  have h : 1 < Fintype.card (ProjPlane p) := by
    rw [card_projPlane]
    have := (Fact.out : p.Prime).two_le
    nlinarith
  obtain ⟨x, y, hxy⟩ := Fintype.exists_pair_of_one_lt_card h
  exact ⟨x, y, hxy⟩

theorem eq_smul_one_of_commute (K : Matrix (Fin (planeDim p)) (Fin (planeDim p)) ℂ)
    (hK : ∀ g, K * planeRep g = planeRep g * K) : K = (K.trace / planeDim p) • 1 := by
  set K' := planeBasis p * K * (planeBasis p)ᴴ with hK'
  have hcomm : ∀ g : Matrix.SpecialLinearGroup (Fin 3) (ZMod p),
      K' * permMat (Ω := ProjPlane p) g = permMat (Ω := ProjPlane p) g * K' := by
    intro g
    calc K' * permMat (Ω := ProjPlane p) g
          = planeBasis p * K * ((planeBasis p)ᴴ * permMat (Ω := ProjPlane p) g) := by
          rw [hK', Matrix.mul_assoc]
      _ = planeBasis p * K * (planeRep g * (planeBasis p)ᴴ) := by
          rw [conjTranspose_planeBasis_mul_permMat]
      _ = planeBasis p * (K * planeRep g) * (planeBasis p)ᴴ := by
          simp only [Matrix.mul_assoc]
      _ = planeBasis p * (planeRep g * K) * (planeBasis p)ᴴ := by rw [hK g]
      _ = (planeBasis p * planeRep g) * K * (planeBasis p)ᴴ := by
          simp only [Matrix.mul_assoc]
      _ = (permMat (Ω := ProjPlane p) g * planeBasis p) * K * (planeBasis p)ᴴ := by
          rw [permMat_mul_planeBasis]
      _ = permMat (Ω := ProjPlane p) g * K' := by
          rw [hK']
          simp only [Matrix.mul_assoc]
  obtain ⟨x₀, y₀, hxy⟩ := exists_two_points (p := p)
  have hK'eq := eq_smul_one_add_smul_allOnes K' hxy exists_smul_pair hcomm
  set β := K' x₀ y₀ with hβ
  set α := K' x₀ x₀ - β with hα
  have hKeq : K = (planeBasis p)ᴴ * K' * planeBasis p := by
    calc K = ((planeBasis p)ᴴ * planeBasis p) * K * ((planeBasis p)ᴴ * planeBasis p) := by
          rw [planeBasis_conjTranspose_mul, Matrix.one_mul, Matrix.mul_one]
      _ = (planeBasis p)ᴴ * K' * planeBasis p := by
          rw [hK']
          simp only [Matrix.mul_assoc]
  have hscalar : K = α • 1 := by
    rw [hKeq, hK'eq]
    simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, planeBasis_conjTranspose_mul, conjTranspose_planeBasis_mul_allOnes,
      smul_zero, add_zero]
  have htr : K.trace = α * planeDim p := by
    rw [hscalar, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
  have hm : (planeDim p : ℂ) ≠ 0 := by
    rw [planeDim_eq]
    have := (Fact.out : p.Prime).pos
    exact Nat.cast_ne_zero.mpr (by positivity)
  rw [htr, mul_div_cancel_right₀ _ hm]
  exact hscalar

end

end B0174
