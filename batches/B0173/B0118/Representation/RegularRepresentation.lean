module

public import B0118.Statements.Main

@[expose] public section

namespace B0118

open Finset Matrix
open scoped ComplexOrder

noncomputable section

variable {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

def interchangeEnergy (p : ℕ) (u : Matrix (Fin n) (Fin n) ℝ) (ψ : (Fin n → Fin p) → ℂ) : ℝ :=
  ∑ i, ∑ j, if i < j then u i j * swapEnergy p ψ i j else 0

def representationMatrix (ρ : Equiv.Perm (Fin n) →* Matrix.unitaryGroup ι ℂ)
    (g : Equiv.Perm (Fin n)) : Matrix ι ι ℂ :=
  ((ρ g : Matrix.unitaryGroup ι ℂ) : Matrix ι ι ℂ)

theorem representationMatrix_mul (ρ : Equiv.Perm (Fin n) →* Matrix.unitaryGroup ι ℂ)
    (g h : Equiv.Perm (Fin n)) :
    representationMatrix ρ (g * h) = representationMatrix ρ g * representationMatrix ρ h := by
  simp [representationMatrix]

theorem star_representationMatrix_mul_self (ρ : Equiv.Perm (Fin n) →* Matrix.unitaryGroup ι ℂ)
    (g : Equiv.Perm (Fin n)) :
    star (representationMatrix ρ g) * representationMatrix ρ g = 1 :=
  Unitary.star_mul_self_of_mem (ρ g).2

theorem star_representationMatrix_swap (ρ : Equiv.Perm (Fin n) →* Matrix.unitaryGroup ι ℂ)
    (i j : Fin n) :
    star (representationMatrix ρ (Equiv.swap i j)) = representationMatrix ρ (Equiv.swap i j) := by
  have h1 : (ρ (Equiv.swap i j))⁻¹ = ρ (Equiv.swap i j) := by
    rw [← map_inv, Equiv.swap_inv]
  have h2 : star (ρ (Equiv.swap i j)) = ρ (Equiv.swap i j) := by
    rw [Unitary.star_eq_inv, h1]
  have h3 := congrArg (fun U : Matrix.unitaryGroup ι ℂ => (U : Matrix ι ι ℂ)) h2
  simpa [representationMatrix, Unitary.coe_star] using h3

theorem star_mulVec_dotProduct_mulVec (ρ : Equiv.Perm (Fin n) →* Matrix.unitaryGroup ι ℂ)
    (g : Equiv.Perm (Fin n)) (x y : ι → ℂ) :
    star (representationMatrix ρ g *ᵥ x) ⬝ᵥ (representationMatrix ρ g *ᵥ y) = star x ⬝ᵥ y := by
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, ← star_eq_conjTranspose,
    star_representationMatrix_mul_self, one_mulVec]

theorem interchangeOperator_eq (ρ : Equiv.Perm (Fin n) →* Matrix.unitaryGroup ι ℂ)
    (u : Matrix (Fin n) (Fin n) ℝ) :
    interchangeOperator ρ u = ∑ i, ∑ j, if i < j then
      ((u i j : ℝ) : ℂ) • (1 - representationMatrix ρ (Equiv.swap i j)) else 0 :=
  rfl

theorem isHermitian_interchangeOperator (ρ : Equiv.Perm (Fin n) →* Matrix.unitaryGroup ι ℂ)
    (u : Matrix (Fin n) (Fin n) ℝ) : (interchangeOperator ρ u).IsHermitian := by
  rw [IsHermitian, interchangeOperator_eq, conjTranspose_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [conjTranspose_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs
  · rw [conjTranspose_smul, conjTranspose_sub, conjTranspose_one, ← star_eq_conjTranspose,
      star_representationMatrix_swap]
    simp
  · exact conjTranspose_zero

theorem smul_interchangeOperator_sub (ρ : Equiv.Perm (Fin n) →* Matrix.unitaryGroup ι ℂ)
    (c : ℝ) (w v : Matrix (Fin n) (Fin n) ℝ) :
    (c : ℂ) • interchangeOperator ρ w - interchangeOperator ρ v =
      interchangeOperator ρ (c • w - v) := by
  simp only [interchangeOperator_eq, Finset.smul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  split_ifs
  · rw [smul_smul, ← sub_smul]
    congr 1
    simp
  · simp

def matrixCoefficient (ρ : Equiv.Perm (Fin n) →* Matrix.unitaryGroup ι ℂ) (ξ : ι → ℂ) (k : ι) :
    (Fin n → Fin n) → ℂ :=
  fun c => if hc : Function.Bijective c then
    (representationMatrix ρ (Equiv.ofBijective c hc) *ᵥ ξ) k else 0

theorem matrixCoefficient_perm (ρ : Equiv.Perm (Fin n) →* Matrix.unitaryGroup ι ℂ) (ξ : ι → ℂ)
    (k : ι) (σ : Equiv.Perm (Fin n)) :
    matrixCoefficient ρ ξ k σ = (representationMatrix ρ σ *ᵥ ξ) k := by
  have e : Equiv.ofBijective (σ : Fin n → Fin n) σ.bijective = σ := Equiv.ext fun _ => rfl
  simp only [matrixCoefficient, σ.bijective, ↓reduceDIte, e]

theorem matrixCoefficient_of_not_bijective (ρ : Equiv.Perm (Fin n) →* Matrix.unitaryGroup ι ℂ)
    (ξ : ι → ℂ) (k : ι) {c : Fin n → Fin n} (hc : ¬Function.Bijective c) :
    matrixCoefficient ρ ξ k c = 0 := by
  simp only [matrixCoefficient, hc, ↓reduceDIte]

theorem sum_eq_sum_perm {M : Type} [AddCommMonoid M] (F : (Fin n → Fin n) → M)
    (hF : ∀ c, ¬Function.Bijective c → F c = 0) :
    ∑ c, F c = ∑ σ : Equiv.Perm (Fin n), F σ := by
  rw [← Finset.sum_image (s := univ) (g := fun σ : Equiv.Perm (Fin n) => (σ : Fin n → Fin n))
    (fun σ _ τ _ h => DFunLike.coe_injective h)]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun c _ hc => hF c fun hb => hc ?_
  exact Finset.mem_image.2 ⟨Equiv.ofBijective c hb, mem_univ _, rfl⟩

theorem sum_swapEnergy_matrixCoefficient (ρ : Equiv.Perm (Fin n) →* Matrix.unitaryGroup ι ℂ)
    (ξ : ι → ℂ) (i j : Fin n) :
    ∑ k, swapEnergy n (matrixCoefficient ρ ξ k) i j =
      (Fintype.card (Equiv.Perm (Fin n)) : ℝ) *
        (star ξ ⬝ᵥ ((1 - representationMatrix ρ (Equiv.swap i j)) *ᵥ ξ)).re := by
  have hterm : ∀ k, swapEnergy n (matrixCoefficient ρ ξ k) i j =
      (∑ σ : Equiv.Perm (Fin n), star ((representationMatrix ρ σ *ᵥ ξ) k) *
        ((representationMatrix ρ σ *ᵥ ξ) k -
          (representationMatrix ρ σ *ᵥ (representationMatrix ρ (Equiv.swap i j) *ᵥ ξ)) k)).re := by
    intro k
    rw [swapEnergy, sum_eq_sum_perm]
    · congr 1
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [← Equiv.Perm.coe_mul, matrixCoefficient_perm, matrixCoefficient_perm,
        representationMatrix_mul, ← mulVec_mulVec]
    · intro c hc
      rw [matrixCoefficient_of_not_bijective ρ ξ k hc, star_zero, zero_mul]
  simp_rw [hterm]
  rw [← Complex.re_sum, Finset.sum_comm]
  have hσ : ∀ σ : Equiv.Perm (Fin n), ∑ k, star ((representationMatrix ρ σ *ᵥ ξ) k) *
      ((representationMatrix ρ σ *ᵥ ξ) k -
        (representationMatrix ρ σ *ᵥ (representationMatrix ρ (Equiv.swap i j) *ᵥ ξ)) k) =
      star ξ ⬝ᵥ ((1 - representationMatrix ρ (Equiv.swap i j)) *ᵥ ξ) := by
    intro σ
    have e : ∑ k, star ((representationMatrix ρ σ *ᵥ ξ) k) *
        ((representationMatrix ρ σ *ᵥ ξ) k -
          (representationMatrix ρ σ *ᵥ (representationMatrix ρ (Equiv.swap i j) *ᵥ ξ)) k) =
        star (representationMatrix ρ σ *ᵥ ξ) ⬝ᵥ
          (representationMatrix ρ σ *ᵥ (ξ - representationMatrix ρ (Equiv.swap i j) *ᵥ ξ)) := by
      rw [mulVec_sub]
      rfl
    rw [e, star_mulVec_dotProduct_mulVec, sub_mulVec, one_mulVec]
  simp_rw [hσ]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Complex.mul_re]
  simp

theorem quadraticForm_interchangeOperator (ρ : Equiv.Perm (Fin n) →* Matrix.unitaryGroup ι ℂ)
    (u : Matrix (Fin n) (Fin n) ℝ) (ξ : ι → ℂ) :
    star ξ ⬝ᵥ (interchangeOperator ρ u *ᵥ ξ) = ∑ i, ∑ j, if i < j then
      ((u i j : ℝ) : ℂ) * (star ξ ⬝ᵥ ((1 - representationMatrix ρ (Equiv.swap i j)) *ᵥ ξ))
      else 0 := by
  rw [interchangeOperator_eq, sum_mulVec, dotProduct_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sum_mulVec, dotProduct_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs
  · rw [smul_mulVec, dotProduct_smul, smul_eq_mul]
  · rw [zero_mulVec, dotProduct_zero]

theorem posSemidef_interchangeOperator (u : Matrix (Fin n) (Fin n) ℝ)
    (h : ∀ ψ : (Fin n → Fin n) → ℂ, 0 ≤ interchangeEnergy n u ψ)
    (ρ : Equiv.Perm (Fin n) →* Matrix.unitaryGroup ι ℂ) :
    (interchangeOperator ρ u).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_interchangeOperator ρ u) fun ξ => ?_
  set z := star ξ ⬝ᵥ (interchangeOperator ρ u *ᵥ ξ) with hz
  have him : z.im = 0 := by
    have hs := (isHermitian_interchangeOperator ρ u).star_dotProduct_mulVec_comm ξ ξ
    rw [← hz] at hs
    exact Complex.conj_eq_iff_im.mp hs
  have step : ∀ i j, (Fintype.card (Equiv.Perm (Fin n)) : ℝ) *
      (if i < j then ((u i j : ℝ) : ℂ) *
        (star ξ ⬝ᵥ ((1 - representationMatrix ρ (Equiv.swap i j)) *ᵥ ξ)) else 0).re =
      ∑ k, (if i < j then u i j * swapEnergy n (matrixCoefficient ρ ξ k) i j else 0) := by
    intro i j
    split_ifs
    · rw [← Finset.mul_sum, sum_swapEnergy_matrixCoefficient, Complex.re_ofReal_mul]
      ring
    · simp
  have hre : (Fintype.card (Equiv.Perm (Fin n)) : ℝ) * z.re =
      ∑ k, interchangeEnergy n u (matrixCoefficient ρ ξ k) := by
    rw [hz, quadraticForm_interchangeOperator]
    simp only [Complex.re_sum, Finset.mul_sum, step, interchangeEnergy]
    exact (Finset.sum_congr rfl fun i _ => Finset.sum_comm).trans Finset.sum_comm
  have hpos : (0 : ℝ) < Fintype.card (Equiv.Perm (Fin n)) := by
    exact_mod_cast Fintype.card_pos
  have hnn : 0 ≤ z.re := by
    have := Finset.sum_nonneg fun k (_ : k ∈ univ) => h (matrixCoefficient ρ ξ k)
    rw [← hre] at this
    nlinarith
  exact Complex.nonneg_iff.mpr ⟨hnn, him.symm⟩

end

end B0118
