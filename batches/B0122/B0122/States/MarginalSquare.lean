module

public import B0122.States.BlockProduct

@[expose] public section

namespace B0122

open B0077 hiding ampliation
open Matrix

variable {ι U : Type*} [Fintype ι] [DecidableEq ι] [Fintype U] [DecidableEq U]

theorem operatorExtension_injective (S : Finset ι) :
    Function.Injective (operatorExtension (ι := ι) S) := by
  intro O O' h
  ext x y
  have := congrFun (congrFun h
    ((Equiv.piEquivPiSubtypeProd (· ∈ S) (fun _ => Fin 2)).symm (x, fun _ => 0)))
    ((Equiv.piEquivPiSubtypeProd (· ∈ S) (fun _ => Fin 2)).symm (y, fun _ => 0))
  simpa [operatorExtension] using this

theorem operatorExtension_mul (S : Finset ι)
    (O O' : Matrix ({i // i ∈ S} → Fin 2) ({i // i ∈ S} → Fin 2) ℂ) :
    operatorExtension S (O * O') = operatorExtension S O * operatorExtension S O' := by
  simp only [operatorExtension_eq_ampliation, map_mul]

theorem operatorExtension_smul (S : Finset ι) (z : ℂ)
    (O : Matrix ({i // i ∈ S} → Fin 2) ({i // i ∈ S} → Fin 2) ℂ) :
    operatorExtension S (z • O) = z • operatorExtension S O := by
  ext c c'
  simp only [operatorExtension, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> simp

omit [DecidableEq ι] in
theorem single_eq_blockProduct (u : ι → U) (c : ι → Fin 2) :
    (Pi.single c 1 : (ι → Fin 2) → ℂ) =
      blockProduct u (fun x => Pi.single (blockRestriction u x c) 1) := by
  funext c'
  simp only [blockProduct, Pi.single_apply, Fintype.prod_boole]
  have h : (∀ x, blockRestriction u x c' = blockRestriction u x c) ↔ c' = c := by
    constructor
    · intro H
      exact (blockEquiv u).injective (funext H)
    · rintro rfl x
      rfl
  simp only [h]

theorem operatorExtension_mulVec_apply (S : Finset ι)
    (O : Matrix ({i // i ∈ S} → Fin 2) ({i // i ∈ S} → Fin 2) ℂ) (v : (ι → Fin 2) → ℂ)
    (x : {i // i ∈ S} → Fin 2) (z : {i // i ∉ S} → Fin 2) :
    (operatorExtension S O *ᵥ v)
        ((Equiv.piEquivPiSubtypeProd (· ∈ S) (fun _ => Fin 2)).symm (x, z)) =
      (O * matricization (D := fun _ => 2) v S) x z := by
  simp only [mulVec, dotProduct]
  rw [← (Equiv.piEquivPiSubtypeProd (· ∈ S) (fun _ => Fin 2)).symm.sum_comp,
    Fintype.sum_prod_type, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun x' _ => ?_
  simp only [operatorExtension, Equiv.apply_symm_apply, matricization]
  rw [Finset.sum_eq_single z (fun z' _ hz' => by simp [Ne.symm hz']) (by simp)]
  simp

theorem qubitState_mul_self_of_eigen {ψ : (ι → Fin 2) → ℂ} {S : Finset ι} {μ : ℝ}
    (h : operatorExtension S (qubitState ψ S) *ᵥ ψ = (μ : ℂ) • ψ) :
    qubitState ψ S * qubitState ψ S = (μ : ℂ) • qubitState ψ S := by
  obtain ⟨M, hMdef⟩ : ∃ M, M = matricization (D := fun _ => 2) ψ S := ⟨_, rfl⟩
  have hρ : qubitState ψ S = M * Mᴴ := by
    rw [hMdef]
    exact reducedState_eq_mul_conjTranspose ψ S
  have hM : qubitState ψ S * M = (μ : ℂ) • M := by
    ext x z
    have := congrFun h ((Equiv.piEquivPiSubtypeProd (· ∈ S) (fun _ => Fin 2)).symm (x, z))
    rw [operatorExtension_mulVec_apply, ← hMdef] at this
    rw [this, hMdef]
    simp [matricization]
  calc qubitState ψ S * qubitState ψ S = qubitState ψ S * (M * Mᴴ) := by rw [← hρ]
    _ = (qubitState ψ S * M) * Mᴴ := (Matrix.mul_assoc _ _ _).symm
    _ = ((μ : ℂ) • M) * Mᴴ := by rw [hM]
    _ = (μ : ℂ) • qubitState ψ S := by rw [Matrix.smul_mul, hρ]

theorem qubitState_blockProduct_mul_self (u : ι → U) (S : Finset ι)
    (φ : ∀ x : U, ({i // u i = x} → Fin 2) → ℂ) (c : U → ℝ)
    (h : ∀ x, qubitState (φ x) (blockSet u S x) * qubitState (φ x) (blockSet u S x) =
      (c x : ℂ) • qubitState (φ x) (blockSet u S x)) :
    qubitState (blockProduct u φ) S * qubitState (blockProduct u φ) S =
      ((∏ x, c x : ℝ) : ℂ) • qubitState (blockProduct u φ) S := by
  apply operatorExtension_injective S
  rw [operatorExtension_mul, operatorExtension_smul]
  apply ext_of_mulVec_single
  intro d
  rw [single_eq_blockProduct u d, ← mulVec_mulVec, operatorExtension_qubitState_blockProduct,
    operatorExtension_qubitState_blockProduct, smul_mulVec,
    operatorExtension_qubitState_blockProduct, Complex.ofReal_prod, ← blockProduct_smul]
  congr 1
  funext x
  rw [mulVec_mulVec, ← operatorExtension_mul, h x, operatorExtension_smul, smul_mulVec]

end B0122
