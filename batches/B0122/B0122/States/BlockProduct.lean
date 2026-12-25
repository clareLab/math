module

public import B0122.States.Extension

@[expose] public section

namespace B0122

open B0077 hiding ampliation
open Matrix
open scoped ComplexOrder

variable {ι U : Type*} [Fintype ι] [DecidableEq ι] [Fintype U] [DecidableEq U]

def blockRestriction (u : ι → U) (x : U) (c : ι → Fin 2) : {i // u i = x} → Fin 2 :=
  fun j => c j.1

def blockEquiv (u : ι → U) : (ι → Fin 2) ≃ ∀ x : U, {i // u i = x} → Fin 2 where
  toFun c x := blockRestriction u x c
  invFun d i := d (u i) ⟨i, rfl⟩
  left_inv _ := rfl
  right_inv d := by
    funext x j
    obtain ⟨i, rfl⟩ := j
    rfl

noncomputable def blockProduct (u : ι → U) (φ : ∀ x : U, ({i // u i = x} → Fin 2) → ℂ) :
    (ι → Fin 2) → ℂ :=
  fun c => ∏ x, φ x (blockRestriction u x c)

abbrev blockSet (u : ι → U) (S : Finset ι) (x : U) : Finset {i // u i = x} :=
  S.subtype fun i => u i = x

omit [Fintype ι] [DecidableEq ι] [Fintype U] [DecidableEq U] in
theorem blockRestriction_symm (u : ι → U) (d : ∀ x : U, {i // u i = x} → Fin 2) (x : U) :
    blockRestriction u x ((blockEquiv u).symm d) = d x :=
  congrFun ((blockEquiv u).apply_symm_apply d) x

theorem sum_prod_blockRestriction (u : ι → U) (G : ∀ x : U, ({i // u i = x} → Fin 2) → ℂ) :
    ∑ c : ι → Fin 2, ∏ x, G x (blockRestriction u x c) = ∏ x, ∑ d, G x d := by
  rw [← (blockEquiv u).symm.sum_comp]
  simp only [blockRestriction_symm]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]

theorem dotProduct_blockProduct (u : ι → U) (φ ψ : ∀ x : U, ({i // u i = x} → Fin 2) → ℂ) :
    star (blockProduct u φ) ⬝ᵥ blockProduct u ψ = ∏ x, star (φ x) ⬝ᵥ ψ x := by
  simp only [dotProduct, Pi.star_apply, blockProduct, star_prod, ← Finset.prod_mul_distrib]
  exact sum_prod_blockRestriction u fun x d => star (φ x d) * ψ x d

omit [Fintype ι] [Fintype U] in
theorem blockRestriction_piecewise (u : ι → U) (x : U) (S : Finset ι) (d e : ι → Fin 2) :
    blockRestriction u x (S.piecewise d e) =
      (blockSet u S x).piecewise (blockRestriction u x d) (blockRestriction u x e) := by
  funext j
  simp only [blockRestriction, Finset.piecewise, blockSet, Finset.mem_subtype]

omit [Fintype ι] [DecidableEq ι] in
theorem blockProduct_sum {n : U → Type*} [∀ x, Fintype (n x)] [∀ x, DecidableEq (n x)]
    (u : ι → U) (w : ∀ x : U, n x → ({i // u i = x} → Fin 2) → ℂ) :
    blockProduct u (fun x => ∑ k, w x k) =
      ∑ κ : (∀ x, n x), blockProduct u (fun x => w x (κ x)) := by
  funext c
  simp only [blockProduct, Finset.sum_apply]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]

omit [Fintype ι] [DecidableEq ι] [DecidableEq U] in
theorem blockProduct_smul (u : ι → U) (μ : U → ℂ) (w : ∀ x : U, ({i // u i = x} → Fin 2) → ℂ) :
    blockProduct u (fun x => μ x • w x) = (∏ x, μ x) • blockProduct u w := by
  funext c
  simp only [blockProduct, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib]

theorem operatorExtension_qubitState_blockProduct (u : ι → U) (S : Finset ι)
    (φ y : ∀ x : U, ({i // u i = x} → Fin 2) → ℂ) :
    operatorExtension S (qubitState (blockProduct u φ) S) *ᵥ blockProduct u y =
      blockProduct u (fun x => operatorExtension (blockSet u S x)
        (qubitState (φ x) (blockSet u S x)) *ᵥ y x) := by
  funext c
  obtain ⟨H, hH⟩ : ∃ H : ∀ x : U, ({i // u i = x} → Fin 2) → ({i // u i = x} → Fin 2) → ℂ,
      H = fun x d' e' =>
        if (∀ j, j ∉ blockSet u S x → d' j = blockRestriction u x c j) ∧
            (∀ j, j ∈ blockSet u S x → e' j = blockRestriction u x c j) then
          φ x e' * star (φ x ((blockSet u S x).piecewise d' e')) * y x d'
        else 0 := ⟨_, rfl⟩
  have hsum : ∀ d e : ι → Fin 2,
      (if (∀ i, i ∉ S → d i = c i) ∧ (∀ i, i ∈ S → e i = c i) then
        blockProduct u φ e * star (blockProduct u φ (S.piecewise d e)) * blockProduct u y d
      else 0) = ∏ x, H x (blockRestriction u x d) (blockRestriction u x e) := by
    intro d e
    by_cases h : (∀ i, i ∉ S → d i = c i) ∧ (∀ i, i ∈ S → e i = c i)
    · rw [ite_eq_left h]
      have hx : ∀ x, (∀ j, j ∉ blockSet u S x → blockRestriction u x d j =
            blockRestriction u x c j) ∧
          (∀ j, j ∈ blockSet u S x → blockRestriction u x e j = blockRestriction u x c j) :=
        fun x => ⟨fun j hj => h.1 j.1 (by simpa using hj), fun j hj => h.2 j.1 (by simpa using hj)⟩
      have hH' : ∀ x, H x (blockRestriction u x d) (blockRestriction u x e) =
          φ x (blockRestriction u x e) * star (φ x ((blockSet u S x).piecewise
            (blockRestriction u x d) (blockRestriction u x e))) * y x (blockRestriction u x d) := by
        intro x
        rw [hH]
        exact ite_eq_left (hx x)
      rw [Finset.prod_congr rfl fun x _ => hH' x]
      simp only [blockProduct, star_prod, blockRestriction_piecewise, ← Finset.prod_mul_distrib]
    · rw [ite_eq_right h]
      have hx : ∃ x, ¬ ((∀ j, j ∉ blockSet u S x → blockRestriction u x d j =
            blockRestriction u x c j) ∧
          (∀ j, j ∈ blockSet u S x → blockRestriction u x e j = blockRestriction u x c j)) := by
        by_contra hall
        push Not at hall
        apply h
        refine ⟨fun i hi => (hall (u i)).1 ⟨i, rfl⟩ (by simpa using hi),
          fun i hi => (hall (u i)).2 ⟨i, rfl⟩ (by simpa using hi)⟩
      obtain ⟨x, hx⟩ := hx
      refine (Finset.prod_eq_zero (Finset.mem_univ x) ?_).symm
      rw [hH]
      exact ite_eq_right hx
  rw [operatorExtension_qubitState_apply,
    Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun e _ => hsum d e]
  have h1 : ∀ d : ι → Fin 2, ∑ e : ι → Fin 2, ∏ x, H x (blockRestriction u x d)
      (blockRestriction u x e) = ∏ x, ∑ e', H x (blockRestriction u x d) e' := fun d =>
    sum_prod_blockRestriction u fun x e' => H x (blockRestriction u x d) e'
  rw [Finset.sum_congr rfl fun d _ => h1 d,
    sum_prod_blockRestriction u fun x d' => ∑ e', H x d' e']
  simp only [blockProduct, operatorExtension_qubitState_apply, hH]

theorem sum_mulVec_eq {m n κ : Type*} [Fintype n] (s : Finset κ) (M : κ → Matrix m n ℂ)
    (v : n → ℂ) : (∑ k ∈ s, M k) *ᵥ v = ∑ k ∈ s, M k *ᵥ v := by
  ext i
  simp only [mulVec, dotProduct, Matrix.sum_apply, Finset.sum_apply, Finset.sum_mul]
  exact Finset.sum_comm

theorem diagonal_mul_diagonal_single {n : Type*} [Fintype n] [DecidableEq n] (μ : n → ℝ)
    (k : n) :
    diagonal (fun j => (μ j : ℂ)) * diagonal (fun j => if j = k then (1 : ℂ) else 0) =
      (μ k) • diagonal (fun j => if j = k then (1 : ℂ) else 0) := by
  rw [diagonal_mul_diagonal]
  ext i j
  simp only [diagonal_apply, Matrix.smul_apply, Complex.real_smul]
  split_ifs with h1 h2 <;> simp_all

theorem sum_diagonal_single {n : Type*} [Fintype n] [DecidableEq n] :
    ∑ k, diagonal (fun j : n => if j = k then (1 : ℂ) else 0) = 1 := by
  ext i j
  simp [Matrix.sum_apply, diagonal_apply]
  exact (Matrix.one_apply).symm

theorem exists_eigen_decomposition (S : Finset ι)
    {ρ : Matrix ({i // i ∈ S} → Fin 2) ({i // i ∈ S} → Fin 2) ℂ} (hρ : ρ.PosSemidef)
    (v : (ι → Fin 2) → ℂ) :
    ∃ μ : ({i // i ∈ S} → Fin 2) → ℝ, ∃ w : ({i // i ∈ S} → Fin 2) → (ι → Fin 2) → ℂ,
      (∀ k, 0 ≤ μ k) ∧ (∀ k, operatorExtension S ρ *ᵥ w k = (μ k : ℂ) • w k) ∧
        v = ∑ k, w k := by
  obtain ⟨V, hV⟩ : ∃ V : Matrix ({i // i ∈ S} → Fin 2) ({i // i ∈ S} → Fin 2) ℂ,
      V = (hρ.1.eigenvectorUnitary : Matrix _ _ ℂ) := ⟨_, rfl⟩
  have hVV : Vᴴ * V = 1 := by rw [hV]; exact eigenvectorUnitary_conjTranspose_mul hρ.1
  have hVV' : V * Vᴴ = 1 := by rw [hV]; exact eigenvectorUnitary_mul_conjTranspose hρ.1
  have hρeq : ρ = V * diagonal (fun j => (hρ.1.eigenvalues j : ℂ)) * Vᴴ := by
    have h := cfc_eq_conj hρ.1 (fun x => x)
    rw [cfc_id_eq] at h
    rw [hV]
    exact h
  obtain ⟨P, hP⟩ : ∃ P : ({i // i ∈ S} → Fin 2) → Matrix _ _ ℂ,
      P = fun k => V * diagonal (fun j => if j = k then (1 : ℂ) else 0) * Vᴴ := ⟨_, rfl⟩
  have hρP : ∀ k, ρ * P k = (hρ.1.eigenvalues k) • P k := by
    intro k
    rw [show ρ * P k = V * diagonal (fun j => (hρ.1.eigenvalues j : ℂ)) * Vᴴ * P k from
      congrArg (· * P k) hρeq, hP]
    calc V * diagonal (fun j => (hρ.1.eigenvalues j : ℂ)) * Vᴴ *
          (V * diagonal (fun j => if j = k then (1 : ℂ) else 0) * Vᴴ)
        = V * (diagonal (fun j => (hρ.1.eigenvalues j : ℂ)) * (Vᴴ * V) *
          diagonal (fun j => if j = k then (1 : ℂ) else 0)) * Vᴴ := by
          simp only [Matrix.mul_assoc]
      _ = (hρ.1.eigenvalues k) • (V * diagonal (fun j => if j = k then (1 : ℂ) else 0) * Vᴴ) := by
          rw [hVV, Matrix.mul_one, diagonal_mul_diagonal_single, Matrix.mul_smul,
            Matrix.smul_mul]
  have hsumP : ∑ k, P k = 1 := by
    rw [hP]
    simp only
    rw [← Finset.sum_mul, ← Finset.mul_sum, sum_diagonal_single, Matrix.mul_one, hVV']
  refine ⟨hρ.1.eigenvalues, fun k => operatorExtension S (P k) *ᵥ v,
    fun k => hρ.eigenvalues_nonneg k, fun k => ?_, ?_⟩
  · beta_reduce
    rw [mulVec_mulVec, operatorExtension_eq_ampliation S ρ,
      operatorExtension_eq_ampliation S (P k), ← map_mul, hρP, map_smul, smul_mulVec,
      ← operatorExtension_eq_ampliation]
    ext c
    simp [Complex.real_smul]
  · rw [← sum_mulVec_eq]
    simp only [operatorExtension_eq_ampliation]
    rw [← map_sum, hsumP, map_one, one_mulVec]

theorem operatorExtension_matrixRpow_blockProduct (u : ι → U) (S : Finset ι)
    (φ : ∀ x : U, ({i // u i = x} → Fin 2) → ℂ) (a : ℝ) :
    operatorExtension S (matrixRpow (qubitState (blockProduct u φ) S) a) *ᵥ blockProduct u φ =
      blockProduct u (fun x => operatorExtension (blockSet u S x)
        (matrixRpow (qubitState (φ x) (blockSet u S x)) a) *ᵥ φ x) := by
  have hdec : ∀ x : U, ∃ μ : ({j // j ∈ blockSet u S x} → Fin 2) → ℝ,
      ∃ w : ({j // j ∈ blockSet u S x} → Fin 2) → ({i // u i = x} → Fin 2) → ℂ,
        (∀ k, 0 ≤ μ k) ∧ (∀ k, operatorExtension (blockSet u S x)
          (qubitState (φ x) (blockSet u S x)) *ᵥ w k = (μ k : ℂ) • w k) ∧ φ x = ∑ k, w k :=
    fun x => exists_eigen_decomposition (blockSet u S x)
      (posSemidef_reducedState (D := fun _ => 2) (φ x) (blockSet u S x)) (φ x)
  choose μ w hμ hw hφ using hdec
  have hφ' : φ = fun x => ∑ k, w x k := funext hφ
  have heig : ∀ κ : (∀ x : U, {j // j ∈ blockSet u S x} → Fin 2),
      operatorExtension S (qubitState (blockProduct u φ) S) *ᵥ
          blockProduct u (fun x => w x (κ x)) =
        ((∏ x, μ x (κ x) : ℝ) : ℂ) • blockProduct u (fun x => w x (κ x)) := by
    intro κ
    rw [operatorExtension_qubitState_blockProduct]
    simp only [hw]
    rw [blockProduct_smul]
    push_cast
    rfl
  have hpow : ∀ κ : (∀ x : U, {j // j ∈ blockSet u S x} → Fin 2),
      operatorExtension S (matrixRpow (qubitState (blockProduct u φ) S) a) *ᵥ
          blockProduct u (fun x => w x (κ x)) =
        blockProduct u (fun x => operatorExtension (blockSet u S x)
          (matrixRpow (qubitState (φ x) (blockSet u S x)) a) *ᵥ w x (κ x)) := by
    intro κ
    rw [operatorExtension_matrixRpow_mulVec S (isHermitian_qubitState _ S) (heig κ)]
    simp only [operatorExtension_matrixRpow_mulVec _ (isHermitian_qubitState _ _) (hw _ _)]
    rw [blockProduct_smul, ← Real.finsetProd_rpow _ _ (fun x _ => hμ x (κ x))]
    push_cast
    rfl
  have hvec : blockProduct u φ =
      ∑ κ : (∀ x : U, {j // j ∈ blockSet u S x} → Fin 2), blockProduct u (fun x => w x (κ x)) := by
    rw [← blockProduct_sum, ← hφ']
  set M := operatorExtension S (matrixRpow (qubitState (blockProduct u φ) S) a)
  rw [hvec, mulVec_sum, Finset.sum_congr rfl fun κ _ => hpow κ, ← blockProduct_sum u
    (fun x k => operatorExtension (blockSet u S x)
      (matrixRpow (qubitState (φ x) (blockSet u S x)) a) *ᵥ w x k)]
  congr 1
  funext x
  rw [hφ x, mulVec_sum]

theorem dotProduct_mulVec_of_isHermitian {n : Type*} [Fintype n] {A : Matrix n n ℂ}
    (hA : A.IsHermitian) (v w : n → ℂ) : star v ⬝ᵥ (A *ᵥ w) = star (A *ᵥ v) ⬝ᵥ w := by
  rw [dotProduct_mulVec, star_mulVec, hA.eq]

theorem isHermitian_operatorExtension_matrixRpow (ψ : (ι → Fin 2) → ℂ) (S : Finset ι) (a : ℝ) :
    (operatorExtension S (matrixRpow (qubitState ψ S) a)).IsHermitian := by
  refine isHermitian_operatorExtension S ?_
  rw [matrixRpow, (isHermitian_qubitState ψ S).cfc_eq]
  exact IsHermitian.isHermitian_cfc _ _

theorem replicaOverlap_eq_dotProduct (ψ : (ι → Fin 2) → ℂ) (S T : Finset ι) (a b : ℝ) :
    replicaOverlap ψ S T a b =
      star (operatorExtension S (matrixRpow (qubitState ψ S) a) *ᵥ ψ) ⬝ᵥ
        (operatorExtension T (matrixRpow (qubitState ψ T) b) *ᵥ ψ) :=
  dotProduct_mulVec_of_isHermitian (isHermitian_operatorExtension_matrixRpow ψ S a) _ _

theorem replicaOverlap_blockProduct (u : ι → U) (S T : Finset ι)
    (φ : ∀ x : U, ({i // u i = x} → Fin 2) → ℂ) (a b : ℝ) :
    replicaOverlap (blockProduct u φ) S T a b =
      ∏ x, replicaOverlap (φ x) (blockSet u S x) (blockSet u T x) a b := by
  rw [replicaOverlap_eq_dotProduct, operatorExtension_matrixRpow_blockProduct,
    operatorExtension_matrixRpow_blockProduct, dotProduct_blockProduct]
  simp only [replicaOverlap_eq_dotProduct]

end B0122
