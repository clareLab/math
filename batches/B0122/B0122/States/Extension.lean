module

public import B0077.Entropy.StrongSubadditivity
public import B0122.Spectral.Eigenvector
public import B0077.States.Reduced
public import B0122.Statements.Main

@[expose] public section

namespace B0122

open B0077 hiding ampliation
open Matrix
open scoped Kronecker

theorem IsHermitian.cfc_congr {n : Type*} [Fintype n] [DecidableEq n] {A B : Matrix n n ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (h : A = B) (f : ℝ → ℝ) :
    hA.cfc f = hB.cfc f := by
  subst h
  rfl

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def operatorExtension (S : Finset ι)
    (O : Matrix ({i // i ∈ S} → Fin 2) ({i // i ∈ S} → Fin 2) ℂ) :
    Matrix (ι → Fin 2) (ι → Fin 2) ℂ :=
  fun c c' =>
    if (Equiv.piEquivPiSubtypeProd (· ∈ S) (fun _ => Fin 2) c).2 =
        (Equiv.piEquivPiSubtypeProd (· ∈ S) (fun _ => Fin 2) c').2 then
      O (Equiv.piEquivPiSubtypeProd (· ∈ S) (fun _ => Fin 2) c).1
        (Equiv.piEquivPiSubtypeProd (· ∈ S) (fun _ => Fin 2) c').1
    else 0

noncomputable abbrev qubitState (ψ : (ι → Fin 2) → ℂ) (S : Finset ι) :
    Matrix ({i // i ∈ S} → Fin 2) ({i // i ∈ S} → Fin 2) ℂ :=
  reducedState (D := fun _ => 2) ψ S

noncomputable def replicaOverlap (ψ : (ι → Fin 2) → ℂ) (S T : Finset ι) (a b : ℝ) : ℂ :=
  star ψ ⬝ᵥ (operatorExtension S (matrixRpow (qubitState ψ S) a) *ᵥ
    (operatorExtension T (matrixRpow (qubitState ψ T) b) *ᵥ ψ))

theorem renyiOverlap_eq_replicaOverlap {k : ℕ} {Λ : Finset Site} (ψ : Configuration k Λ → ℂ)
    (A B C : Finset Site) (a b : ℝ) :
    renyiOverlap ψ A B C a b =
      replicaOverlap ψ (qubitsOn k Λ (A ∪ B)) (qubitsOn k Λ (B ∪ C)) a b :=
  rfl

theorem operatorExtension_eq_ampliation (S : Finset ι)
    (O : Matrix ({i // i ∈ S} → Fin 2) ({i // i ∈ S} → Fin 2) ℂ) :
    operatorExtension S O =
      B0077.ampliation (Equiv.piEquivPiSubtypeProd (· ∈ S) (fun _ => Fin 2)) O := by
  ext c c'
  simp only [operatorExtension, B0077.ampliation_apply, submatrix_apply, kroneckerMap_apply]
  split_ifs with h
  · rw [h, one_apply_eq, mul_one]
  · rw [one_apply_ne h, mul_zero]

theorem isHermitian_operatorExtension (S : Finset ι)
    {O : Matrix ({i // i ∈ S} → Fin 2) ({i // i ∈ S} → Fin 2) ℂ} (hO : O.IsHermitian) :
    (operatorExtension S O).IsHermitian := by
  rw [operatorExtension_eq_ampliation, B0077.ampliation_apply]
  refine IsHermitian.submatrix ?_ _
  rw [IsHermitian, conjTranspose_kronecker, hO.eq, conjTranspose_one]

theorem operatorExtension_cfc (S : Finset ι)
    {O : Matrix ({i // i ∈ S} → Fin 2) ({i // i ∈ S} → Fin 2) ℂ} (hO : O.IsHermitian)
    (f : ℝ → ℝ) :
    operatorExtension S (hO.cfc f) = (isHermitian_operatorExtension S hO).cfc f := by
  have hΦ :
      (B0077.ampliation (Equiv.piEquivPiSubtypeProd (· ∈ S) (fun _ => Fin 2)) O).IsHermitian :=
    operatorExtension_eq_ampliation S O ▸ isHermitian_operatorExtension S hO
  rw [IsHermitian.cfc_congr (isHermitian_operatorExtension S hO) hΦ
      (operatorExtension_eq_ampliation S O) f, IsHermitian.cfc_map_algHom _ hO hΦ f]
  exact operatorExtension_eq_ampliation S _

theorem operatorExtension_matrixRpow_mulVec (S : Finset ι)
    {O : Matrix ({i // i ∈ S} → Fin 2) ({i // i ∈ S} → Fin 2) ℂ} (hO : O.IsHermitian)
    {v : (ι → Fin 2) → ℂ} {μ : ℝ} (h : operatorExtension S O *ᵥ v = (μ : ℂ) • v) (a : ℝ) :
    operatorExtension S (matrixRpow O a) *ᵥ v = ((μ ^ a : ℝ) : ℂ) • v := by
  rw [matrixRpow, hO.cfc_eq, operatorExtension_cfc S hO]
  exact cfc_mulVec_of_mulVec_eq _ h _

theorem isHermitian_qubitState (ψ : (ι → Fin 2) → ℂ) (S : Finset ι) :
    (qubitState ψ S).IsHermitian :=
  (posSemidef_reducedState (D := fun _ => 2) ψ S).1

theorem operatorExtension_qubitState_apply (ψ v : (ι → Fin 2) → ℂ) (S : Finset ι)
    (c : ι → Fin 2) :
    (operatorExtension S (qubitState ψ S) *ᵥ v) c =
      ∑ d : ι → Fin 2, ∑ e : ι → Fin 2,
        if (∀ i, i ∉ S → d i = c i) ∧ (∀ i, i ∈ S → e i = c i) then
          ψ e * star (ψ (S.piecewise d e)) * v d
        else 0 := by
  obtain ⟨E, hE⟩ : ∃ E : (ι → Fin 2) ≃ ({i // i ∈ S} → Fin 2) × ({i // i ∉ S} → Fin 2),
      E = Equiv.piEquivPiSubtypeProd (· ∈ S) (fun _ => Fin 2) := ⟨_, rfl⟩
  have hsymm : ∀ (y : {i // i ∈ S} → Fin 2) (z : {i // i ∉ S} → Fin 2) (i : ι),
      E.symm (y, z) i = if h : i ∈ S then y ⟨i, h⟩ else z ⟨i, h⟩ := by
    intro y z i
    rw [hE]
    rfl
  have hext : ∀ c c' : ι → Fin 2, operatorExtension S (qubitState ψ S) c c' =
      if (E c).2 = (E c').2 then qubitState ψ S (E c).1 (E c').1 else 0 := by
    intro c c'
    rw [hE]
    rfl
  have hρ : ∀ x y, qubitState ψ S x y = ∑ z, ψ (E.symm (x, z)) * star (ψ (E.symm (y, z))) := by
    intro x y
    rw [hE]
    rfl
  obtain ⟨⟨x, w⟩, rfl⟩ := E.symm.surjective c
  have hL : (operatorExtension S (qubitState ψ S) *ᵥ v) (E.symm (x, w)) =
      ∑ y, qubitState ψ S x y * v (E.symm (y, w)) := by
    simp only [mulVec, dotProduct]
    rw [← E.symm.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_eq_single w]
    · rw [hext, Equiv.apply_symm_apply, Equiv.apply_symm_apply, ite_eq_left rfl]
    · intro w' _ hw'
      rw [hext, Equiv.apply_symm_apply, Equiv.apply_symm_apply, ite_eq_right (fun h => hw' h.symm),
        zero_mul]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have hd : ∀ F : (ι → Fin 2) → ℂ,
      (∑ d : ι → Fin 2, if ∀ i, i ∉ S → d i = E.symm (x, w) i then F d else 0) =
        ∑ y, F (E.symm (y, w)) := by
    intro F
    rw [← E.symm.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_eq_single w]
    · rw [ite_eq_left]
      intro i hi
      rw [hsymm, hsymm, dite_eq_right hi, dite_eq_right hi]
    · intro w' _ hw'
      rw [ite_eq_right]
      intro h
      apply hw'
      funext j
      have := h j.1 j.2
      rw [hsymm, hsymm, dite_eq_right j.2, dite_eq_right j.2] at this
      exact this
    · intro h
      exact absurd (Finset.mem_univ _) h
  have he : ∀ F : (ι → Fin 2) → ℂ,
      (∑ e : ι → Fin 2, if ∀ i, i ∈ S → e i = E.symm (x, w) i then F e else 0) =
        ∑ z, F (E.symm (x, z)) := by
    intro F
    rw [← E.symm.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.sum_eq_single x]
    · rw [ite_eq_left]
      intro i hi
      rw [hsymm, hsymm, dite_eq_left hi, dite_eq_left hi]
    · intro y _ hy
      rw [ite_eq_right]
      intro h
      apply hy
      funext j
      have := h j.1 j.2
      rw [hsymm, hsymm, dite_eq_left j.2, dite_eq_left j.2] at this
      exact this
    · intro h
      exact absurd (Finset.mem_univ _) h
  have hpw : ∀ y z, S.piecewise (E.symm (y, w)) (E.symm (x, z)) = E.symm (y, z) := by
    intro y z
    funext i
    simp only [Finset.piecewise, hsymm]
    by_cases hi : i ∈ S <;> simp [hi]
  have hstep : ∀ d : ι → Fin 2, (∑ e : ι → Fin 2, if (∀ i, i ∉ S → d i = E.symm (x, w) i) ∧
        (∀ i, i ∈ S → e i = E.symm (x, w) i) then
          ψ e * star (ψ (S.piecewise d e)) * v d else 0) =
      if ∀ i, i ∉ S → d i = E.symm (x, w) i then
        ∑ e : ι → Fin 2, (if ∀ i, i ∈ S → e i = E.symm (x, w) i then
          ψ e * star (ψ (S.piecewise d e)) * v d else 0) else 0 := by
    intro d
    by_cases h : ∀ i, i ∉ S → d i = E.symm (x, w) i
    · simp only [ite_and, eq_true h, ↓reduceIte]
    · simp only [ite_and, eq_false h, ↓reduceIte, Finset.sum_const_zero]
  rw [hL, Finset.sum_congr rfl fun d _ => hstep d, hd]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [he, hρ, Finset.sum_mul]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [hpw]

end B0122
