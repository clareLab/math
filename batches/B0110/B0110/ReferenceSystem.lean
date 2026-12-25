module

public import B0110.Purification
public import B0042.Commutator

@[expose] public section

namespace B0110

open Matrix B0042 B0042.Statements Statements
open scoped ComplexOrder

noncomputable section

section Generic

variable {X R W : Type} [Fintype X] [Fintype R] [Fintype W]

theorem dotProduct_vec_of_equiv (s : X ≃ R × W) (r : R ≃ W) (B C : Matrix W W ℂ) :
    star (fun x => B (s x).2 (r (s x).1)) ⬝ᵥ (fun x => C (s x).2 (r (s x).1)) =
      (Bᴴ * C).trace := by
  calc star (fun x => B (s x).2 (r (s x).1)) ⬝ᵥ (fun x => C (s x).2 (r (s x).1))
      = ∑ x, star (B (s x).2 (r (s x).1)) * C (s x).2 (r (s x).1) := rfl
    _ = ∑ p : R × W, star (B p.2 (r p.1)) * C p.2 (r p.1) :=
        Equiv.sum_comp s fun p => star (B p.2 (r p.1)) * C p.2 (r p.1)
    _ = ∑ a, ∑ y, star (B y (r a)) * C y (r a) := Fintype.sum_prod_type _
    _ = ∑ w, ∑ y, star (B y w) * C y w := Equiv.sum_comp r fun w => ∑ y, star (B y w) * C y w
    _ = (Bᴴ * C).trace := rfl


theorem sum_mul_star_of_equiv {V' Q V : Type} [Fintype V'] [Fintype Q] [Fintype V]
    (o : V' ≃ R × V) (r : R ≃ Q) (F G : V → Q → ℂ) :
    ∑ v', F (o v').2 (r (o v').1) * star (G (o v').2 (r (o v').1)) =
      ∑ v, ∑ w, F v w * star (G v w) := by
  calc _ = ∑ p : R × V, F p.2 (r p.1) * star (G p.2 (r p.1)) :=
        Equiv.sum_comp o fun p => F p.2 (r p.1) * star (G p.2 (r p.1))
    _ = ∑ a, ∑ v, F v (r a) * star (G v (r a)) := Fintype.sum_prod_type _
    _ = ∑ v, ∑ a, F v (r a) * star (G v (r a)) := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun v _ => Equiv.sum_comp r fun w => F v w * star (G v w)

theorem star_dotProduct_vecMulVec_mulVec (ξ Ψ : X → ℂ) :
    star Ψ ⬝ᵥ (vecMulVec ξ (star ξ) *ᵥ Ψ) = (star Ψ ⬝ᵥ ξ) * (star ξ ⬝ᵥ Ψ) := by
  have h : vecMulVec ξ (star ξ) *ᵥ Ψ = (star ξ ⬝ᵥ Ψ) • ξ := by
    funext x
    simp only [mulVec, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul, Pi.star_apply,
      Finset.sum_mul]
    exact Finset.sum_congr rfl fun y _ => by ring
  rw [h, dotProduct_smul, smul_eq_mul, mul_comm]

theorem trace_submatrix_equiv' {Y : Type} [Fintype Y] (A : Matrix X X ℂ) (e : Y ≃ X) :
    (A.submatrix e e).trace = A.trace :=
  Equiv.sum_comp e fun i => A i i
end Generic

section Reference

variable {κ : Type} [Fintype κ] [DecidableEq κ] {d : κ → ℕ}

def withReference (d : κ → ℕ) : Option κ → ℕ := fun o => o.elim (Fintype.card (Idx d)) d

def liftParties (S : Finset κ) : Finset (Option κ) := S.map Function.Embedding.some

def referenceEquiv (d : κ → ℕ) : Fin (Fintype.card (Idx d)) ≃ Idx d :=
  (Fintype.equivFin (Idx d)).symm

def referenceSplit (d : κ → ℕ) : Idx (withReference d) ≃ Fin (Fintype.card (Idx d)) × Idx d :=
  Equiv.piOptionEquivProd

omit [Fintype κ] [DecidableEq κ] in
theorem not_none_mem_liftParties (S : Finset κ) : none ∉ liftParties S := by
  intro h
  obtain ⟨a, _, ha⟩ := Finset.mem_map.1 h
  simp at ha

omit [Fintype κ] [DecidableEq κ] in
theorem some_mem_liftParties {S : Finset κ} {i : κ} : some i ∈ liftParties S ↔ i ∈ S :=
  Finset.mem_map' Function.Embedding.some

def liftInEquiv (S : Finset κ) : IdxIn (withReference d) (liftParties S) ≃ IdxIn d S where
  toFun u i := u ⟨some i.1, some_mem_liftParties.2 i.2⟩
  invFun w o :=
    match o with
    | ⟨none, h⟩ => absurd h (not_none_mem_liftParties S)
    | ⟨some i, h⟩ => w ⟨i, some_mem_liftParties.1 h⟩
  left_inv u := by
    funext o
    rcases o with ⟨_ | i, h⟩
    · exact absurd h (not_none_mem_liftParties S)
    · rfl
  right_inv w := rfl

def liftOutEquiv (S : Finset κ) :
    IdxOut (withReference d) (liftParties S) ≃ Fin (Fintype.card (Idx d)) × IdxOut d S where
  toFun v := (v ⟨none, not_none_mem_liftParties S⟩,
    fun i => v ⟨some i.1, fun h => i.2 (some_mem_liftParties.1 h)⟩)
  invFun p o :=
    match o with
    | ⟨none, _⟩ => p.1
    | ⟨some i, h⟩ => p.2 ⟨i, fun hi => h (some_mem_liftParties.2 hi)⟩
  left_inv v := by
    funext o
    rcases o with ⟨_ | i, h⟩ <;> rfl
  right_inv p := rfl

theorem referenceSplit_join (S : Finset κ) (u : IdxIn (withReference d) (liftParties S))
    (v : IdxOut (withReference d) (liftParties S)) :
    referenceSplit d (join (liftParties S) u v) =
      ((liftOutEquiv S v).1, join S (liftInEquiv S u) (liftOutEquiv S v).2) := by
  refine Prod.ext ?_ (funext fun a => ?_)
  · show join (liftParties S) u v none = v ⟨none, not_none_mem_liftParties S⟩
    dsimp only [join]
    exact dite_eq_right (not_none_mem_liftParties S)
  · show join (liftParties S) u v (some a) = join S (liftInEquiv S u) (liftOutEquiv S v).2 a
    dsimp only [join]
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd (some_mem_liftParties.1 h1) h2
    · exact absurd (some_mem_liftParties.2 h2) h1
    · rfl

def referenceVector (B : Matrix (Idx d) (Idx d) ℂ) : Idx (withReference d) → ℂ := fun x =>
  B (referenceSplit d x).2 (referenceEquiv d (referenceSplit d x).1)

theorem referenceVector_join (S : Finset κ) (B : Matrix (Idx d) (Idx d) ℂ)
    (u : IdxIn (withReference d) (liftParties S)) (v : IdxOut (withReference d) (liftParties S)) :
    referenceVector B (join (liftParties S) u v) =
      B (join S (liftInEquiv S u) (liftOutEquiv S v).2)
        (referenceEquiv d (liftOutEquiv S v).1) := by
  unfold referenceVector
  rw [referenceSplit_join]

theorem dotProduct_referenceVector (B C : Matrix (Idx d) (Idx d) ℂ) :
    star (referenceVector B) ⬝ᵥ referenceVector C = (Bᴴ * C).trace :=
  dotProduct_vec_of_equiv (referenceSplit d) (referenceEquiv d) B C

theorem reducedMat_referenceVector (S : Finset κ) (B : Matrix (Idx d) (Idx d) ℂ) :
    reducedMat (idxEquiv (liftParties S)) (referenceVector B) =
      (reducedMatrix S (B * Bᴴ)).submatrix (liftInEquiv S) (liftInEquiv S) := by
  ext u u'
  show ∑ v, referenceVector B (join (liftParties S) u v) *
      star (referenceVector B (join (liftParties S) u' v)) =
    ∑ v, ∑ w, B (join S (liftInEquiv S u) v) w * star (B (join S (liftInEquiv S u') v) w)
  simp only [referenceVector_join]
  calc _ = ∑ p : Fin (Fintype.card (Idx d)) × IdxOut d S,
        B (join S (liftInEquiv S u) p.2) (referenceEquiv d p.1) *
          star (B (join S (liftInEquiv S u') p.2) (referenceEquiv d p.1)) :=
        Equiv.sum_comp (liftOutEquiv S) fun p =>
          B (join S (liftInEquiv S u) p.2) (referenceEquiv d p.1) *
            star (B (join S (liftInEquiv S u') p.2) (referenceEquiv d p.1))
    _ = ∑ a, ∑ v, B (join S (liftInEquiv S u) v) (referenceEquiv d a) *
          star (B (join S (liftInEquiv S u') v) (referenceEquiv d a)) := Fintype.sum_prod_type _
    _ = ∑ v, ∑ a, B (join S (liftInEquiv S u) v) (referenceEquiv d a) *
          star (B (join S (liftInEquiv S u') v) (referenceEquiv d a)) := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun v _ => Equiv.sum_comp (referenceEquiv d) fun w =>
          B (join S (liftInEquiv S u) v) w * star (B (join S (liftInEquiv S u') v) w)

def liftMatrix (M : Matrix (Idx d) (Idx d) ℂ) :
    Matrix (Idx (withReference d)) (Idx (withReference d)) ℂ := fun x y =>
  if (referenceSplit d x).1 = (referenceSplit d y).1 then
    M (referenceSplit d x).2 (referenceSplit d y).2 else 0

theorem liftMatrix_mulVec (M B : Matrix (Idx d) (Idx d) ℂ) :
    liftMatrix M *ᵥ referenceVector B = referenceVector (M * B) := by
  funext x
  calc (liftMatrix M *ᵥ referenceVector B) x
      = ∑ y, liftMatrix M x y * referenceVector B y := rfl
    _ = ∑ p : Fin (Fintype.card (Idx d)) × Idx d, liftMatrix M x ((referenceSplit d).symm p) *
          B p.2 (referenceEquiv d p.1) := by
        rw [← Equiv.sum_comp (referenceSplit d).symm]
        refine Finset.sum_congr rfl fun p _ => ?_
        simp only [referenceVector, Equiv.apply_symm_apply]
    _ = ∑ a, ∑ y, liftMatrix M x ((referenceSplit d).symm (a, y)) *
          B y (referenceEquiv d a) := Fintype.sum_prod_type _
    _ = ∑ y, M (referenceSplit d x).2 y * B y (referenceEquiv d (referenceSplit d x).1) := by
        rw [Finset.sum_eq_single (referenceSplit d x).1]
        · refine Finset.sum_congr rfl fun y _ => ?_
          simp [liftMatrix]
        · intro a _ ha
          refine Finset.sum_eq_zero fun y _ => ?_
          simp [liftMatrix, Ne.symm ha]
        · intro h
          exact absurd (Finset.mem_univ _) h
    _ = referenceVector (M * B) x := rfl

theorem tensorOne_liftParties (S : Finset κ) (A : Matrix (IdxIn d S) (IdxIn d S) ℂ) :
    tensorOne (liftParties S) (A.submatrix (liftInEquiv S) (liftInEquiv S)) =
      liftMatrix (tensorOne S A) := by
  ext x y
  have hin : ∀ z, liftInEquiv S (projIn (liftParties S) z) = projIn S (referenceSplit d z).2 :=
    fun z => rfl
  have hout : ∀ z, liftOutEquiv S (projOut (liftParties S) z) =
      ((referenceSplit d z).1, projOut S (referenceSplit d z).2) := fun z => rfl
  have hiff : projOut (liftParties S) x = projOut (liftParties S) y ↔
      (referenceSplit d x).1 = (referenceSplit d y).1 ∧
        projOut S (referenceSplit d x).2 = projOut S (referenceSplit d y).2 := by
    rw [← (liftOutEquiv S).apply_eq_iff_eq, hout, hout, Prod.mk.injEq]
  simp only [tensorOne, liftMatrix, submatrix_apply, hin]
  by_cases h1 : (referenceSplit d x).1 = (referenceSplit d y).1 <;>
    by_cases h2 : projOut S (referenceSplit d x).2 = projOut S (referenceSplit d y).2 <;>
    simp [hiff, h1, h2]

theorem isHermitian_reducedMatrix (S : Finset κ) {ρ : Matrix (Idx d) (Idx d) ℂ}
    (hρ : ρ.IsHermitian) : (reducedMatrix S ρ).IsHermitian := by
  ext u u'
  simp only [conjTranspose_apply, reducedMatrix, star_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← conjTranspose_apply, hρ.eq]

theorem eigval_eq_eigenvalues (S : Finset κ) (ψ : Idx d → ℂ) :
    eigval S ψ = eigenvalues (reshape S ψ * (reshape S ψ)ᴴ) :=
  (eigenvalues_of_isHermitian (isHermitian_mul_conjTranspose_self (reshape S ψ))).symm

theorem logReduced_eq_matrixLog (S : Finset κ) (ψ : Idx d → ℂ) :
    logReduced S ψ = matrixLog (reshape S ψ * (reshape S ψ)ᴴ) :=
  (matrixFunction_of_isHermitian (fun x => (Real.log x : ℂ))
    (isHermitian_mul_conjTranspose_self (reshape S ψ))).symm

theorem reshape_mul_referenceVector (S : Finset κ) {ρ : Matrix (Idx d) (Idx d) ℂ}
    (hρ : ρ.PosSemidef) :
    reshape (liftParties S) (referenceVector (matrixSqrt ρ)) *
        (reshape (liftParties S) (referenceVector (matrixSqrt ρ)))ᴴ =
      (reducedMatrix S ρ).submatrix (liftInEquiv S) (liftInEquiv S) := by
  have h := reducedMat_referenceVector S (matrixSqrt ρ)
  rw [(isHermitian_matrixSqrt ρ).eq, matrixSqrt_mul_self hρ] at h
  exact h

theorem logReduced_referenceVector (S : Finset κ) {ρ : Matrix (Idx d) (Idx d) ℂ}
    (hρ : ρ.PosSemidef) :
    logReduced (liftParties S) (referenceVector (matrixSqrt ρ)) =
      (matrixLog (reducedMatrix S ρ)).submatrix (liftInEquiv S) (liftInEquiv S) := by
  rw [logReduced_eq_matrixLog, reshape_mul_referenceVector S hρ]
  exact matrixFunction_submatrix _ _ _

theorem sum_eigval_referenceVector (S : Finset κ) {ρ : Matrix (Idx d) (Idx d) ℂ}
    (hρ : ρ.PosSemidef) (g : ℝ → ℝ) :
    ∑ j, g (eigval (liftParties S) (referenceVector (matrixSqrt ρ)) j) =
      ∑ j, g (eigenvalues (reducedMatrix S ρ) j) := by
  rw [eigval_eq_eigenvalues, reshape_mul_referenceVector S hρ]
  have hH : (reducedMatrix S ρ).IsHermitian := isHermitian_reducedMatrix S hρ.isHermitian
  exact sum_eigenvalues_eq_of_charpoly_eq (hH.submatrix _) hH (charpoly_submatrix _ _) g


theorem entropy_referenceVector (S : Finset κ) {ρ : Matrix (Idx d) (Idx d) ℂ}
    (hρ : ρ.PosSemidef) :
    entropy (liftParties S) (referenceVector (matrixSqrt ρ)) =
      vonNeumannEntropy (reducedMatrix S ρ) :=
  sum_eigval_referenceVector S hρ Real.negMulLog

theorem sum_eigval_referenceVector_mul (S : Finset κ) (B : Matrix (Idx d) (Idx d) ℂ)
    (g : ℝ → ℝ) :
    ∑ j, g (eigval (liftParties S) (referenceVector B) j) =
      ∑ j, g (eigenvalues (reducedMatrix S (B * Bᴴ)) j) := by
  rw [eigval_eq_eigenvalues]
  have h : reshape (liftParties S) (referenceVector B) *
      (reshape (liftParties S) (referenceVector B))ᴴ =
      (reducedMatrix S (B * Bᴴ)).submatrix (liftInEquiv S) (liftInEquiv S) :=
    reducedMat_referenceVector S B
  rw [h]
  have hH := isHermitian_reducedMatrix S (isHermitian_mul_conjTranspose_self B)
  exact sum_eigenvalues_eq_of_charpoly_eq (hH.submatrix _) hH (charpoly_submatrix _ _) g

theorem exists_eigenvalue_of_eigval (S : Finset κ) {ρ : Matrix (Idx d) (Idx d) ℂ}
    (hρ : ρ.PosSemidef) (j : IdxIn (withReference d) (liftParties S)) :
    ∃ k, eigenvalues (reducedMatrix S ρ) k =
      eigval (liftParties S) (referenceVector (matrixSqrt ρ)) j := by
  rw [eigval_eq_eigenvalues, reshape_mul_referenceVector S hρ]
  have hH : (reducedMatrix S ρ).IsHermitian := isHermitian_reducedMatrix S hρ.isHermitian
  exact exists_eigenvalue_eq_of_charpoly_eq (hH.submatrix _) hH (charpoly_submatrix _ _) j

theorem card_liftParties (S : Finset κ) :
    Fintype.card (IdxIn (withReference d) (liftParties S)) = Fintype.card (IdxIn d S) :=
  Fintype.card_congr (liftInEquiv S)

theorem flow_eq_tensorOne (X : Finset κ) (ψ : Idx d → ℂ) (t : ℝ) :
    flow X ψ t = tensorOne X (matrixFunction (fun x => Complex.exp (Complex.I * t * Real.log x))
      (reshape X ψ * (reshape X ψ)ᴴ)) *ᵥ ψ := by
  funext x
  rw [tensorOne_mulVec, matrixFunction_of_isHermitian _ (isHermitian_mul_conjTranspose_self _)]
  simp only [flow, eigval, eigvec, Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply,
    Pi.star_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun j _ => by ring

theorem flow_referenceVector (X : Finset κ) {ρ : Matrix (Idx d) (Idx d) ℂ} (hρ : ρ.PosSemidef)
    (t : ℝ) :
    flow (liftParties X) (referenceVector (matrixSqrt ρ)) t =
      referenceVector (tensorOne X (matrixFunction
        (fun x => Complex.exp (Complex.I * t * Real.log x)) (reducedMatrix X ρ)) *
          matrixSqrt ρ) := by
  rw [flow_eq_tensorOne, reshape_mul_referenceVector X hρ, matrixFunction_submatrix,
    tensorOne_liftParties, liftMatrix_mulVec]

theorem entropy_flow_referenceVector (X Y : Finset κ) {ρ : Matrix (Idx d) (Idx d) ℂ}
    (hρ : ρ.PosSemidef) (t : ℝ) :
    entropy (liftParties Y) (flow (liftParties X) (referenceVector (matrixSqrt ρ)) t) =
      vonNeumannEntropy (reducedMatrix Y (mixedModularFlow X ρ t)) := by
  have hm : tensorOne X (matrixFunction (fun x => Complex.exp (Complex.I * t * Real.log x))
        (reducedMatrix X ρ)) * matrixSqrt ρ *
      (tensorOne X (matrixFunction (fun x => Complex.exp (Complex.I * t * Real.log x))
        (reducedMatrix X ρ)) * matrixSqrt ρ)ᴴ = mixedModularFlow X ρ t := by
    unfold mixedModularFlow
    rw [conjTranspose_mul, (isHermitian_matrixSqrt ρ).eq, ← Matrix.mul_assoc,
      Matrix.mul_assoc _ (matrixSqrt ρ) (matrixSqrt ρ), matrixSqrt_mul_self hρ]
  rw [flow_referenceVector X hρ t]
  unfold entropy vonNeumannEntropy
  rw [sum_eigval_referenceVector_mul, hm]

theorem modularCommutator_referenceVector (X Y : Finset κ) {ρ : Matrix (Idx d) (Idx d) ℂ}
    (hρ : ρ.PosSemidef) :
    modularCommutator (liftParties X) (liftParties Y) (referenceVector (matrixSqrt ρ)) =
      mixedModularCommutator X Y ρ := by
  rw [modularCommutator_eq, logReduced_referenceVector X hρ, logReduced_referenceVector Y hρ,
    tensorOne_liftParties, tensorOne_liftParties]
  simp only [liftMatrix_mulVec, dotProduct_referenceVector, (isHermitian_matrixSqrt ρ).eq]
  unfold mixedModularCommutator
  congr 1
  set A := tensorOne X (matrixLog (reducedMatrix X ρ))
  set B := tensorOne Y (matrixLog (reducedMatrix Y ρ))
  set R := matrixSqrt ρ
  have hR : R * R = ρ := matrixSqrt_mul_self hρ
  have h1 : (R * (B * (A * R))).trace = (B * A * ρ).trace := by
    rw [trace_mul_comm, ← hR]
    simp only [Matrix.mul_assoc]
  have h2 : (R * (A * (B * R))).trace = (A * B * ρ).trace := by
    rw [trace_mul_comm, ← hR]
    simp only [Matrix.mul_assoc]
  have h3 : ((A * ρ - ρ * A) * B).trace = (B * A * ρ).trace - (A * B * ρ).trace := by
    rw [Matrix.sub_mul, Matrix.trace_sub, trace_mul_comm (A * ρ) B, Matrix.mul_assoc ρ A B,
      trace_mul_comm ρ (A * B)]
    simp only [Matrix.mul_assoc]
  rw [h1, h2, h3]

def referenceSplitPow (d : κ → ℕ) (n : ℕ) :
    (Fin n → Idx (withReference d)) ≃ (Fin n → Fin (Fintype.card (Idx d))) × (Fin n → Idx d) :=
  (Equiv.piCongrRight fun _ => referenceSplit d).trans (Equiv.arrowProdEquivProdArrow _ _ _)

def referenceEquivPow (d : κ → ℕ) (n : ℕ) :
    (Fin n → Fin (Fintype.card (Idx d))) ≃ (Fin n → Idx d) :=
  Equiv.piCongrRight fun _ => referenceEquiv d

def referenceVectorPow {n : ℕ} (B : Matrix (Fin n → Idx d) (Fin n → Idx d) ℂ) :
    (Fin n → Idx (withReference d)) → ℂ := fun x =>
  B (referenceSplitPow d n x).2 (referenceEquivPow d n (referenceSplitPow d n x).1)

theorem dotProduct_referenceVectorPow {n : ℕ} (B C : Matrix (Fin n → Idx d) (Fin n → Idx d) ℂ) :
    star (referenceVectorPow B) ⬝ᵥ referenceVectorPow C = (Bᴴ * C).trace :=
  dotProduct_vec_of_equiv (referenceSplitPow d n) (referenceEquivPow d n) B C

theorem tensorPow_referenceVector (C : Matrix (Idx d) (Idx d) ℂ) (n : ℕ) :
    tensorPow (referenceVector C) n = referenceVectorPow (tensorPower C n) := rfl

def liftInEquivPow (S : Finset κ) (n : ℕ) :
    (Fin n → IdxIn (withReference d) (liftParties S)) ≃ (Fin n → IdxIn d S) :=
  Equiv.piCongrRight fun _ => liftInEquiv S

def liftOutEquivPow (S : Finset κ) (n : ℕ) :
    (Fin n → IdxOut (withReference d) (liftParties S)) ≃
      (Fin n → Fin (Fintype.card (Idx d))) × (Fin n → IdxOut d S) :=
  (Equiv.piCongrRight fun _ => liftOutEquiv S).trans (Equiv.arrowProdEquivProdArrow _ _ _)

theorem marginal_referenceVectorPow (S : Finset κ) {n : ℕ}
    (B : Matrix (Fin n → Idx d) (Fin n → Idx d) ℂ) :
    marginal (liftParties S) (vecMulVec (referenceVectorPow B) (star (referenceVectorPow B))) =
      (marginal S (B * Bᴴ)).submatrix (liftInEquivPow S n) (liftInEquivPow S n) := by
  ext u u'
  have hj : ∀ (w : Fin n → IdxIn (withReference d) (liftParties S))
      (v : Fin n → IdxOut (withReference d) (liftParties S)),
      referenceVectorPow B (fun k => join (liftParties S) (w k) (v k)) =
        B (fun k => join S (liftInEquivPow S n w k) ((liftOutEquivPow S n v).2 k))
          (referenceEquivPow d n (liftOutEquivPow S n v).1) := by
    intro w v
    have e1 : (fun k => (referenceSplit d (join (liftParties S) (w k) (v k))).2) =
        fun k => join S (liftInEquivPow S n w k) ((liftOutEquivPow S n v).2 k) :=
      funext fun k => congrArg Prod.snd (referenceSplit_join S (w k) (v k))
    have e2 : (fun k => referenceEquiv d (referenceSplit d (join (liftParties S) (w k) (v k))).1) =
        referenceEquivPow d n (liftOutEquivPow S n v).1 :=
      funext fun k => congrArg (fun p => referenceEquiv d p.1) (referenceSplit_join S (w k) (v k))
    show B (fun k => (referenceSplit d (join (liftParties S) (w k) (v k))).2)
      (fun k => referenceEquiv d (referenceSplit d (join (liftParties S) (w k) (v k))).1) = _
    rw [e1, e2]
  rw [submatrix_apply]
  simp only [marginal, vecMulVec_apply, Pi.star_apply, Matrix.mul_apply, conjTranspose_apply]
  simp only [hj]
  exact sum_mul_star_of_equiv (liftOutEquivPow S n) (referenceEquivPow d n)
    (fun v w => B (fun k => join S (liftInEquivPow S n u k) (v k)) w)
    (fun v w => B (fun k => join S (liftInEquivPow S n u' k) (v k)) w)

theorem marginalBound_of_eq_submatrix {κ₂ : Type} [Fintype κ₂] [DecidableEq κ₂] {d₂ : κ₂ → ℕ}
    {S : Finset κ} {S₂ : Finset κ₂} {n : ℕ} {σ : Matrix (Fin n → Idx d) (Fin n → Idx d) ℂ}
    {σ₂ : Matrix (Fin n → Idx d₂) (Fin n → Idx d₂) ℂ}
    (e : (Fin n → IdxIn d₂ S₂) ≃ (Fin n → IdxIn d S))
    (h : marginal S₂ σ₂ = (marginal S σ).submatrix e e) {R : ℝ} (hb : MarginalBound S σ R) :
    MarginalBound S₂ σ₂ R := by
  unfold MarginalBound at hb ⊢
  rw [h]
  rcases hb with hb | hb
  · left
    rw [submatrix_mul_equiv, trace_submatrix_equiv']
    exact hb
  · right
    convert hb.submatrix e using 1
    ext i j
    simp [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply]
end Reference

end

end B0110
