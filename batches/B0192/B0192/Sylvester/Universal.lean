module

public import B0192.Sylvester.FractionField
public import B0192.Sylvester.FullSubmatrix
public import Mathlib.Algebra.Field.Shrink
public import Mathlib.Algebra.Ring.Shrink

@[expose] public section

noncomputable section

universe u

namespace B0192

open Matrix LinearRepresentation

variable {R : Type*} [Ring R]

theorem inverse_mem_subfield {D : Type*} [DivisionRing D] (K : Subfield D) {ι : Type*}
    [Fintype ι] [DecidableEq ι] {M : Matrix ι ι D} (hM : IsUnit M) (h : ∀ i j, M i j ∈ K)
    (i j : ι) : Ring.inverse M i j ∈ K := by
  let M' : Matrix ι ι K := of fun i j => ⟨M i j, h i j⟩
  have hmap : M'.map K.subtype = M := by
    ext
    rfl
  have hM' : IsUnit M' := by
    rw [isUnit_iff_mulVec_injective]
    intro v hv
    have h1 : M *ᵥ (fun k => (v k : D)) = 0 := by
      funext k
      have h2 := congrArg (fun w : K => (w : D)) (congrFun hv k)
      simp only [mulVec, dotProduct, Pi.zero_apply] at h2 ⊢
      rw [← hmap]
      simpa using h2
    have h2 := (isUnit_iff_mulVec_injective.1 hM) _ h1
    funext k
    exact Subtype.ext (congrFun h2 k)
  have hinv : Ring.inverse M = (Ring.inverse M').map K.subtype := by
    have h3 : M * (Ring.inverse M').map K.subtype = 1 := by
      rw [← hmap, ← Matrix.map_mul, Ring.mul_inverse_cancel M' hM',
        Matrix.map_one _ (map_zero _) (map_one _)]
    calc Ring.inverse M = Ring.inverse M * (M * (Ring.inverse M').map K.subtype) := by
          rw [h3, mul_one]
      _ = _ := Ring.inverse_mul_cancel_left M _ hM
  rw [hinv]
  exact (Ring.inverse M' i j).2

theorem columnRank_map_le_innerRank {E : Type*} [DivisionRing E] (g : R →+* E) {ι κ : Type*}
    [Fintype ι] [Fintype κ] (A : Matrix ι κ R) : columnRank (A.map g) ≤ innerRank A := by
  obtain ⟨r, P, Q, hr, h⟩ := exists_eq_mul_innerRank A
  calc columnRank (A.map g) = columnRank (P.map g * Q.map g) := by rw [h, Matrix.map_mul]
    _ ≤ columnRank (P.map g) := columnRank_mul_le_left _ _
    _ ≤ Fintype.card (Fin r) := columnRank_le_card _
    _ = innerRank A := by rw [Fintype.card_fin, hr]

theorem columnRank_add_le_of_mul_eq_zero {D : Type*} [DivisionRing D] {ι κ μ : Type*}
    [Fintype ι] [Fintype κ] [Fintype μ] {A : Matrix ι μ D} {B : Matrix μ κ D} (h : A * B = 0) :
    columnRank A + columnRank B ≤ Fintype.card μ := by
  classical
  have hle : LinearMap.range (mulVecRight B) ≤ LinearMap.ker (mulVecRight A) := by
    rintro _ ⟨v, rfl⟩
    rw [LinearMap.mem_ker, mulVecRight_apply, mulVecRight_apply, mulVec_mulVec, h, zero_mulVec]
  have h1 := LinearMap.finrank_range_add_finrank_ker (mulVecRight A)
  have h2 := Submodule.finrank_mono hle
  rw [finrank_pi_opposite] at h1
  rw [columnRank_eq_finrank_range, columnRank_eq_finrank_range]
  omega

namespace LinearRepresentation

abbrev withVectors (ρ : LinearRepresentation R) (l r : ρ.ι → R) : LinearRepresentation R where
  ι := ρ.ι
  matrix := ρ.matrix
  left := l
  right := r

end LinearRepresentation

namespace FieldOfFractions

variable (hR : IsSylvesterDomain R)

open Classical in
instance : Inv (FieldOfFractions hR) :=
  ⟨fun q => if h : (Quotient.out q).1.IsValueZero then 0
    else mk hR (Quotient.out q).1.bordered (isFull_bordered h)⟩

theorem mk_out (q : FieldOfFractions hR) :
    mk hR (Quotient.out q).1 (Quotient.out q).2 = q :=
  Quotient.out_eq q

theorem inv_eq_of_not {q : FieldOfFractions hR} (h : ¬(Quotient.out q).1.IsValueZero) :
    q⁻¹ = mk hR (Quotient.out q).1.bordered (isFull_bordered h) :=
  dite_eq_right h

theorem inv_eq_of {q : FieldOfFractions hR} (h : (Quotient.out q).1.IsValueZero) :
    q⁻¹ = 0 :=
  dite_eq_left h

theorem zero_ne_one : (0 : FieldOfFractions hR) ≠ 1 := fun h => by
  have := hR.1
  exact not_isValueZero_ofElement hR one_ne_zero ((mk_eq_zero_iff hR _).1 h.symm)

theorem mk_mul_bordered (x : FullRepresentation R) (hz : ¬x.1.IsValueZero) :
    mk hR x.1 x.2 * mk hR x.1.bordered (isFull_bordered hz) = 1 :=
  mk_eq_mk hR _ _ (isValueZero_mul_bordered_sub_one _)

theorem mul_inv_cancel (q : FieldOfFractions hR) (hq : q ≠ 0) : q * q⁻¹ = 1 := by
  have hz : ¬(Quotient.out q).1.IsValueZero := fun h =>
    hq (by rw [← mk_out hR q]; exact (mk_eq_zero_iff hR _).2 h)
  rw [inv_eq_of_not hR hz]
  have h := mk_mul_bordered hR (Quotient.out q) hz
  rwa [mk_out] at h

theorem inv_zero : (0 : FieldOfFractions hR)⁻¹ = 0 :=
  inv_eq_of hR ((mk_eq_zero_iff hR _).1 (mk_out hR 0))

instance : DivisionRing (FieldOfFractions hR) where
  __ := (inferInstance : Ring (FieldOfFractions hR))
  inv := Inv.inv
  exists_pair_ne := ⟨0, 1, zero_ne_one hR⟩
  mul_inv_cancel := mul_inv_cancel hR
  inv_zero := inv_zero hR
  nnqsmul := _
  qsmul := _

theorem mk_eq_of_mul_eq {ρ σ : LinearRepresentation R} (hρ : ρ.IsFull) (hσ : σ.IsFull)
    (P Q : Matrix ρ.ι σ.ι R) (h₁ : ρ.matrix * P = Q * σ.matrix) (h₂ : Q *ᵥ σ.right = ρ.right)
    (h₃ : ρ.left ᵥ* P = σ.left) : mk hR ρ hρ = mk hR σ hσ :=
  mk_eq_mk hR hρ hσ (equivalent_of_mul_eq P Q h₁ h₂ h₃)

def toField : R →+* FieldOfFractions hR where
  toFun r := mk hR (ofElement r) (isFull_ofElement hR r)
  map_one' := rfl
  map_mul' r s := by
    show _ = mk hR _ _ * mk hR _ _
    rw [mk_mul]
    let P : Matrix (Unit ⊕ Unit) Unit R := fromRows (of fun _ _ => s) 1
    let Q : Matrix (Unit ⊕ Unit) Unit R := fromRows 0 1
    refine (mk_eq_of_mul_eq hR _ _ P Q ?_ ?_ ?_).symm
    · ext (u | u) v <;> simp [P, Q, Matrix.mul_apply, Fintype.sum_sum_type]
    · ext (u | u) <;> simp [Q, mulVec, dotProduct]
    · ext v
      simp [P, vecMul, dotProduct, Fintype.sum_sum_type]
  map_zero' := by
    show _ = mk hR empty isFull_empty
    refine (mk_eq_of_mul_eq hR isFull_empty _ (0 : Matrix Empty Unit R) 0 ?_ ?_ ?_).symm
    · ext i j
      exact i.elim
    · ext i
      exact i.elim
    · ext v
      simp [vecMul, dotProduct]
  map_add' r s := by
    show _ = mk hR _ _ + mk hR _ _
    rw [mk_add]
    let P : Matrix (Unit ⊕ Unit) Unit R := of fun _ _ => 1
    refine (mk_eq_of_mul_eq hR _ _ P P ?_ ?_ ?_).symm
    · ext (u | u) v <;> simp [P, Matrix.mul_apply, Fintype.sum_sum_type]
    · ext (u | u) <;> simp [P, mulVec, dotProduct]
    · ext v
      simp [P, vecMul, dotProduct, Fintype.sum_sum_type]

theorem toField_apply (r : R) : toField hR r = mk hR (ofElement r) (isFull_ofElement hR r) :=
  rfl

theorem toField_injective : Function.Injective (toField hR) := by
  have := hR.1
  refine (injective_iff_map_eq_zero _).2 fun r hr => ?_
  by_contra h
  exact not_isValueZero_ofElement hR h ((mk_eq_zero_iff hR _).1 hr)

section Vectors

variable {ρ : LinearRepresentation R} (hρ : ρ.IsFull)
include hρ

theorem isFull_withVectors (l r : ρ.ι → R) : (ρ.withVectors l r).IsFull :=
  hρ

theorem mk_withVectors_add_left (l l' r : ρ.ι → R) :
    mk hR (ρ.withVectors (l + l') r) (isFull_withVectors hρ _ _) =
      mk hR (ρ.withVectors l r) (isFull_withVectors hρ _ _) +
        mk hR (ρ.withVectors l' r) (isFull_withVectors hρ _ _) := by
  rw [mk_add]
  let P : Matrix (ρ.ι ⊕ ρ.ι) ρ.ι R := fromRows 1 1
  refine (mk_eq_of_mul_eq hR _ _ P P ?_ ?_ ?_).symm
  · ext (i | i) j <;>
      simp [P, withVectors, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
  · ext (i | i) <;> simp [P, withVectors, mulVec, dotProduct, Matrix.one_apply]
  · ext j
    simp [P, withVectors, vecMul, dotProduct, Fintype.sum_sum_type, Matrix.one_apply]

theorem mk_withVectors_smul_left (c : R) (l r : ρ.ι → R) :
    mk hR (ρ.withVectors (fun k => c * l k) r) (isFull_withVectors hρ _ _) =
      toField hR c * mk hR (ρ.withVectors l r) (isFull_withVectors hρ _ _) := by
  rw [toField_apply, mk_mul]
  let P : Matrix (Unit ⊕ ρ.ι) ρ.ι R := fromRows (of fun _ j => l j) 1
  let Q : Matrix (Unit ⊕ ρ.ι) ρ.ι R := fromRows 0 1
  refine (mk_eq_of_mul_eq hR _ _ P Q ?_ ?_ ?_).symm
  · ext (u | i) j <;>
      simp [P, Q, withVectors, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
  · ext (u | i) <;> simp [Q, withVectors, mulVec, dotProduct, Matrix.one_apply]
  · ext j
    simp [P, withVectors, vecMul, dotProduct, Fintype.sum_sum_type, Matrix.one_apply]

theorem mk_withVectors_zero_left (r : ρ.ι → R) :
    mk hR (ρ.withVectors 0 r) (isFull_withVectors hρ _ _) = 0 := by
  show _ = mk hR empty isFull_empty
  refine (mk_eq_of_mul_eq hR (σ := ρ.withVectors 0 r) isFull_empty (isFull_withVectors hρ _ _)
    (0 : Matrix Empty ρ.ι R) 0 ?_ ?_ ?_).symm
  · ext i j
    exact i.elim
  · ext i
    exact i.elim
  · ext j
    simp [vecMul, dotProduct]

theorem mk_withVectors_add_right (l r r' : ρ.ι → R) :
    mk hR (ρ.withVectors l (r + r')) (isFull_withVectors hρ _ _) =
      mk hR (ρ.withVectors l r) (isFull_withVectors hρ _ _) +
        mk hR (ρ.withVectors l r') (isFull_withVectors hρ _ _) := by
  rw [mk_add]
  let P : Matrix ρ.ι (ρ.ι ⊕ ρ.ι) R := fromCols 1 1
  refine mk_eq_of_mul_eq hR _ _ P P ?_ ?_ ?_
  · ext i (j | j) <;>
      simp [P, withVectors, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
  · ext i
    simp [P, withVectors, mulVec, dotProduct, Fintype.sum_sum_type, Matrix.one_apply]
  · ext (j | j) <;> simp [P, withVectors, vecMul, dotProduct, Matrix.one_apply]

theorem mk_withVectors_smul_right (c : R) (l r : ρ.ι → R) :
    mk hR (ρ.withVectors l (fun k => r k * c)) (isFull_withVectors hρ _ _) =
      mk hR (ρ.withVectors l r) (isFull_withVectors hρ _ _) * toField hR c := by
  rw [toField_apply, mk_mul]
  let P : Matrix ρ.ι (ρ.ι ⊕ Unit) R := fromCols 1 0
  let Q : Matrix ρ.ι (ρ.ι ⊕ Unit) R := fromCols 1 (of fun i _ => r i * c)
  refine mk_eq_of_mul_eq hR _ _ P Q ?_ ?_ ?_
  · ext i (j | u) <;>
      simp [P, Q, withVectors, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
  · ext i
    simp [Q, withVectors, mulVec, dotProduct, Fintype.sum_sum_type, Matrix.one_apply]
  · ext (j | u) <;> simp [P, withVectors, vecMul, dotProduct, Matrix.one_apply]

theorem mk_withVectors_zero_right (l : ρ.ι → R) :
    mk hR (ρ.withVectors l 0) (isFull_withVectors hρ _ _) = 0 := by
  show _ = mk hR empty isFull_empty
  refine mk_eq_of_mul_eq hR (ρ := ρ.withVectors l 0) (isFull_withVectors hρ _ _) isFull_empty
    (0 : Matrix ρ.ι Empty R) 0 ?_ ?_ ?_
  · ext i j
    exact j.elim
  · ext i
    simp [withVectors]
  · ext j
    exact j.elim

theorem mk_withVectors_eq_sum_left (l r : ρ.ι → R) :
    mk hR (ρ.withVectors l r) (isFull_withVectors hρ _ _) =
      ∑ k, toField hR (l k) *
        mk hR (ρ.withVectors (Pi.single k 1) r) (isFull_withVectors hρ _ _) := by
  classical
  have key : ∀ s : Finset ρ.ι,
      mk hR (ρ.withVectors (∑ k ∈ s, fun j => l k * (Pi.single k (1 : R) : ρ.ι → R) j) r)
        (isFull_withVectors hρ _ _) =
      ∑ k ∈ s, toField hR (l k) *
        mk hR (ρ.withVectors (Pi.single k 1) r) (isFull_withVectors hρ _ _) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simpa using mk_withVectors_zero_left hR hρ r
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, mk_withVectors_add_left hR hρ, ih,
        mk_withVectors_smul_left hR hρ]
  have hl : l = ∑ k, fun j => l k * (Pi.single k (1 : R) : ρ.ι → R) j := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hl]
  exact key Finset.univ

theorem mk_withVectors_eq_sum_right (l r : ρ.ι → R) :
    mk hR (ρ.withVectors l r) (isFull_withVectors hρ _ _) =
      ∑ k, mk hR (ρ.withVectors l (Pi.single k 1)) (isFull_withVectors hρ _ _) *
        toField hR (r k) := by
  classical
  have key : ∀ s : Finset ρ.ι,
      mk hR (ρ.withVectors l (∑ k ∈ s, fun j => (Pi.single k (1 : R) : ρ.ι → R) j * r k))
        (isFull_withVectors hρ _ _) =
      ∑ k ∈ s, mk hR (ρ.withVectors l (Pi.single k 1)) (isFull_withVectors hρ _ _) *
        toField hR (r k) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simpa using mk_withVectors_zero_right hR hρ l
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, mk_withVectors_add_right hR hρ, ih,
        mk_withVectors_smul_right hR hρ]
  have hr : r = ∑ k, fun j => (Pi.single k (1 : R) : ρ.ι → R) j * r k := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hr]
  exact key Finset.univ

theorem mk_withVectors_row (i j : ρ.ι) :
    mk hR (ρ.withVectors (fun k => ρ.matrix i k) (Pi.single j 1)) (isFull_withVectors hρ _ _) =
      if i = j then 1 else 0 := by
  classical
  have h : mk hR (ρ.withVectors (fun k => ρ.matrix i k) (Pi.single j 1))
      (isFull_withVectors hρ _ _) = toField hR (if i = j then 1 else 0) := by
    rw [toField_apply]
    refine mk_eq_mk hR _ _ (isValueZero_of_left_eq (Sum.elim (Pi.single i 1)
      (fun _ => -(if i = j then 1 else 0))) ?_ ?_)
    · ext (k | u)
      · simp [withVectors, vecMul, dotProduct, Fintype.sum_sum_type, Pi.single_apply]
      · simp [withVectors, vecMul, dotProduct, Fintype.sum_sum_type]
    · rcases eq_or_ne i j with rfl | hij
      · simp [withVectors, dotProduct, Fintype.sum_sum_type, Pi.single_apply]
      · simp [withVectors, dotProduct, Fintype.sum_sum_type, Pi.single_apply, hij, hij.symm]
  rw [h]
  split_ifs <;> simp

def inverseMatrix : Matrix ρ.ι ρ.ι (FieldOfFractions hR) :=
  of fun i j => mk hR (ρ.withVectors (Pi.single i 1) (Pi.single j 1)) (isFull_withVectors hρ _ _)

theorem map_mul_inverseMatrix : ρ.matrix.map (toField hR) * inverseMatrix hR hρ = 1 := by
  classical
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply, ← mk_withVectors_row hR hρ i j,
    mk_withVectors_eq_sum_left hR hρ]
  rfl

theorem isUnit_map : IsUnit (ρ.matrix.map (toField hR)) := by
  classical
  have hX : IsUnit (inverseMatrix hR hρ) := by
    rw [isUnit_iff_mulVec_injective]
    intro v hv
    have := congrArg (fun w => ρ.matrix.map (toField hR) *ᵥ w) hv
    simpa [mulVec_mulVec, map_mul_inverseMatrix hR hρ] using this
  obtain ⟨u, hu⟩ := hX
  have : ρ.matrix.map (toField hR) = ↑u⁻¹ := by
    calc ρ.matrix.map (toField hR) = ρ.matrix.map (toField hR) * (↑u * ↑u⁻¹) := by
          rw [Units.mul_inv, mul_one]
      _ = ↑u⁻¹ := by rw [← mul_assoc, hu, map_mul_inverseMatrix hR hρ, one_mul]
  rw [this]
  exact Units.isUnit _

theorem inverse_map : Ring.inverse (ρ.matrix.map (toField hR)) = inverseMatrix hR hρ := by
  calc Ring.inverse (ρ.matrix.map (toField hR)) =
      Ring.inverse (ρ.matrix.map (toField hR)) *
        (ρ.matrix.map (toField hR) * inverseMatrix hR hρ) := by
        rw [map_mul_inverseMatrix hR hρ, mul_one]
    _ = _ := Ring.inverse_mul_cancel_left _ _ (isUnit_map hR hρ)

theorem mk_eq_value : mk hR ρ hρ = ρ.value (toField hR) := by
  classical
  have h1 : mk hR ρ hρ = mk hR (ρ.withVectors ρ.left ρ.right) (isFull_withVectors hρ _ _) := rfl
  rw [h1, mk_withVectors_eq_sum_left hR hρ, value, inverse_map hR hρ]
  simp only [dotProduct, mulVec, Function.comp_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mk_withVectors_eq_sum_right hR hρ]
  rfl

end Vectors

theorem isEpic : Subfield.closure (Set.range (toField hR)) = ⊤ := by
  classical
  refine eq_top_iff.2 fun q _ => ?_
  refine induction_on hR q fun ρ hρ => ?_
  rw [mk_eq_value hR hρ, value]
  refine Subfield.sum_mem _ fun i _ => Subfield.mul_mem _
    (Subfield.subset_closure ⟨_, rfl⟩) ?_
  refine Subfield.sum_mem _ fun j _ => Subfield.mul_mem _ ?_
    (Subfield.subset_closure ⟨_, rfl⟩)
  exact inverse_mem_subfield (Subfield.closure (Set.range (toField hR))) (isUnit_map hR hρ)
    (fun a b => Subfield.subset_closure ⟨ρ.matrix a b, rfl⟩) i j

theorem isUnit_map_of_innerRank_eq {n : ℕ} {A : Matrix (Fin n) (Fin n) R}
    (hA : innerRank A = n) : IsUnit (A.map (toField hR)) :=
  isUnit_map hR (ρ := ⟨Fin n, A, 0, 0⟩) (by
    show innerRank A = Fintype.card (Fin n)
    rw [Fintype.card_fin, hA])

theorem columnRank_map_toField {m n : ℕ} (A : Matrix (Fin m) (Fin n) R) :
    columnRank (A.map (toField hR)) = innerRank A := by
  classical
  refine le_antisymm (columnRank_map_le_innerRank _ A) ?_
  obtain ⟨e, g, h⟩ := hR.exists_full_submatrix A
  have h1 := columnRank_of_isUnit (isUnit_map_of_innerRank_eq hR h)
  rw [Fintype.card_fin] at h1
  calc innerRank A = columnRank ((A.submatrix e g).map (toField hR)) := h1.symm
    _ = columnRank ((A.map (toField hR)).submatrix e g) := by rw [Matrix.submatrix_map]
    _ ≤ columnRank (A.map (toField hR)) := columnRank_submatrix_le _ _ _

theorem exists_fin (q : FieldOfFractions hR) :
    ∃ (n : ℕ) (A : Matrix (Fin n) (Fin n) R) (l r : Fin n → R)
      (h : (⟨Fin n, A, l, r⟩ : LinearRepresentation R).IsFull), mk hR _ h = q := by
  refine induction_on hR q fun ρ hρ => ?_
  let e := Fintype.equivFin ρ.ι
  have hfull : (⟨Fin (Fintype.card ρ.ι), ρ.matrix.submatrix e.symm e.symm, ρ.left ∘ e.symm,
      ρ.right ∘ e.symm⟩ : LinearRepresentation R).IsFull := by
    show innerRank (ρ.matrix.submatrix e.symm e.symm) = Fintype.card (Fin (Fintype.card ρ.ι))
    rw [innerRank_submatrix_equiv, Fintype.card_fin]
    exact hρ
  refine ⟨_, _, _, _, hfull, mk_eq_mk hR _ _ (equivalent_of_equiv e ?_ ?_ ?_)⟩
  · intro a b
    simp
  · intro a
    simp
  · intro a
    simp

end FieldOfFractions

open FieldOfFractions

theorem sylvesterUniversal : SylvesterUniversal.{u} := by
  intro R _ hR
  classical
  let F := FieldOfFractions hR
  let g : (Σ n : ℕ, Matrix (Fin n) (Fin n) R × (Fin n → R) × (Fin n → R)) → F := fun x =>
    if h : (⟨Fin x.1, x.2.1, x.2.2.1, x.2.2.2⟩ : LinearRepresentation R).IsFull then
      mk hR _ h else 0
  have hg : Function.Surjective g := by
    intro q
    obtain ⟨n, A, l, r, h, hq⟩ := exists_fin hR q
    exact ⟨⟨n, A, l, r⟩, by simp only [g, dite_eq_left h, hq]⟩
  have : Small.{u} F := small_of_surjective hg
  let ψ : F ≃+* Shrink.{u} F := (Shrink.ringEquiv F).symm
  let i : DivRep R := ⟨Shrink.{u} F, ψ.toRingHom.comp (toField hR)⟩
  have hrank : ∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) R),
      rightRank (A.map i.map) = innerRank A := by
    intro m n A
    show rightRank (A.map (ψ.toRingHom.comp (toField hR))) = innerRank A
    rw [RingHom.coe_comp, ← Matrix.map_map, rightRank_eq_columnRank, columnRank_map,
      columnRank_map_toField]
  refine ⟨i, ⟨?_, ?_, fun j m n A => ?_⟩, hrank⟩
  · exact ψ.injective.comp (toField_injective hR)
  · have hle : Subfield.closure (Set.range (toField hR)) ≤
        (Subfield.closure (Set.range i.map)).comap ψ.toRingHom := by
      refine Subfield.closure_le.2 ?_
      rintro _ ⟨r, rfl⟩
      exact Subfield.subset_closure ⟨r, rfl⟩
    rw [isEpic hR] at hle
    refine eq_top_iff.2 fun y _ => ?_
    have := hle (Subfield.mem_top (ψ.symm y))
    simpa using this
  · rw [hrank, rightRank_eq_columnRank]
    exact columnRank_map_le_innerRank _ A

theorem sylvesterCharacterization : SylvesterCharacterization.{u} := by
  intro R _
  refine ⟨fun hR => ?_, fun ⟨i, hi⟩ => ⟨?_, fun m n p A B h => ?_⟩⟩
  · obtain ⟨i, -, hi⟩ := sylvesterUniversal R hR
    exact ⟨i, hi⟩
  · by_contra hR
    rw [not_nontrivial_iff_subsingleton] at hR
    have h1 := hi 1 1 1
    rw [Matrix.map_one _ (map_zero _) (map_one _), rightRank_eq_columnRank, columnRank_one,
      Subsingleton.elim (1 : Matrix (Fin 1) (Fin 1) R) 0, innerRank_zero] at h1
    simp at h1
  · rw [← hi, ← hi, rightRank_eq_columnRank, rightRank_eq_columnRank]
    have := columnRank_add_le_of_mul_eq_zero (A := A.map i.map) (B := B.map i.map)
      (by rw [← Matrix.map_mul, h, Matrix.map_zero _ (map_zero _)])
    simpa using this

end B0192
