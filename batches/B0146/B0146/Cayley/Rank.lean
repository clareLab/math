module

public import B0080.Cayley.Matrix
public import B0146.Cayley.Construction
public import B0146.GroupRing.Component
public import B0146.GroupRing.RowColumn
public import B0146.Heisenberg.Zeta

@[expose] public section

namespace B0146

open MonoidAlgebra TensorHeisenbergGroup

open B0080 (regularMatrix adjoint selectionMatrix)

noncomputable section

theorem algebraMap_mul_mul_algebraMap {Q : Type*} [Group Q] (a b : ZMod 2)
    (x : MonoidAlgebra (ZMod 2) Q) :
    algebraMap (ZMod 2) (MonoidAlgebra (ZMod 2) Q) a * x *
      algebraMap (ZMod 2) (MonoidAlgebra (ZMod 2) Q) b = (a * b) • x := by
  rw [mul_assoc, ← Algebra.commutes, ← mul_assoc, ← map_mul, ← Algebra.smul_def]

theorem transpose_mul_mul_apply {R X P : Type*} [Semiring R] [Fintype X]
    (W : Matrix X P R) (N : Matrix X X R) (h h' : P) :
    (W.transpose * N * W) h h' = ∑ x, ∑ x', W x h * N x x' * W x' h' := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  exact Finset.sum_comm

theorem rank_regularMatrix_mul_mul_of_inverse {k Q T P : Type*} [Field k] [Group Q] [Fintype Q]
    [Fintype T] [Fintype P] (X : Matrix T P (MonoidAlgebra k Q))
    (X' : Matrix P T (MonoidAlgebra k Q))
    (Z : Matrix P T (MonoidAlgebra k Q)) (Z' : Matrix T P (MonoidAlgebra k Q)) [DecidableEq P]
    (hX : X' * X = 1) (hZ : Z * Z' = 1) (R : Matrix P P (MonoidAlgebra k Q)) :
    (regularMatrix (X * R * Z)).rank = (regularMatrix R).rank := by
  refine le_antisymm ?_ ?_
  · rw [B0080.regularMatrix_mul, B0080.regularMatrix_mul]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  · have e : R = X' * (X * R * Z) * Z' := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hX, Matrix.one_mul, Matrix.mul_assoc, hZ,
        Matrix.mul_one]
    conv_lhs => rw [e]
    rw [B0080.regularMatrix_mul, B0080.regularMatrix_mul]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

section Points

variable {I J : Type*} [DecidableEq I] [DecidableEq J]

theorem single_one_injective {X : Type*} [DecidableEq X] {i i' : X}
    (h : (Pi.single i 1 : X → ZMod 2) = Pi.single i' 1) : i = i' := by
  by_contra hne
  have h' := congrFun h i
  rw [Pi.single_eq_same, Pi.single_eq_of_ne hne] at h'
  exact one_ne_zero h'

theorem single_one_ne_zero {X : Type*} [DecidableEq X] (i : X) :
    (Pi.single i 1 : X → ZMod 2) ≠ 0 := by
  intro h
  have h' := congrFun h i
  rw [Pi.single_eq_same, Pi.zero_apply] at h'
  exact one_ne_zero h'

theorem single_single_injective {i i' : I} {j j' : J}
    (h : (Pi.single i (Pi.single j 1 : J → ZMod 2) : I → J → ZMod 2) =
      Pi.single i' (Pi.single j' 1)) : i = i' ∧ j = j' := by
  have hi : i = i' := by
    by_contra hne
    have h' := congrFun (congrFun h i) j
    rw [Pi.single_eq_same, Pi.single_eq_same, Pi.single_eq_of_ne hne] at h'
    simp at h'
  subst hi
  have h' := congrFun h i
  rw [Pi.single_eq_same, Pi.single_eq_same] at h'
  exact ⟨rfl, single_one_injective h'⟩

theorem single_single_ne_zero (i : I) (j : J) :
    (Pi.single i (Pi.single j 1 : J → ZMod 2) : I → J → ZMod 2) ≠ 0 := by
  intro h
  have h' := congrFun (congrFun h i) j
  rw [Pi.single_eq_same, Pi.single_eq_same] at h'
  simp at h'

abbrev BlockIndex (I J : Type*) := (I ⊕ J) ⊕ Option ((I × J) ⊕ (I × J))

def blockPoint : BlockIndex I J → TensorHeisenbergGroup I J
  | Sum.inl (Sum.inl i) => singleX i
  | Sum.inl (Sum.inr j) => singleY j
  | Sum.inr none => 1
  | Sum.inr (some (Sum.inl p)) => singleZ p.1 p.2
  | Sum.inr (some (Sum.inr p)) => singleXY p.1 p.2

theorem blockPoint_injective : Function.Injective (blockPoint (I := I) (J := J)) := by
  intro a b h
  have hx := congrArg TensorHeisenbergGroup.x h
  have hy := congrArg TensorHeisenbergGroup.y h
  have hz := congrArg TensorHeisenbergGroup.z h
  rcases a with (i | j) | _ | (p | p) <;> rcases b with (i' | j') | _ | (p' | p') <;>
    simp only [blockPoint, singleX, singleY, singleZ, singleXY, one_x, one_y,
      one_z_eq] at hx hy hz <;>
    first
    | rfl
    | exact absurd hx (single_one_ne_zero _)
    | exact absurd hx.symm (single_one_ne_zero _)
    | exact absurd hy (single_one_ne_zero _)
    | exact absurd hy.symm (single_one_ne_zero _)
    | exact absurd hz (single_single_ne_zero _ _)
    | exact absurd hz.symm (single_single_ne_zero _ _)
    | rw [single_one_injective hx]
    | rw [single_one_injective hy]
    | rw [Prod.ext (single_single_injective hz).1 (single_single_injective hz).2]
    | rw [Prod.ext (single_one_injective hx) (single_one_injective hy)]

variable [Fintype I] [Fintype J]

def zetaRows : Matrix (BlockIndex I J) (TensorHeisenbergGroup I J) (ZMod 2) :=
  Matrix.of fun x h => zeta (blockPoint x).coordinates h.coordinates

def zetaRowsInverse : Matrix (TensorHeisenbergGroup I J) (BlockIndex I J) (ZMod 2) :=
  zetaMatrix (I := I) (J := J) *
    (selectionMatrix (R := ZMod 2) (blockPoint (I := I) (J := J))).transpose

theorem zetaRows_eq :
    (zetaRows (I := I) (J := J)) =
      selectionMatrix (R := ZMod 2) (blockPoint (I := I) (J := J)) *
        zetaMatrix (I := I) (J := J) := by
  refine Matrix.ext fun x h => ?_
  rw [Matrix.mul_apply]
  simp [zetaRows, selectionMatrix, zetaMatrix]

theorem zetaRows_mul_inverse :
    (zetaRows (I := I) (J := J)) * (zetaRowsInverse (I := I) (J := J)) = 1 := by
  rw [zetaRows_eq, zetaRowsInverse, Matrix.mul_assoc,
    ← Matrix.mul_assoc (zetaMatrix (I := I) (J := J)), zetaMatrix_mul_self, Matrix.one_mul,
    B0080.selectionMatrix_mul_transpose blockPoint_injective]

theorem inverse_transpose_mul_transpose :
    (zetaRowsInverse (I := I) (J := J)).transpose *
      (zetaRows (I := I) (J := J)).transpose = 1 := by
  rw [← Matrix.transpose_mul, zetaRows_mul_inverse, Matrix.transpose_one]

end Points

section Blocks

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

def rowColumnMatrix {R : Type*} [Add R] [Zero R] (c d : I → J → R) (τ : R) :
    Matrix (Option ((I × J) ⊕ (I × J))) (Option ((I × J) ⊕ (I × J))) R :=
  Matrix.of fun o o' => match o, o' with
    | none, none => τ
    | none, some (Sum.inl p) => c p.1 p.2 + d p.1 p.2
    | none, some (Sum.inr p) => c p.1 p.2
    | some (Sum.inl p), none => c p.1 p.2 + d p.1 p.2
    | some (Sum.inr p), none => d p.1 p.2
    | some _, some _ => 0

theorem rank_regularMatrix_rowColumnMatrix {Q : Type*} [Group Q] [Fintype Q] [DecidableEq Q]
    (c d : I → J → MonoidAlgebra (ZMod 2) Q) (τ : MonoidAlgebra (ZMod 2) Q) (i₀ : I) (j₀ : J)
    (hc : c i₀ j₀ = 1) (hd : d i₀ j₀ = 1) :
    (regularMatrix (rowColumnMatrix c d τ)).rank = 2 * Fintype.card Q := by
  refine rank_regularMatrix_of_row_column (α := none) (β := some (Sum.inr (i₀, j₀)))
    (by simp) _ ?_ ?_ ?_
  · rintro (_ | r) (_ | c') hr hc'
    · exact absurd rfl hr
    · exact absurd rfl hr
    · exact absurd rfl hc'
    · rcases r with r | r <;> rcases c' with c' | c' <;> rfl
  · exact hc
  · exact hd

def cayleyBlockMatrix {Q : Type*} [Group Q] (CQ : Matrix I J (MonoidAlgebra (ZMod 2) Q))
    (τ : MonoidAlgebra (ZMod 2) Q) :
    Matrix (BlockIndex I J) (BlockIndex I J) (MonoidAlgebra (ZMod 2) Q) :=
  Matrix.fromBlocks (Matrix.fromBlocks 0 CQ (adjoint CQ) 0) 0 0
    (rowColumnMatrix CQ (fun i j => mapDomain (·⁻¹) (CQ i j)) τ)

theorem rank_regularMatrix_cayleyBlockMatrix {Q : Type*} [Group Q] [Fintype Q] [DecidableEq Q]
    (CQ : Matrix I J (MonoidAlgebra (ZMod 2) Q)) (τ : MonoidAlgebra (ZMod 2) Q) (i₀ : I) (j₀ : J)
    (h1 : CQ i₀ j₀ = 1) :
    (regularMatrix (cayleyBlockMatrix CQ τ)).rank =
      2 * (regularMatrix CQ).rank + 2 * Fintype.card Q := by
  rw [cayleyBlockMatrix, B0080.rank_regularMatrix_fromBlocks_zero_zero,
    B0080.rank_regularMatrix_fromBlocks_zero_diagonal, B0080.rank_regularMatrix_adjoint, two_mul,
    rank_regularMatrix_rowColumnMatrix _ _ τ i₀ j₀ h1]
  rw [h1, one_def, mapDomain_single, inv_one]

end Blocks

section Formula

variable {G : Type*} [Group G] {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]
  [DecidableEq J] {Q : Type*} [Group Q] [Fintype Q] [DecidableEq Q]
  (C : Matrix I J (MonoidAlgebra (ZMod 2) G)) (T : Finset G) (Φ : G →* Q)

omit [Fintype Q] [DecidableEq Q] in
theorem mapDomain_prodMap_pairingElement :
    mapDomain (Φ.prodMap (MonoidHom.id (TensorHeisenbergGroup I J))) (pairingElement C) =
      ∑ π : TensorHeisenbergGroup I J, ∑ i, ∑ j,
        π.z i j • mapDomain (fun g => (Φ g, π)) (C i j) := by
  simp only [pairingElement, B0080.mapDomain_finsetSum, MonoidAlgebra.mapDomain_smul,
    mapDomain_mapDomain]
  rfl

omit [Fintype Q] [DecidableEq Q] in
theorem component_map_pairingElement (ρ : TensorHeisenbergGroup I J) :
    component (mapDomain (Φ.prodMap (MonoidHom.id (TensorHeisenbergGroup I J)))
      (pairingElement C)) ρ = ∑ i, ∑ j, ρ.z i j • mapDomain Φ (C i j) := by
  rw [mapDomain_prodMap_pairingElement]
  simp only [component_sum, component_smul, component_mapDomain_pair, smul_ite, smul_zero]
  rw [Finset.sum_eq_single ρ]
  · simp
  · intro b _ hb
    simp [hb]
  · intro h
    exact absurd (Finset.mem_univ _) h

omit [Fintype Q] [DecidableEq Q] in
theorem component_map_inv_pairingElement (ρ : TensorHeisenbergGroup I J) :
    component (mapDomain (Φ.prodMap (MonoidHom.id (TensorHeisenbergGroup I J)))
      (mapDomain (·⁻¹) (pairingElement C))) ρ =
      ∑ i, ∑ j, (ρ⁻¹).z i j • mapDomain (·⁻¹) (mapDomain Φ (C i j)) := by
  have h : mapDomain (Φ.prodMap (MonoidHom.id (TensorHeisenbergGroup I J)))
      (mapDomain (·⁻¹) (pairingElement C)) =
      mapDomain (·⁻¹) (mapDomain (Φ.prodMap (MonoidHom.id (TensorHeisenbergGroup I J)))
        (pairingElement C)) := by
    rw [mapDomain_mapDomain, mapDomain_mapDomain]
    congr 1
    funext γ
    exact map_inv _ γ
  rw [h, component_mapDomain_inv, component_map_pairingElement]
  simp only [B0080.mapDomain_finsetSum, MonoidAlgebra.mapDomain_smul]

omit [Fintype Q] [DecidableEq Q] in
theorem component_map_sum_single (ρ : TensorHeisenbergGroup I J) :
    component (mapDomain (Φ.prodMap (MonoidHom.id (TensorHeisenbergGroup I J)))
      (∑ t ∈ T, ∑ π : TensorHeisenbergGroup I J, single (t, π) (1 : ZMod 2))) ρ =
      ∑ t ∈ T, single (Φ t) (1 : ZMod 2) := by
  simp only [B0080.mapDomain_finsetSum, mapDomain_single, MonoidHom.coe_prodMap, Prod.map_apply,
    MonoidHom.id_apply, component_sum, component_single]
  simp

omit [Fintype Q] [DecidableEq Q] in
theorem component_map_cayleyElement (ρ : TensorHeisenbergGroup I J) :
    component (mapDomain (Φ.prodMap (MonoidHom.id (TensorHeisenbergGroup I J)))
      (cayleyElement C T)) ρ =
      ∑ i, ∑ j, ρ.z i j • mapDomain Φ (C i j) +
        ∑ i, ∑ j, (ρ⁻¹).z i j • mapDomain (·⁻¹) (mapDomain Φ (C i j)) +
          ∑ t ∈ T, single (Φ t) (1 : ZMod 2) := by
  rw [cayleyElement, mapDomain_add, mapDomain_add, component_add, component_add,
    component_map_pairingElement, component_map_inv_pairingElement, component_map_sum_single]

omit [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] in
theorem z_mul_inv (h h' : TensorHeisenbergGroup I J) (i : I) (j : J) :
    (h * h'⁻¹).z i j = h.z i j + h'.z i j + h'.x i * h'.y j + h.x i * h'.y j := by
  simp only [mul_z, inv_z, inv_y]
  ring

omit [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] in
theorem z_inv_mul_inv (h h' : TensorHeisenbergGroup I J) (i : I) (j : J) :
    ((h * h'⁻¹)⁻¹).z i j = h.z i j + h'.z i j + h.x i * h.y j + h.y j * h'.x i := by
  simp only [inv_z, mul_z, mul_x, mul_y, inv_x, inv_y, Pi.add_apply]
  linear_combination (h'.x i * h'.y j + h.x i * h'.y j) * two_eq_zero_zmod_two

omit [Fintype Q] [DecidableEq Q] in
theorem productRegularMatrix_apply (h h' : TensorHeisenbergGroup I J) :
    productRegularMatrix (mapDomain (Φ.prodMap (MonoidHom.id (TensorHeisenbergGroup I J)))
      (cayleyElement C T)) h h' =
      ∑ i, ∑ j, ((h.z i j + h'.z i j + h'.x i * h'.y j + h.x i * h'.y j) • mapDomain Φ (C i j) +
        (h.z i j + h'.z i j + h.x i * h.y j + h.y j * h'.x i) •
          mapDomain (·⁻¹) (mapDomain Φ (C i j))) +
        ∑ t ∈ T, single (Φ t) (1 : ZMod 2) := by
  rw [productRegularMatrix, Matrix.of_apply, component_map_cayleyElement]
  simp only [z_mul_inv, z_inv_mul_inv, Finset.sum_add_distrib]

omit [Fintype Q] [DecidableEq Q] in
theorem productRegularMatrix_eq :
    productRegularMatrix (mapDomain (Φ.prodMap (MonoidHom.id (TensorHeisenbergGroup I J)))
      (cayleyElement C T)) =
      ((zetaRows (I := I) (J := J)).map
        (algebraMap (ZMod 2) (MonoidAlgebra (ZMod 2) Q))).transpose *
        cayleyBlockMatrix (C.map (mapDomain Φ)) (∑ t ∈ T, single (Φ t) (1 : ZMod 2)) *
        (zetaRows (I := I) (J := J)).map
          (algebraMap (ZMod 2) (MonoidAlgebra (ZMod 2) Q)) := by
  refine Matrix.ext fun h h' => ?_
  rw [productRegularMatrix_apply, transpose_mul_mul_apply]
  simp only [Fintype.sum_sum_type, Fintype.sum_option, cayleyBlockMatrix,
    Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
    Matrix.fromBlocks_apply₂₂, Matrix.zero_apply,
    rowColumnMatrix, Matrix.of_apply, B0080.adjoint, Matrix.map_apply,
    zetaRows, blockPoint, zeta_one, zeta_singleX, zeta_singleY, zeta_singleZ, zeta_singleXY,
    Fintype.sum_prod_type, algebraMap_mul_mul_algebraMap]
  simp only [smul_add, add_smul, one_mul, mul_one, Finset.sum_add_distrib, one_smul, smul_zero,
    Finset.sum_const_zero, add_zero]
  have hswap : ∑ j : J, ∑ i : I, (h.y j * h'.x i) • mapDomain (·⁻¹) (mapDomain Φ (C i j)) =
      ∑ i : I, ∑ j : J, (h.y j * h'.x i) • mapDomain (·⁻¹) (mapDomain Φ (C i j)) :=
    Finset.sum_comm
  rw [hswap]
  abel

theorem rank_regularMatrix_cayleyElement (i₀ : I) (j₀ : J) (h1 : C i₀ j₀ = 1) :
    (regularMatrix (Matrix.of fun (_ : Unit) (_ : Unit) =>
      mapDomain (Φ.prodMap (MonoidHom.id (TensorHeisenbergGroup I J))) (cayleyElement C T))).rank =
      2 * (regularMatrix (C.map (mapDomain Φ))).rank + 2 * Fintype.card Q := by
  rw [rank_regularMatrix_eq_productRegularMatrix, productRegularMatrix_eq]
  have hW : ((zetaRows (I := I) (J := J)).map
      (algebraMap (ZMod 2) (MonoidAlgebra (ZMod 2) Q))) *
      (zetaRowsInverse (I := I) (J := J)).map
        (algebraMap (ZMod 2) (MonoidAlgebra (ZMod 2) Q)) = 1 := by
    rw [← Matrix.map_mul, zetaRows_mul_inverse, Matrix.map_one _ (map_zero _) (map_one _)]
  have hW' : ((zetaRowsInverse (I := I) (J := J)).map
      (algebraMap (ZMod 2) (MonoidAlgebra (ZMod 2) Q))).transpose *
      ((zetaRows (I := I) (J := J)).map
        (algebraMap (ZMod 2) (MonoidAlgebra (ZMod 2) Q))).transpose = 1 := by
    rw [← Matrix.transpose_map, ← Matrix.transpose_map, ← Matrix.map_mul,
      inverse_transpose_mul_transpose, Matrix.map_one _ (map_zero _) (map_one _)]
  rw [rank_regularMatrix_mul_mul_of_inverse _ _ _ _ hW' hW,
    rank_regularMatrix_cayleyBlockMatrix _ _ i₀ j₀]
  rw [Matrix.map_apply, h1, mapDomain_one]

end Formula

end

end B0146
