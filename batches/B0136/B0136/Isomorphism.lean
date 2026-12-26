module

public import B0136.Lattice

@[expose] public section

namespace B0136

open Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def blockProj {R : Type*} (l : Space) (X : Space × ι → R) : ι → R := fun j => X (l, j)

def blockMul (γ : Space → Matrix ι ι (ZMod 2)) (u : Space × ι → ZMod 2) : Space × ι → ZMod 2 :=
  fun k => (γ k.1 *ᵥ blockProj k.1 u) k.2

omit [DecidableEq ι] in
theorem blockProj_blockMul (γ : Space → Matrix ι ι (ZMod 2)) (u : Space × ι → ZMod 2)
    (l : Space) : blockProj l (blockMul γ u) = γ l *ᵥ blockProj l u := rfl

omit [DecidableEq ι] in
theorem blockMul_blockMul (γ γ' : Space → Matrix ι ι (ZMod 2)) (u : Space × ι → ZMod 2) :
    blockMul γ (blockMul γ' u) = blockMul (fun l => γ l * γ' l) u := by
  funext k
  simp only [blockMul]
  rw [blockProj_blockMul, mulVec_mulVec]

theorem blockMul_one (u : Space × ι → ZMod 2) : blockMul (fun _ => 1) u = u := by
  funext k
  simp [blockMul, blockProj]

theorem graphMatrix_mulVec_zero {R : Type*} [CommRing R] (B : Matrix (Plane × ι) (Plane × ι) R)
    (x : Plane × ι → R) (q : Plane) (i : ι) : (graphMatrix B *ᵥ x) ((0, q), i) = x (q, i) := by
  simp [graphMatrix, mulVec, dotProduct]

theorem graphMatrix_mulVec_one {R : Type*} [CommRing R] (B : Matrix (Plane × ι) (Plane × ι) R)
    (x : Plane × ι → R) (q : Plane) (i : ι) :
    (graphMatrix B *ᵥ x) ((1, q), i) = (B *ᵥ x) (q, i) := by
  simp [graphMatrix, mulVec, dotProduct]

theorem eq_of_range_graphMatrix_eq {B B' : Matrix (Plane × ι) (Plane × ι) (ZMod 2)}
    (h : ∀ v : Space × ι → ZMod 2, (∃ y, v = graphMatrix B *ᵥ y) ↔
      ∃ x, v = graphMatrix B' *ᵥ x) : B = B' := by
  have hmul : ∀ x, B *ᵥ x = B' *ᵥ x := by
    intro x
    obtain ⟨y, hy⟩ := (h (graphMatrix B *ᵥ x)).1 ⟨x, rfl⟩
    have hxy : x = y := by
      funext k
      have := congrFun hy ((0, k.1), k.2)
      rwa [graphMatrix_mulVec_zero, graphMatrix_mulVec_zero] at this
    subst hxy
    funext k
    have := congrFun hy ((1, k.1), k.2)
    rwa [graphMatrix_mulVec_one, graphMatrix_mulVec_one] at this
  ext r c
  have := congrFun (hmul (Pi.single c 1)) r
  simpa [mulVec, dotProduct, Pi.single_apply] using this

variable {A B : Matrix (Plane × ι) (Plane × ι) (ZMod 2)}

omit [Fintype ι] [DecidableEq ι] in
theorem sum_sign_smul_signRepresentation (l : Space) (X : Space × ι → ℤ) (k : Space × ι) :
    (∑ g, sign (dot l (toSpace g)) • signRepresentation g X) k =
      if l = k.1 then 8 * X k else 0 := by
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul, signRepresentation_apply]
  have h : ∑ g, sign (dot l (toSpace g)) * (sign (dot k.1 (toSpace g)) * X k) =
      (∑ g, sign (dot l (toSpace g)) * sign (dot k.1 (toSpace g))) * X k := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun g _ => by ring
  rw [h, sum_toSpace_sign_mul_sign]
  split_ifs <;> simp

theorem coe_sum_sign_smul (A : Matrix (Plane × ι) (Plane × ι) (ZMod 2)) (l : Space)
    (Z : latticeOfMatrix A) (k : Space × ι) :
    ((∑ g, sign (dot l (toSpace g)) • latticeRepresentation A g Z : latticeOfMatrix A) :
      Space × ι → ℤ) k = if l = k.1 then 8 * (Z : Space × ι → ℤ) k else 0 := by
  rw [Submodule.coe_sum]
  simp only [Submodule.coe_smul, latticeRepresentation_apply_coe]
  exact sum_sign_smul_signRepresentation l Z k

theorem block_eq_zero_of_intertwining (f : latticeOfMatrix A →ₗ[ℤ] latticeOfMatrix B)
    (hf : ∀ g Z, f (latticeRepresentation A g Z) = latticeRepresentation B g (f Z))
    (l : Space) (Z : latticeOfMatrix A) (hZ : ∀ i, (Z : Space × ι → ℤ) (l, i) = 0) (i : ι) :
    (f Z : Space × ι → ℤ) (l, i) = 0 := by
  have h1 : (∑ g, sign (dot l (toSpace g)) • latticeRepresentation A g Z : latticeOfMatrix A)
      = 0 := by
    apply Subtype.ext
    funext k
    rw [coe_sum_sign_smul]
    obtain ⟨l', j⟩ := k
    by_cases hl : l = l'
    · subst hl
      simp [hZ j]
    · simp [hl]
  have h2 : f (∑ g, sign (dot l (toSpace g)) • latticeRepresentation A g Z) =
      ∑ g, sign (dot l (toSpace g)) • latticeRepresentation B g (f Z) := by
    simp only [map_sum, map_zsmul, hf]
  rw [h1, map_zero] at h2
  have h3 := congrArg (fun W : latticeOfMatrix B => (W : Space × ι → ℤ) (l, i)) h2
  rw [coe_sum_sign_smul, ite_eq_left rfl] at h3
  simp only [ZeroMemClass.coe_zero, Pi.zero_apply] at h3
  omega

theorem exists_mem_block_single (hA : HyperplaneMatricesInvertible A) (l : Space) (i : ι) :
    ∃ Y ∈ latticeOfMatrix A, blockProj l Y = (Pi.single i 1 : ι → ℤ) := by
  have ht₀ : ((1, 0, 0) : Space) ≠ 0 := by decide
  obtain ⟨c, rfl⟩ : ∃ c, coordinateMap (1, 0, 0) c = l :=
    ⟨_, by rw [← coordinateEquiv_apply, Equiv.apply_symm_apply]⟩
  have hM := (Matrix.isUnit_iff_isUnit_det _).1 (hA _ ht₀ c.1)
  refine ⟨liftVector (graphMatrix A *ᵥ ((hyperplaneMatrix (1, 0, 0) c.1 A)⁻¹ *ᵥ
    Pi.single (c.2, i) 1)), liftVector_mem A _, ?_⟩
  funext j
  have hblock : ∀ x : Plane × ι → ZMod 2, (graphMatrix A *ᵥ x) (coordinateMap (1, 0, 0) c, j) =
      (hyperplaneMatrix (1, 0, 0) c.1 A *ᵥ x) (c.2, j) := fun x => rfl
  simp only [blockProj, liftVector]
  rw [hblock, mulVec_mulVec, mul_nonsing_inv _ hM, one_mulVec]
  by_cases hij : j = i
  · subst hij
    simp only [Pi.single_eq_same]
    rfl
  · rw [Pi.single_eq_of_ne (by simp [hij]), Pi.single_eq_of_ne hij]
    rfl

theorem exists_block_matrix (hA : HyperplaneMatricesInvertible A)
    (f : latticeOfMatrix A →ₗ[ℤ] latticeOfMatrix B)
    (hf : ∀ g Z, f (latticeRepresentation A g Z) = latticeRepresentation B g (f Z)) (l : Space) :
    ∃ F : Matrix ι ι ℤ, ∀ Z : latticeOfMatrix A,
      blockProj l (f Z : Space × ι → ℤ) = F *ᵥ blockProj l (Z : Space × ι → ℤ) := by
  choose Y hYmem hY using exists_mem_block_single hA l
  refine ⟨Matrix.of fun j i => (f ⟨Y i, hYmem i⟩ : Space × ι → ℤ) (l, j), fun Z => ?_⟩
  have hW : ∀ j, ((Z - ∑ i, (Z : Space × ι → ℤ) (l, i) • (⟨Y i, hYmem i⟩ : latticeOfMatrix A) :
      latticeOfMatrix A) : Space × ι → ℤ) (l, j) = 0 := by
    intro j
    rw [Submodule.coe_sub, Submodule.coe_sum]
    simp only [Submodule.coe_smul, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have hYj : ∀ i, Y i (l, j) = (Pi.single i 1 : ι → ℤ) j := fun i => congrFun (hY i) j
    simp only [hYj, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true, sub_self]
  funext j
  have h := block_eq_zero_of_intertwining f hf l _ hW j
  rw [map_sub, map_sum, Submodule.coe_sub, Submodule.coe_sum] at h
  simp only [map_zsmul, Submodule.coe_smul, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul] at h
  rw [sub_eq_zero] at h
  simp only [blockProj, mulVec, dotProduct, Matrix.of_apply]
  rw [h]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem exists_blockMul_of_linearEquiv (hA : HyperplaneMatricesInvertible A)
    (hB : HyperplaneMatricesInvertible B) (f : latticeOfMatrix A ≃ₗ[ℤ] latticeOfMatrix B)
    (hf : ∀ g Z, f (latticeRepresentation A g Z) = latticeRepresentation B g (f Z)) :
    ∃ γ : Space → Matrix ι ι (ZMod 2), ∀ v : Space × ι → ZMod 2,
      (∃ y, v = graphMatrix B *ᵥ y) ↔ ∃ x, v = blockMul γ (graphMatrix A *ᵥ x) := by
  have hf' : ∀ g W,
      f.symm (latticeRepresentation B g W) = latticeRepresentation A g (f.symm W) := by
    intro g W
    apply f.injective
    rw [hf, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  choose F hF using fun l => exists_block_matrix hA f.toLinearMap hf l
  choose F' hF' using fun l => exists_block_matrix hB f.symm.toLinearMap hf' l
  have hFF : ∀ l, F' l * F l = 1 := by
    intro l
    choose Y hYmem hY using exists_mem_block_single hA l
    ext j i
    have h1 := hF' l (f ⟨Y i, hYmem i⟩)
    simp only [LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply] at h1
    have h2 := hF l ⟨Y i, hYmem i⟩
    simp only [LinearEquiv.coe_coe] at h2
    rw [h2, mulVec_mulVec] at h1
    have h3 := congrFun h1 j
    simp only [hY i] at h3
    simp only [mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h3
    rw [← h3, Matrix.one_apply]
  have hγγ' : ∀ l, (F l).map (Int.castRingHom (ZMod 2)) * (F' l).map (Int.castRingHom (ZMod 2))
      = 1 := by
    intro l
    rw [mul_eq_one_comm, ← Matrix.map_mul, hFF, Matrix.map_one _ (map_zero _) (map_one _)]
  have key : ∀ (C D : Matrix (Plane × ι) (Plane × ι) (ZMod 2))
      (h : latticeOfMatrix C →ₗ[ℤ] latticeOfMatrix D) (G : Space → Matrix ι ι ℤ),
      (∀ l Z, blockProj l (h Z : Space × ι → ℤ) = G l *ᵥ blockProj l (Z : Space × ι → ℤ)) →
      ∀ x, ∃ y, blockMul (fun l => (G l).map (Int.castRingHom (ZMod 2)))
        (graphMatrix C *ᵥ x) = graphMatrix D *ᵥ y := by
    intro C D h G hG x
    obtain ⟨y, hy⟩ := (h ⟨liftVector (graphMatrix C *ᵥ x), liftVector_mem C x⟩).2
    refine ⟨y, ?_⟩
    rw [← hy]
    funext k
    obtain ⟨l, j⟩ := k
    have h1 := congrFun (hG l ⟨liftVector (graphMatrix C *ᵥ x), liftVector_mem C x⟩) j
    simp only [reduce]
    have h2 : ((h ⟨liftVector (graphMatrix C *ᵥ x), liftVector_mem C x⟩ : Space × ι → ℤ) (l, j)
        : ZMod 2) = ((G l *ᵥ blockProj l (liftVector (graphMatrix C *ᵥ x))) j : ZMod 2) := by
      rw [← h1]
      rfl
    rw [h2]
    have h3 := RingHom.map_mulVec (Int.castRingHom (ZMod 2)) (G l)
      (blockProj l (liftVector (graphMatrix C *ᵥ x))) j
    simp only [eq_intCast] at h3
    rw [h3]
    simp only [blockMul]
    congr 1
    funext i
    have := congrFun (reduce_liftVector (graphMatrix C *ᵥ x)) (l, i)
    rw [eq_comm]
    simpa [reduce, blockProj] using this
  refine ⟨fun l => (F l).map (Int.castRingHom (ZMod 2)), fun v => ⟨?_, ?_⟩⟩
  · rintro ⟨y, rfl⟩
    obtain ⟨x, hx⟩ := key B A f.symm.toLinearMap F' hF' y
    refine ⟨x, ?_⟩
    rw [← hx, blockMul_blockMul]
    simp only [hγγ', blockMul_one]
  · rintro ⟨x, rfl⟩
    obtain ⟨y, hy⟩ := key A B f.toLinearMap F hF x
    exact ⟨y, hy⟩

end B0136
