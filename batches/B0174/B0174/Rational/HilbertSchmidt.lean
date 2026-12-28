module

public import B0174.Block.Projection
public import B0174.Rational.Orthonormal

@[expose] public section

namespace B0174

open Matrix Finset Statements

noncomputable section

section Euclid

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def toEuclid (L : Matrix ι ι ℂ) : EuclideanSpace ℂ (ι × ι) := WithLp.toLp 2 fun x => L x.1 x.2

def ofEuclid (f : EuclideanSpace ℂ (ι × ι)) : Matrix ι ι ℂ := Matrix.of fun a b => f (a, b)

omit [Fintype ι] [DecidableEq ι] in
theorem ofEuclid_toEuclid (L : Matrix ι ι ℂ) : ofEuclid (toEuclid L) = L := by
  ext a b
  rfl

omit [Fintype ι] [DecidableEq ι] in
theorem toEuclid_ofEuclid (f : EuclideanSpace ℂ (ι × ι)) : toEuclid (ofEuclid f) = f := by
  ext x
  rfl

omit [Fintype ι] [DecidableEq ι] in
theorem ofEuclid_add (f g : EuclideanSpace ℂ (ι × ι)) :
    ofEuclid (f + g) = ofEuclid f + ofEuclid g := by
  ext a b
  simp [ofEuclid]

omit [Fintype ι] [DecidableEq ι] in
theorem ofEuclid_smul (c : ℂ) (f : EuclideanSpace ℂ (ι × ι)) :
    ofEuclid (c • f) = c • ofEuclid f := by
  ext a b
  simp [ofEuclid]

omit [Fintype ι] [DecidableEq ι] in
theorem toEuclid_sub (L M : Matrix ι ι ℂ) : toEuclid (L - M) = toEuclid L - toEuclid M := by
  ext x
  simp [toEuclid]

omit [DecidableEq ι] in
theorem norm_toEuclid_sq (L : Matrix ι ι ℂ) : ‖toEuclid L‖ ^ 2 = hsSq L := by
  rw [EuclideanSpace.norm_sq_eq, hsSq, Fintype.sum_prod_type]
  rfl

omit [DecidableEq ι] in
theorem inner_toEuclid (M L : Matrix ι ι ℂ) :
    inner ℂ (toEuclid M) (toEuclid L) = ∑ a, ∑ b, (starRingEnd ℂ) (M a b) * L a b := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type]
  simp only [RCLike.inner_apply']
  rfl

theorem norm_toEuclid_conj (D L : Matrix ι ι ℂ) (_h1 : D * Dᴴ = 1) (h2 : Dᴴ * D = 1) :
    ‖toEuclid (D * L * Dᴴ)‖ = ‖toEuclid L‖ := by
  have hs : hsSq (D * L * Dᴴ) = hsSq L := by
    rw [hsSq_mul_unitary (D * L) Dᴴ (by rw [conjTranspose_conjTranspose]; exact h2),
      hsSq_unitary_mul _ _ h2]
  have h := congrArg Real.sqrt hs
  rw [← norm_toEuclid_sq, ← norm_toEuclid_sq, Real.sqrt_sq (norm_nonneg _),
    Real.sqrt_sq (norm_nonneg _)] at h
  exact h

def conjIsometry (D : Matrix ι ι ℂ) (h1 : D * Dᴴ = 1) (h2 : Dᴴ * D = 1) :
    EuclideanSpace ℂ (ι × ι) →ₗᵢ[ℂ] EuclideanSpace ℂ (ι × ι) where
  toFun f := toEuclid (D * ofEuclid f * Dᴴ)
  map_add' f g := by
    rw [ofEuclid_add, Matrix.mul_add, Matrix.add_mul]
    ext x
    simp [toEuclid]
  map_smul' c f := by
    rw [ofEuclid_smul, Matrix.mul_smul, Matrix.smul_mul]
    ext x
    simp [toEuclid]
  norm_map' f := by
    change ‖toEuclid (D * ofEuclid f * Dᴴ)‖ = ‖f‖
    rw [norm_toEuclid_conj D _ h1 h2, toEuclid_ofEuclid]

theorem conjIsometry_toEuclid (D : Matrix ι ι ℂ) (h1 : D * Dᴴ = 1) (h2 : Dᴴ * D = 1)
    (L : Matrix ι ι ℂ) : conjIsometry D h1 h2 (toEuclid L) = toEuclid (D * L * Dᴴ) := by
  change toEuclid (D * ofEuclid (toEuclid L) * Dᴴ) = _
  rw [ofEuclid_toEuclid]

def conjRep {G : Type*} [Group G] (D : G → Matrix ι ι ℂ) (hmul : ∀ g h, D (g * h) = D g * D h)
    (hone : D 1 = 1) (h1 : ∀ g, D g * (D g)ᴴ = 1) (h2 : ∀ g, (D g)ᴴ * D g = 1) :
    G →* (EuclideanSpace ℂ (ι × ι) →ₗᵢ[ℂ] EuclideanSpace ℂ (ι × ι)) where
  toFun g := conjIsometry (D g) (h1 g) (h2 g)
  map_one' := by
    ext f x
    change toEuclid (D 1 * ofEuclid f * (D 1)ᴴ) x = f x
    rw [hone, Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one, toEuclid_ofEuclid]
  map_mul' g h := by
    ext f x
    change toEuclid (D (g * h) * ofEuclid f * (D (g * h))ᴴ) x =
      toEuclid (D g * ofEuclid (toEuclid (D h * ofEuclid f * (D h)ᴴ)) * (D g)ᴴ) x
    rw [ofEuclid_toEuclid, hmul, Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]

theorem conjRep_toEuclid {G : Type*} [Group G] (D : G → Matrix ι ι ℂ)
    (hmul : ∀ g h, D (g * h) = D g * D h) (hone : D 1 = 1) (h1 : ∀ g, D g * (D g)ᴴ = 1)
    (h2 : ∀ g, (D g)ᴴ * D g = 1) (g : G) (L : Matrix ι ι ℂ) :
    conjRep D hmul hone h1 h2 g (toEuclid L) = toEuclid (D g * L * (D g)ᴴ) :=
  conjIsometry_toEuclid (D g) (h1 g) (h2 g) L

theorem norm_conj_sub (D L : Matrix ι ι ℂ) (h1 : D * Dᴴ = 1) (h2 : Dᴴ * D = 1) :
    hsSq (D * L * Dᴴ - L) = hsSq (D * L - L * D) := by
  rw [← hsSq_mul_unitary _ D h1]
  congr 1
  rw [Matrix.sub_mul, Matrix.mul_assoc, h2, Matrix.mul_one]

theorem hsSq_commutator_le (B X : Matrix ι ι ℂ) (h1 : B * Bᴴ = 1) (h2 : Bᴴ * B = 1) :
    Real.sqrt (hsSq (B * X - X * B)) ≤ 2 * Real.sqrt (hsSq X) := by
  rw [← norm_toEuclid_sq, ← norm_toEuclid_sq, Real.sqrt_sq (norm_nonneg _),
    Real.sqrt_sq (norm_nonneg _), toEuclid_sub]
  refine (norm_sub_le _ _).trans ?_
  have e1 : ‖toEuclid (B * X)‖ = ‖toEuclid X‖ := by
    rw [← Real.sqrt_sq (norm_nonneg (toEuclid (B * X))), norm_toEuclid_sq,
      hsSq_unitary_mul _ _ h2, ← norm_toEuclid_sq, Real.sqrt_sq (norm_nonneg _)]
  have e2 : ‖toEuclid (X * B)‖ = ‖toEuclid X‖ := by
    rw [← Real.sqrt_sq (norm_nonneg (toEuclid (X * B))), norm_toEuclid_sq,
      hsSq_mul_unitary _ _ h1, ← norm_toEuclid_sq, Real.sqrt_sq (norm_nonneg _)]
  rw [e1, e2]
  linarith

end Euclid

section Blocks

variable {s n : ℕ}

def blockDiag (M : Fin s → Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin s × Fin n) (Fin s × Fin n) ℂ :=
  Matrix.of fun a b => if a.1 = b.1 then M a.1 a.2 b.2 else 0

def scalarTensor (c : Matrix (Fin s) (Fin s) ℂ) : Matrix (Fin s × Fin n) (Fin s × Fin n) ℂ :=
  Matrix.of fun a b => if a.2 = b.2 then c a.1 b.1 else 0

def blockOf (X : Matrix (Fin s × Fin n) (Fin s × Fin n) ℂ) (i j : Fin s) :
    Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun k l => X (i, k) (j, l)

theorem blockDiag_mul_apply (M : Fin s → Matrix (Fin n) (Fin n) ℂ)
    (X : Matrix (Fin s × Fin n) (Fin s × Fin n) ℂ) (i j : Fin s) (k l : Fin n) :
    (blockDiag M * X) (i, k) (j, l) = (M i * blockOf X i j) k l := by
  simp only [blockDiag, blockOf, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type,
    ite_mul, zero_mul]
  rw [Finset.sum_eq_single i]
  · simp
  · intro c _ hc
    simp [Ne.symm hc]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem mul_blockDiag_apply (M : Fin s → Matrix (Fin n) (Fin n) ℂ)
    (X : Matrix (Fin s × Fin n) (Fin s × Fin n) ℂ) (i j : Fin s) (k l : Fin n) :
    (X * blockDiag M) (i, k) (j, l) = (blockOf X i j * M j) k l := by
  simp only [blockDiag, blockOf, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type,
    mul_ite, mul_zero]
  rw [Finset.sum_eq_single j]
  · simp
  · intro c _ hc
    simp [hc]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem blockDiag_mul (M N : Fin s → Matrix (Fin n) (Fin n) ℂ) :
    blockDiag M * blockDiag N = blockDiag fun i => M i * N i := by
  ext ⟨i, k⟩ ⟨j, l⟩
  rw [blockDiag_mul_apply]
  by_cases h : i = j
  · subst h
    simp [blockDiag, blockOf, Matrix.mul_apply]
  · have : blockOf (blockDiag N) i j = 0 := by
      ext a b
      simp [blockOf, blockDiag, h]
    rw [this, Matrix.mul_zero]
    simp [blockDiag, h]

theorem conjTranspose_blockDiag (M : Fin s → Matrix (Fin n) (Fin n) ℂ) :
    (blockDiag M)ᴴ = blockDiag fun i => (M i)ᴴ := by
  ext ⟨i, k⟩ ⟨j, l⟩
  by_cases h : i = j
  · subst h
    simp [blockDiag]
  · simp [blockDiag, h, Ne.symm h]

theorem blockDiag_one : blockDiag (fun _ : Fin s => (1 : Matrix (Fin n) (Fin n) ℂ)) = 1 := by
  ext ⟨i, k⟩ ⟨j, l⟩
  by_cases h : i = j
  · subst h
    simp [blockDiag, Matrix.one_apply]
  · simp [blockDiag, Matrix.one_apply, h]

theorem blockDiag_unitary (M : Fin s → Matrix (Fin n) (Fin n) ℂ) (h : ∀ i, M i * (M i)ᴴ = 1) :
    blockDiag M * (blockDiag M)ᴴ = 1 := by
  rw [conjTranspose_blockDiag, blockDiag_mul]
  simp only [h]
  exact blockDiag_one

theorem blockDiag_unitary' (M : Fin s → Matrix (Fin n) (Fin n) ℂ) (h : ∀ i, (M i)ᴴ * M i = 1) :
    (blockDiag M)ᴴ * blockDiag M = 1 := by
  rw [conjTranspose_blockDiag, blockDiag_mul]
  simp only [h]
  exact blockDiag_one

theorem blockDiag_const_comm_scalarTensor (M : Matrix (Fin n) (Fin n) ℂ)
    (c : Matrix (Fin s) (Fin s) ℂ) :
    blockDiag (fun _ => M) * scalarTensor c = scalarTensor c * blockDiag (fun _ => M) := by
  ext ⟨i, k⟩ ⟨j, l⟩
  rw [blockDiag_mul_apply, mul_blockDiag_apply]
  simp only [blockOf, scalarTensor, Matrix.mul_apply, Matrix.of_apply, mul_ite, mul_zero,
    ite_mul, zero_mul]
  simp [Finset.sum_ite_eq, Finset.sum_ite_eq', mul_comm]

theorem blockOf_scalarTensor (c : Matrix (Fin s) (Fin s) ℂ) (i j : Fin s) :
    blockOf (scalarTensor (n := n) c) i j = c i j • 1 := by
  ext k l
  simp [blockOf, scalarTensor, Matrix.one_apply]

theorem eq_scalarTensor_of_blocks (X : Matrix (Fin s × Fin n) (Fin s × Fin n) ℂ)
    (c : Matrix (Fin s) (Fin s) ℂ) (h : ∀ i j, blockOf X i j = c i j • 1) :
    X = scalarTensor c := by
  ext ⟨i, k⟩ ⟨j, l⟩
  have := congrFun (congrFun (h i j) k) l
  simp only [blockOf, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    mul_ite, mul_one, mul_zero] at this
  rw [this]
  simp [scalarTensor]

theorem hsSq_blocks (X : Matrix (Fin s × Fin n) (Fin s × Fin n) ℂ) :
    hsSq X = ∑ i, ∑ j, hsSq (blockOf X i j) := by
  simp only [hsSq, blockOf, Matrix.of_apply, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_comm

theorem hsSq_smul_matrix {κ : Type*} [Fintype κ] (c : ℂ) (A : Matrix κ κ ℂ) :
    hsSq (c • A) = ‖c‖ ^ 2 * hsSq A := by
  simp [hsSq, mul_pow, Finset.mul_sum]

theorem hsSq_one_fin : hsSq (1 : Matrix (Fin n) (Fin n) ℂ) = n := by
  simp [hsSq, Matrix.one_apply, apply_ite (fun z : ℂ => ‖z‖ ^ 2)]

theorem hsSq_scalarTensor (c : Matrix (Fin s) (Fin s) ℂ) :
    hsSq (scalarTensor (n := n) c) = n * ∑ i, ∑ j, ‖c i j‖ ^ 2 := by
  rw [hsSq_blocks]
  simp only [blockOf_scalarTensor, hsSq_smul_matrix, hsSq_one_fin, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _

theorem inner_scalarTensor_eq_zero (c : Matrix (Fin s) (Fin s) ℂ)
    (X : Matrix (Fin s × Fin n) (Fin s × Fin n) ℂ) (hz : ∀ i j, ∑ k, X (i, k) (j, k) = 0) :
    inner ℂ (toEuclid (scalarTensor c)) (toEuclid X) = 0 := by
  rw [inner_toEuclid]
  simp only [Fintype.sum_prod_type]
  have key : ∀ i k j, ∑ l, (starRingEnd ℂ) (scalarTensor (n := n) c (i, k) (j, l)) *
      X (i, k) (j, l) = (starRingEnd ℂ) (c i j) * X (i, k) (j, k) := by
    intro i k j
    rw [Finset.sum_eq_single k]
    · simp [scalarTensor]
    · intro l _ hl
      simp [scalarTensor, Ne.symm hl]
    · intro h
      exact absurd (Finset.mem_univ _) h
  simp only [key]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [← Finset.mul_sum, hz i j, mul_zero]

end Blocks

end

end B0174
