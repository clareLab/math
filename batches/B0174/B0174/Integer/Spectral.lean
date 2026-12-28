module

public import B0174.Integer.Blocks
public import B0174.Gap.Main
public import B0174.Block.Scaling

@[expose] public section

namespace B0174

open Matrix Finset Statements

noncomputable section

section Projection

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
theorem norm_projection_mulVec_le (P : Matrix n n ℂ) (hP : Pᴴ = P) (hP2 : P * P = P)
    (v : n → ℂ) : ‖(WithLp.toLp 2 (P *ᵥ v) : EuclideanSpace ℂ n)‖ ≤
      ‖(WithLp.toLp 2 v : EuclideanSpace ℂ n)‖ := by
  set x : EuclideanSpace ℂ n := WithLp.toLp 2 v
  set y : EuclideanSpace ℂ n := WithLp.toLp 2 (P *ᵥ v)
  have e : inner ℂ y y = inner ℂ x y := by
    simp only [x, y, EuclideanSpace.inner_toLp_toLp]
    rw [dotProduct_comm, ← star_dotProduct_mulVec_self P hP hP2 v, dotProduct_comm]
  have h1 : ‖y‖ ^ 2 ≤ ‖x‖ * ‖y‖ := by
    have h2 : ‖y‖ ^ 2 = (inner ℂ y y).re := by
      rw [inner_self_eq_norm_sq_to_K]
      norm_cast
    rw [h2, e]
    exact (Complex.re_le_norm _).trans (norm_inner_le_norm x y)
  have hy := norm_nonneg y
  have hx := norm_nonneg x
  nlinarith

omit [DecidableEq n] in
theorem norm_star_dotProduct_projection_le (P : Matrix n n ℂ) (hP : Pᴴ = P) (hP2 : P * P = P)
    (w w' : n → ℂ) : ‖star w ⬝ᵥ (P *ᵥ w')‖ ≤
      ‖(WithLp.toLp 2 w : EuclideanSpace ℂ n)‖ * ‖(WithLp.toLp 2 w' : EuclideanSpace ℂ n)‖ := by
  have e : star w ⬝ᵥ (P *ᵥ w') = inner ℂ (WithLp.toLp 2 (P *ᵥ w) : EuclideanSpace ℂ n)
      (WithLp.toLp 2 (P *ᵥ w')) := by
    rw [EuclideanSpace.inner_toLp_toLp, star_mulVec, hP, dotProduct_comm (P *ᵥ w'),
      ← dotProduct_mulVec, mulVec_mulVec, hP2]
  rw [e]
  refine (norm_inner_le_norm _ _).trans ?_
  exact mul_le_mul (norm_projection_mulVec_le P hP hP2 w) (norm_projection_mulVec_le P hP hP2 w')
    (norm_nonneg _) (norm_nonneg _)

theorem norm_toLp_single (a : n) :
    ‖(WithLp.toLp 2 (Pi.single a (1 : ℂ)) : EuclideanSpace ℂ n)‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Finset.sum_eq_single a]
  · simp
  · intro b _ hb
    simp [hb]
  · intro h
    exact absurd (Finset.mem_univ a) h

theorem norm_projection_apply_le (P : Matrix n n ℂ) (hP : Pᴴ = P) (hP2 : P * P = P) (a b : n) :
    ‖P a b‖ ≤ 1 := by
  have h := norm_star_dotProduct_projection_le P hP hP2 (Pi.single a 1) (Pi.single b 1)
  rw [norm_toLp_single, norm_toLp_single, mul_one] at h
  have e : star (Pi.single a (1 : ℂ)) ⬝ᵥ (P *ᵥ Pi.single b 1) = P a b := by
    rw [Pi.star_single, star_one, single_dotProduct, one_mul, mulVec_single_one]
    rfl
  rwa [e] at h

end Projection

section Tensor

variable {s m : ℕ}

def jTensor (c : Matrix (Fin s) (Fin s) ℂ) : Matrix (Fin s × Fin m) (Fin s × Fin m) ℂ :=
  Matrix.of fun a b => c a.1 b.1

def blockTr (X : Matrix (Fin s × Fin m) (Fin s × Fin m) ℂ) (k l : Fin s) : ℂ :=
  ∑ x, X (k, x) (l, x)

def blockSum (X : Matrix (Fin s × Fin m) (Fin s × Fin m) ℂ) (k l : Fin s) : ℂ :=
  ∑ x, ∑ y, X (k, x) (l, y)

theorem blockOf_jTensor (c : Matrix (Fin s) (Fin s) ℂ) (i j : Fin s) :
    blockOf (jTensor (m := m) c) i j = c i j • allOnes (Fin m) := by
  ext k l
  simp [blockOf, jTensor, allOnes]

theorem blockOf_sub_apply (X Y : Matrix (Fin s × Fin m) (Fin s × Fin m) ℂ) (i j : Fin s) :
    blockOf (X - Y) i j = blockOf X i j - blockOf Y i j := by
  ext k l
  rfl

theorem blockOf_add_apply (X Y : Matrix (Fin s × Fin m) (Fin s × Fin m) ℂ) (i j : Fin s) :
    blockOf (X + Y) i j = blockOf X i j + blockOf Y i j := by
  ext k l
  rfl

theorem blockOf_blockDiag_mul_apply (M : Fin s → Matrix (Fin m) (Fin m) ℂ)
    (X : Matrix (Fin s × Fin m) (Fin s × Fin m) ℂ) (i j : Fin s) :
    blockOf (blockDiag M * X) i j = M i * blockOf X i j := by
  ext k l
  exact blockDiag_mul_apply M X i j k l

theorem blockOf_mul_blockDiag_apply (M : Fin s → Matrix (Fin m) (Fin m) ℂ)
    (X : Matrix (Fin s × Fin m) (Fin s × Fin m) ℂ) (i j : Fin s) :
    blockOf (X * blockDiag M) i j = blockOf X i j * M j := by
  ext k l
  exact mul_blockDiag_apply M X i j k l

theorem eq_of_blockOf_eq (X Y : Matrix (Fin s × Fin m) (Fin s × Fin m) ℂ)
    (h : ∀ i j, blockOf X i j = blockOf Y i j) : X = Y := by
  ext ⟨i, k⟩ ⟨j, l⟩
  exact congrFun (congrFun (h i j) k) l

theorem blockTr_sub (X Y : Matrix (Fin s × Fin m) (Fin s × Fin m) ℂ) (k l : Fin s) :
    blockTr (X - Y) k l = blockTr X k l - blockTr Y k l := by
  simp [blockTr, Finset.sum_sub_distrib]

theorem blockSum_sub (X Y : Matrix (Fin s × Fin m) (Fin s × Fin m) ℂ) (k l : Fin s) :
    blockSum (X - Y) k l = blockSum X k l - blockSum Y k l := by
  simp [blockSum, Finset.sum_sub_distrib]

theorem blockTr_add (X Y : Matrix (Fin s × Fin m) (Fin s × Fin m) ℂ) (k l : Fin s) :
    blockTr (X + Y) k l = blockTr X k l + blockTr Y k l := by
  simp [blockTr, Finset.sum_add_distrib]

theorem blockSum_add (X Y : Matrix (Fin s × Fin m) (Fin s × Fin m) ℂ) (k l : Fin s) :
    blockSum (X + Y) k l = blockSum X k l + blockSum Y k l := by
  simp [blockSum, Finset.sum_add_distrib]

theorem blockTr_scalarTensor (c : Matrix (Fin s) (Fin s) ℂ) (k l : Fin s) :
    blockTr (scalarTensor (n := m) c) k l = m * c k l := by
  simp [blockTr, scalarTensor]

theorem blockSum_scalarTensor (c : Matrix (Fin s) (Fin s) ℂ) (k l : Fin s) :
    blockSum (scalarTensor (n := m) c) k l = m * c k l := by
  simp [blockSum, scalarTensor, Finset.sum_ite_eq]

theorem blockTr_jTensor (c : Matrix (Fin s) (Fin s) ℂ) (k l : Fin s) :
    blockTr (jTensor (m := m) c) k l = m * c k l := by
  simp [blockTr, jTensor]

theorem blockSum_jTensor (c : Matrix (Fin s) (Fin s) ℂ) (k l : Fin s) :
    blockSum (jTensor (m := m) c) k l = (m : ℂ) ^ 2 * c k l := by
  simp [blockSum, jTensor, sq, mul_assoc]

theorem hsSq_allOnes : hsSq (allOnes (Fin m)) = (m : ℝ) ^ 2 := by
  simp [hsSq, allOnes, sq]

theorem hsSq_jTensor (c : Matrix (Fin s) (Fin s) ℂ) :
    hsSq (jTensor (m := m) c) = (m : ℝ) ^ 2 * ∑ i, ∑ j, ‖c i j‖ ^ 2 := by
  rw [hsSq_blocks]
  simp only [blockOf_jTensor, hsSq_smul_matrix, hsSq_allOnes, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _

theorem scalarTensor_add (c d : Matrix (Fin s) (Fin s) ℂ) :
    scalarTensor (n := m) (c + d) = scalarTensor c + scalarTensor d := by
  ext a b
  simp only [scalarTensor, of_apply, Matrix.add_apply]
  split_ifs <;> simp

theorem inner_scalarTensor_add_jTensor (a b : Matrix (Fin s) (Fin s) ℂ)
    (X : Matrix (Fin s × Fin m) (Fin s × Fin m) ℂ) :
    inner ℂ (toEuclid (scalarTensor a + jTensor b)) (toEuclid X) =
      ∑ k, ∑ l, ((starRingEnd ℂ) (a k l) * blockTr X k l +
        (starRingEnd ℂ) (b k l) * blockSum X k l) := by
  rw [inner_toEuclid]
  simp only [Fintype.sum_prod_type, Matrix.add_apply, map_add, add_mul, Finset.sum_add_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [blockTr, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_eq_single x]
    · simp [scalarTensor]
    · intro y _ hy
      simp [scalarTensor, Ne.symm hy]
    · intro hx
      exact absurd (Finset.mem_univ x) hx
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [blockSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    simp [jTensor]

theorem sum_smul_blockProj_eq (c : Fin s → ℂ) :
    ∑ i, c i • blockProj (m := m) i = scalarTensor (diagonal c) := by
  rw [sum_smul_blockProj]
  ext ⟨i, k⟩ ⟨j, l⟩
  simp only [diagonal_apply, scalarTensor, of_apply, Prod.mk.injEq]
  by_cases hij : i = j <;> by_cases hkl : k = l <;> simp [hij, hkl]

theorem norm_toEuclid_add_le (X Y : Matrix (Fin s × Fin m) (Fin s × Fin m) ℂ) :
    ‖toEuclid (X + Y)‖ ≤ ‖toEuclid X‖ + ‖toEuclid Y‖ := by
  have : toEuclid (X + Y) = toEuclid X + toEuclid Y := by
    ext x
    simp [toEuclid]
  rw [this]
  exact norm_add_le _ _

theorem norm_toEuclid_sub_le (X Y : Matrix (Fin s × Fin m) (Fin s × Fin m) ℂ) :
    ‖toEuclid (X - Y)‖ ≤ ‖toEuclid X‖ + ‖toEuclid Y‖ := by
  rw [toEuclid_sub]
  exact norm_sub_le _ _

theorem norm_toEuclid_eq_sqrt (X : Matrix (Fin s × Fin m) (Fin s × Fin m) ℂ) :
    ‖toEuclid X‖ = Real.sqrt (hsSq X) := by
  rw [← norm_toEuclid_sq, Real.sqrt_sq (norm_nonneg _)]

theorem norm_toEuclid_commutator_le (B X : Matrix (Fin s × Fin m) (Fin s × Fin m) ℂ)
    (h1 : B * Bᴴ = 1) (h2 : Bᴴ * B = 1) :
    ‖toEuclid (B * X - X * B)‖ ≤ 2 * ‖toEuclid X‖ := by
  rw [norm_toEuclid_eq_sqrt, norm_toEuclid_eq_sqrt]
  exact hsSq_commutator_le B X h1 h2

end Tensor

section Spectral

variable {p : ℕ} [Fact p.Prime] {s h : ℕ}

local notation "mP" => planeCard p

def planeBlockPerm (s : ℕ) (g : Matrix.SpecialLinearGroup (Fin 3) (ZMod p)) :
    Matrix (Fin s × Fin (planeCard p)) (Fin s × Fin (planeCard p)) ℂ :=
  blockDiag fun _ => pointMat g

theorem planeBlockPerm_mul (g g' : Matrix.SpecialLinearGroup (Fin 3) (ZMod p)) :
    planeBlockPerm s (g * g') = planeBlockPerm s g * planeBlockPerm s g' := by
  rw [planeBlockPerm, planeBlockPerm, planeBlockPerm, blockDiag_mul, pointMat_mul]

theorem planeBlockPerm_one :
    planeBlockPerm s (1 : Matrix.SpecialLinearGroup (Fin 3) (ZMod p)) = 1 := by
  rw [planeBlockPerm, pointMat_one, blockDiag_one]

theorem planeBlockPerm_unitary (g : Matrix.SpecialLinearGroup (Fin 3) (ZMod p)) :
    planeBlockPerm s g * (planeBlockPerm s g)ᴴ = 1 :=
  blockDiag_unitary _ fun _ => pointMat_unitary g

theorem planeBlockPerm_unitary' (g : Matrix.SpecialLinearGroup (Fin 3) (ZMod p)) :
    (planeBlockPerm s g)ᴴ * planeBlockPerm s g = 1 :=
  blockDiag_unitary' _ fun _ => pointMat_unitary' g

def planeBlockPermHS (s : ℕ) : Matrix.SpecialLinearGroup (Fin 3) (ZMod p) →*
    (EuclideanSpace ℂ ((Fin s × Fin mP) × (Fin s × Fin mP)) →ₗᵢ[ℂ]
      EuclideanSpace ℂ ((Fin s × Fin mP) × (Fin s × Fin mP))) :=
  conjRep (planeBlockPerm s) planeBlockPerm_mul planeBlockPerm_one planeBlockPerm_unitary
    planeBlockPerm_unitary'

theorem planeBlockPerm_comm_jTensor (g : Matrix.SpecialLinearGroup (Fin 3) (ZMod p))
    (c : Matrix (Fin s) (Fin s) ℂ) :
    planeBlockPerm s g * jTensor c = jTensor c * planeBlockPerm s g := by
  refine eq_of_blockOf_eq _ _ fun i j => ?_
  rw [planeBlockPerm, blockOf_blockDiag_mul_apply, blockOf_mul_blockDiag_apply, blockOf_jTensor,
    Matrix.mul_smul, Matrix.smul_mul, pointMat_mul_allOnes, allOnes_mul_pointMat]

theorem planeBlockPerm_comm_scalarTensor (g : Matrix.SpecialLinearGroup (Fin 3) (ZMod p))
    (c : Matrix (Fin s) (Fin s) ℂ) :
    planeBlockPerm s g * scalarTensor c = scalarTensor c * planeBlockPerm s g :=
  blockDiag_const_comm_scalarTensor _ _

def coefB (X : Matrix (Fin s × Fin mP) (Fin s × Fin mP) ℂ) : Matrix (Fin s) (Fin s) ℂ :=
  Matrix.of fun k l => (blockSum X k l - blockTr X k l) / ((mP : ℂ) * ((mP : ℂ) - 1))

def coefA (X : Matrix (Fin s × Fin mP) (Fin s × Fin mP) ℂ) : Matrix (Fin s) (Fin s) ℂ :=
  Matrix.of fun k l => blockTr X k l / mP - coefB X k l

def invariantPart (X : Matrix (Fin s × Fin mP) (Fin s × Fin mP) ℂ) :
    Matrix (Fin s × Fin mP) (Fin s × Fin mP) ℂ :=
  scalarTensor (coefA X) + jTensor (coefB X)

theorem two_le_planeCard : 2 ≤ planeCard p := by
  rw [planeCard, card_projPlane]
  have := (Fact.out : p.Prime).two_le
  nlinarith

theorem planeCard_ne_zero : (mP : ℂ) ≠ 0 := by
  have := two_le_planeCard (p := p)
  exact_mod_cast (show mP ≠ 0 by omega)

theorem planeCard_sub_one_ne_zero : (mP : ℂ) - 1 ≠ 0 := by
  have := two_le_planeCard (p := p)
  intro e
  have e' : (mP : ℂ) = ((1 : ℕ) : ℂ) := by rw [Nat.cast_one]; exact sub_eq_zero.mp e
  have := Nat.cast_injective e'
  omega

theorem blockTr_invariantPart (X : Matrix (Fin s × Fin mP) (Fin s × Fin mP) ℂ) (k l : Fin s) :
    blockTr (invariantPart X) k l = blockTr X k l := by
  rw [invariantPart, blockTr_add, blockTr_scalarTensor, blockTr_jTensor]
  simp only [coefA, of_apply]
  field_simp [planeCard_ne_zero (p := p)]
  ring

theorem blockSum_invariantPart (X : Matrix (Fin s × Fin mP) (Fin s × Fin mP) ℂ) (k l : Fin s) :
    blockSum (invariantPart X) k l = blockSum X k l := by
  rw [invariantPart, blockSum_add, blockSum_scalarTensor, blockSum_jTensor]
  simp only [coefA, coefB, of_apply]
  have h1 := planeCard_ne_zero (p := p)
  have h2 := planeCard_sub_one_ne_zero (p := p)
  field_simp
  ring

theorem planeBlockPerm_comm_invariantPart (g : Matrix.SpecialLinearGroup (Fin 3) (ZMod p))
    (X : Matrix (Fin s × Fin mP) (Fin s × Fin mP) ℂ) :
    planeBlockPerm s g * invariantPart X = invariantPart X * planeBlockPerm s g := by
  rw [invariantPart, Matrix.mul_add, Matrix.add_mul, planeBlockPerm_comm_scalarTensor,
    planeBlockPerm_comm_jTensor]

theorem inner_invariant_sub_invariantPart (X : Matrix (Fin s × Fin mP) (Fin s × Fin mP) ℂ)
    (u : EuclideanSpace ℂ ((Fin s × Fin mP) × (Fin s × Fin mP)))
    (hu : ∀ g, planeBlockPermHS s g u = u) :
    inner ℂ u (toEuclid (X - invariantPart X)) = 0 := by
  set M := ofEuclid u with hMdef
  have hu' : u = toEuclid M := (toEuclid_ofEuclid u).symm
  have hcomm : ∀ g, planeBlockPerm s g * M = M * planeBlockPerm s g := by
    intro g
    have h := hu g
    rw [hu', planeBlockPermHS, conjRep_toEuclid] at h
    have h' := congrArg ofEuclid h
    rw [ofEuclid_toEuclid, ofEuclid_toEuclid] at h'
    calc planeBlockPerm s g * M
        = planeBlockPerm s g * M * ((planeBlockPerm s g)ᴴ * planeBlockPerm s g) := by
          rw [planeBlockPerm_unitary', Matrix.mul_one]
      _ = planeBlockPerm s g * M * (planeBlockPerm s g)ᴴ * planeBlockPerm s g := by
          simp only [Matrix.mul_assoc]
      _ = M * planeBlockPerm s g := by rw [h']
  have hblock : ∀ i j, ∃ a b : ℂ, blockOf M i j = a • 1 + b • allOnes _ := by
    intro i j
    refine eq_of_commute_pointMat _ fun g => ?_
    have e := congrArg (fun Z => blockOf Z i j) (hcomm g)
    simp only [planeBlockPerm, blockOf_blockDiag_mul_apply, blockOf_mul_blockDiag_apply] at e
    exact e.symm
  choose a b hab using hblock
  have hM : M = scalarTensor (Matrix.of a) + jTensor (Matrix.of b) := by
    refine eq_of_blockOf_eq _ _ fun i j => ?_
    rw [hab, blockOf_add_apply, blockOf_scalarTensor, blockOf_jTensor]
    rfl
  rw [hu', hM, inner_scalarTensor_add_jTensor]
  refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun l _ => ?_
  rw [blockTr_sub, blockSum_sub, blockTr_invariantPart, blockSum_invariantPart]
  simp

theorem hsSq_sub_invariantPart_le (X : Matrix (Fin s × Fin mP) (Fin s × Fin mP) ℂ) :
    hsSq (X - invariantPart X) ≤
      39600 ^ 2 * (hsSq (planeBlockPerm s (elemA p) * X - X * planeBlockPerm s (elemA p)) +
        hsSq (planeBlockPerm s (cycB p) * X - X * planeBlockPerm s (cycB p))) := by
  set Y := X - invariantPart X with hY
  have hgap := sl3SpectralGap p _ (planeBlockPermHS s) (toEuclid Y)
    (fun u hu => inner_invariant_sub_invariantPart X u hu)
  have hdisp : ∀ g, ‖planeBlockPermHS s g (toEuclid Y) - toEuclid Y‖ ^ 2 =
      hsSq (planeBlockPerm s g * X - X * planeBlockPerm s g) := by
    intro g
    rw [planeBlockPermHS, conjRep_toEuclid, ← toEuclid_sub, norm_toEuclid_sq,
      norm_conj_sub _ _ (planeBlockPerm_unitary g) (planeBlockPerm_unitary' g)]
    congr 1
    rw [hY, Matrix.mul_sub, Matrix.sub_mul, planeBlockPerm_comm_invariantPart]
    abel
  set A := ‖planeBlockPermHS s (elemA p) (toEuclid Y) - toEuclid Y‖ with hAdef
  set B := ‖planeBlockPermHS s (cycB p) (toEuclid Y) - toEuclid Y‖ with hBdef
  rw [← hdisp (elemA p), ← hdisp (cycB p), ← norm_toEuclid_sq]
  have h0 : 0 ≤ ‖toEuclid Y‖ := norm_nonneg _
  have hsq := pow_le_pow_left₀ h0 hgap 2
  have hA0 : 0 ≤ A := norm_nonneg _
  have hB0 : 0 ≤ B := norm_nonneg _
  have hmax : (max A B) ^ 2 ≤ A ^ 2 + B ^ 2 := by
    rcases max_cases A B with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> nlinarith
  nlinarith [hsq, hmax]

theorem norm_blockTr_le (P : Matrix (Fin s × Fin mP) (Fin s × Fin mP) ℂ) (hP : Pᴴ = P)
    (hP2 : P * P = P) (k l : Fin s) : ‖blockTr P k l‖ ≤ mP := by
  refine (norm_sum_le _ _).trans ?_
  calc ∑ x, ‖P (k, x) (l, x)‖ ≤ ∑ _x : Fin mP, (1 : ℝ) :=
        Finset.sum_le_sum fun x _ => norm_projection_apply_le P hP hP2 _ _
    _ = mP := by simp

def blockIndicator (k : Fin s) : Fin s × Fin mP → ℂ := fun a => if a.1 = k then 1 else 0

theorem norm_blockIndicator (k : Fin s) :
    ‖(WithLp.toLp 2 (blockIndicator (p := p) k) : EuclideanSpace ℂ (Fin s × Fin mP))‖ =
      Real.sqrt mP := by
  rw [EuclideanSpace.norm_eq]
  congr 1
  rw [Fintype.sum_prod_type, Finset.sum_eq_single k]
  · simp [blockIndicator]
  · intro b _ hb
    simp [blockIndicator, hb]
  · intro h
    exact absurd (Finset.mem_univ k) h

theorem norm_blockSum_le (P : Matrix (Fin s × Fin mP) (Fin s × Fin mP) ℂ) (hP : Pᴴ = P)
    (hP2 : P * P = P) (k l : Fin s) : ‖blockSum P k l‖ ≤ mP := by
  have h := norm_star_dotProduct_projection_le P hP hP2 (blockIndicator (p := p) k)
    (blockIndicator l)
  rw [norm_blockIndicator, norm_blockIndicator, Real.mul_self_sqrt (Nat.cast_nonneg _)] at h
  have e : star (blockIndicator (p := p) k) ⬝ᵥ (P *ᵥ blockIndicator l) = blockSum P k l := by
    have hs : star (blockIndicator (p := p) k) = blockIndicator k := by
      funext a
      simp only [blockIndicator, Pi.star_apply]
      split_ifs <;> simp
    rw [hs]
    simp only [dotProduct, mulVec, blockIndicator, Fintype.sum_prod_type, ite_mul, one_mul,
      zero_mul, mul_ite, mul_one, mul_zero, blockSum]
    rw [Finset.sum_eq_single k]
    · simp only [↓reduceIte]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_eq_single l]
      · simp
      · intro b _ hb
        simp [hb]
      · intro hl
        exact absurd (Finset.mem_univ l) hl
    · intro b _ hb
      simp [hb]
    · intro hk
      exact absurd (Finset.mem_univ k) hk
  rwa [e] at h

theorem norm_coefB_le (P : Matrix (Fin s × Fin mP) (Fin s × Fin mP) ℂ) (hP : Pᴴ = P)
    (hP2 : P * P = P) (k l : Fin s) : ‖coefB P k l‖ ≤ 2 / ((mP : ℝ) - 1) := by
  have hm := two_le_planeCard (p := p)
  have hmR : (2 : ℝ) ≤ mP := by exact_mod_cast hm
  simp only [coefB, of_apply, norm_div, norm_mul]
  have e1 : ‖(mP : ℂ)‖ = mP := by simp
  have e2 : ‖(mP : ℂ) - 1‖ = (mP : ℝ) - 1 := by
    rw [show (mP : ℂ) - 1 = (((mP : ℝ) - 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_of_nonneg (by linarith)]
  rw [e1, e2, div_le_div_iff₀ (by nlinarith) (by linarith)]
  have h1 := norm_sub_le (blockSum P k l) (blockTr P k l)
  have h2 := norm_blockSum_le P hP hP2 k l
  have h3 := norm_blockTr_le P hP hP2 k l
  nlinarith

theorem hsSq_jTensor_coefB_le (P : Matrix (Fin s × Fin mP) (Fin s × Fin mP) ℂ) (hP : Pᴴ = P)
    (hP2 : P * P = P) : hsSq (jTensor (m := mP) (coefB P)) ≤ 16 * (s : ℝ) ^ 2 := by
  have hm := two_le_planeCard (p := p)
  have hmR : (2 : ℝ) ≤ mP := by exact_mod_cast hm
  rw [hsSq_jTensor]
  have hb : ∀ k l, ‖coefB P k l‖ ^ 2 ≤ (2 / ((mP : ℝ) - 1)) ^ 2 := fun k l =>
    pow_le_pow_left₀ (norm_nonneg _) (norm_coefB_le P hP hP2 k l) 2
  have hsum : ∑ k, ∑ l, ‖coefB P k l‖ ^ 2 ≤ (s : ℝ) ^ 2 * (2 / ((mP : ℝ) - 1)) ^ 2 := by
    calc ∑ k, ∑ l, ‖coefB P k l‖ ^ 2 ≤ ∑ _k : Fin s, ∑ _l : Fin s, (2 / ((mP : ℝ) - 1)) ^ 2 :=
          Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => hb k l
      _ = (s : ℝ) ^ 2 * (2 / ((mP : ℝ) - 1)) ^ 2 := by simp [sq]; ring
  have hfrac : (mP : ℝ) ^ 2 * (2 / ((mP : ℝ) - 1)) ^ 2 ≤ 16 := by
    rw [div_pow, ← mul_div_assoc, div_le_iff₀ (by nlinarith)]
    nlinarith
  calc (mP : ℝ) ^ 2 * ∑ k, ∑ l, ‖coefB P k l‖ ^ 2
      ≤ (mP : ℝ) ^ 2 * ((s : ℝ) ^ 2 * (2 / ((mP : ℝ) - 1)) ^ 2) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = (s : ℝ) ^ 2 * ((mP : ℝ) ^ 2 * (2 / ((mP : ℝ) - 1)) ^ 2) := by ring
    _ ≤ (s : ℝ) ^ 2 * 16 := mul_le_mul_of_nonneg_left hfrac (by positivity)
    _ = 16 * (s : ℝ) ^ 2 := by ring

theorem hsSq_diag_coefB_le (P : Matrix (Fin s × Fin mP) (Fin s × Fin mP) ℂ) (hP : Pᴴ = P)
    (hP2 : P * P = P) :
    hsSq (scalarTensor (n := mP) (diagonal fun k => -coefB P k k)) ≤ 8 * s := by
  have hm := two_le_planeCard (p := p)
  have hmR : (2 : ℝ) ≤ mP := by exact_mod_cast hm
  rw [hsSq_scalarTensor]
  have hsum : ∑ i, ∑ j, ‖(diagonal fun k => -coefB P k k) i j‖ ^ 2 ≤
      (s : ℝ) * (2 / ((mP : ℝ) - 1)) ^ 2 := by
    have e : ∀ i, ∑ j, ‖(diagonal fun k => -coefB P k k) i j‖ ^ 2 = ‖coefB P i i‖ ^ 2 := by
      intro i
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj
        simp [diagonal_apply_ne _ (Ne.symm hj)]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    simp only [e]
    calc ∑ i, ‖coefB P i i‖ ^ 2 ≤ ∑ _i : Fin s, (2 / ((mP : ℝ) - 1)) ^ 2 :=
          Finset.sum_le_sum fun i _ =>
            pow_le_pow_left₀ (norm_nonneg _) (norm_coefB_le P hP hP2 i i) 2
      _ = (s : ℝ) * (2 / ((mP : ℝ) - 1)) ^ 2 := by simp
  have hfrac : (mP : ℝ) * (2 / ((mP : ℝ) - 1)) ^ 2 ≤ 8 := by
    rw [div_pow, ← mul_div_assoc, div_le_iff₀ (by nlinarith)]
    nlinarith
  calc (mP : ℝ) * ∑ i, ∑ j, ‖(diagonal fun k => -coefB P k k) i j‖ ^ 2
      ≤ (mP : ℝ) * ((s : ℝ) * (2 / ((mP : ℝ) - 1)) ^ 2) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = (s : ℝ) * ((mP : ℝ) * (2 / ((mP : ℝ) - 1)) ^ 2) := by ring
    _ ≤ (s : ℝ) * 8 := mul_le_mul_of_nonneg_left hfrac (by positivity)
    _ = 8 * s := by ring

variable [NeZero s]

theorem offDiag_le_fourierDiag_commutator (hs : s = 2 * h) (hm : 2 * s ≤ mP)
    (c : Matrix (Fin s) (Fin s) ℂ) :
    hsSq (scalarTensor (n := mP) (Matrix.of fun i j => if i = j then 0 else c i j)) ≤
      hsSq (fourierDiag s h mP * scalarTensor c - scalarTensor c * fourierDiag s h mP) := by
  rw [hsSq_scalarTensor, hsSq_blocks, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [blockOf_sub_apply, fourierDiag, blockOf_blockDiag_mul_apply, blockOf_mul_blockDiag_apply,
    blockOf_scalarTensor, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul,
    ← smul_sub, hsSq_smul_matrix]
  by_cases hij : i = j
  · simp only [hij, of_apply, ↓reduceIte, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero]
    exact mul_nonneg (sq_nonneg _) (hsSq_nonneg _)
  · simp only [of_apply, hij, ↓reduceIte]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (hsSq_fourierPhase_sub hs hm hij) (sq_nonneg _)

theorem fourierBlock_spectral (hs : s = 2 * h) (hm : 2 * s ≤ mP)
    (P : Matrix (Fin s × Fin mP) (Fin s × Fin mP) ℂ) (hP : Pᴴ = P) (hP2 : P * P = P) :
    hsSq (P - ∑ i, ((∑ a, P (i, a) (i, a)) / (mP : ℂ)) • blockProj i) ≤
      27 * 39600 ^ 2 * (hsSq (planeBlockPerm s (elemA p) * P - P * planeBlockPerm s (elemA p)) +
        hsSq (planeBlockPerm s (cycB p) * P - P * planeBlockPerm s (cycB p)) +
        hsSq (fourierDiag s h mP * P - P * fourierDiag s h mP)) + 675 * (s : ℝ) ^ 2 := by
  set D := fourierDiag s h mP with hD
  set v := P - invariantPart P with hv
  set offA : Matrix (Fin s) (Fin s) ℂ := Matrix.of fun i j => if i = j then 0 else coefA P i j
    with hoffA
  set dB : Matrix (Fin s) (Fin s) ℂ := diagonal fun k => -coefB P k k with hdB
  have hsplit : P - ∑ i, ((∑ a, P (i, a) (i, a)) / (mP : ℂ)) • blockProj i =
      v + scalarTensor offA + scalarTensor dB + jTensor (coefB P) := by
    have e : coefA P = offA + dB + diagonal fun i => (∑ a, P (i, a) (i, a)) / (mP : ℂ) := by
      ext i j
      simp only [hoffA, hdB, coefA, Matrix.add_apply, of_apply, diagonal_apply, blockTr]
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte]
        ring
      · simp [hij]
    rw [sum_smul_blockProj_eq, hv, invariantPart, e, scalarTensor_add, scalarTensor_add]
    abel
  set nv := ‖toEuclid v‖ with hnv
  set nC := ‖toEuclid (D * P - P * D)‖ with hnC
  have hJ : ‖toEuclid (jTensor (m := mP) (coefB P))‖ ≤ 4 * s := by
    rw [norm_toEuclid_eq_sqrt]
    calc Real.sqrt (hsSq (jTensor (m := mP) (coefB P))) ≤ Real.sqrt (16 * (s : ℝ) ^ 2) :=
          Real.sqrt_le_sqrt (hsSq_jTensor_coefB_le P hP hP2)
      _ = 4 * s := by
          rw [show (16 : ℝ) * (s : ℝ) ^ 2 = (4 * s) ^ 2 by ring,
            Real.sqrt_sq (by positivity)]
  have hdBn : ‖toEuclid (scalarTensor (n := mP) dB)‖ ≤ 3 * s := by
    rw [norm_toEuclid_eq_sqrt]
    have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne s)
    calc Real.sqrt (hsSq (scalarTensor (n := mP) dB)) ≤ Real.sqrt ((3 * s) ^ 2) := by
          refine Real.sqrt_le_sqrt ((hsSq_diag_coefB_le P hP hP2).trans ?_)
          nlinarith
      _ = 3 * s := Real.sqrt_sq (by positivity)
  have hcommA : D * scalarTensor (coefA P) - scalarTensor (coefA P) * D =
      (D * P - P * D) - (D * v - v * D) - (D * jTensor (coefB P) - jTensor (coefB P) * D) := by
    rw [hv, invariantPart]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul]
    abel
  have hoff : ‖toEuclid (scalarTensor (n := mP) offA)‖ ≤ nC + 2 * nv + 8 * s := by
    have h1 : ‖toEuclid (scalarTensor (n := mP) offA)‖ ≤
        ‖toEuclid (D * scalarTensor (coefA P) - scalarTensor (coefA P) * D)‖ := by
      rw [norm_toEuclid_eq_sqrt, norm_toEuclid_eq_sqrt]
      exact Real.sqrt_le_sqrt (offDiag_le_fourierDiag_commutator hs hm (coefA P))
    rw [hcommA] at h1
    refine h1.trans ?_
    refine (norm_toEuclid_sub_le _ _).trans ?_
    have h2 := norm_toEuclid_sub_le (D * P - P * D) (D * v - v * D)
    have h3 := norm_toEuclid_commutator_le D v fourierDiag_unitary fourierDiag_unitary'
    have h4 := norm_toEuclid_commutator_le D (jTensor (coefB P)) fourierDiag_unitary
      fourierDiag_unitary'
    linarith
  have htot : ‖toEuclid (P - ∑ i, ((∑ a, P (i, a) (i, a)) / (mP : ℂ)) • blockProj i)‖ ≤
      3 * nv + nC + 15 * s := by
    rw [hsplit]
    refine (norm_toEuclid_add_le _ _).trans ?_
    have h1 := norm_toEuclid_add_le (v + scalarTensor offA) (scalarTensor dB)
    have h2 := norm_toEuclid_add_le v (scalarTensor (n := mP) offA)
    linarith
  have hgap := hsSq_sub_invariantPart_le (s := s) P
  rw [← hv] at hgap
  have hnv2 : nv ^ 2 = hsSq v := norm_toEuclid_sq v
  have hnC2 : nC ^ 2 = hsSq (D * P - P * D) := norm_toEuclid_sq _
  rw [← norm_toEuclid_sq]
  have h0 : 0 ≤ ‖toEuclid (P - ∑ i, ((∑ a, P (i, a) (i, a)) / (mP : ℂ)) • blockProj i)‖ :=
    norm_nonneg _
  have hsq := pow_le_pow_left₀ h0 htot 2
  have hnv0 : 0 ≤ nv := norm_nonneg _
  have hnC0 : 0 ≤ nC := norm_nonneg _
  have hA := hsSq_nonneg (planeBlockPerm s (elemA p) * P - P * planeBlockPerm s (elemA p))
  have hB := hsSq_nonneg (planeBlockPerm s (cycB p) * P - P * planeBlockPerm s (cycB p))
  have hthree : (3 * nv + nC + 15 * s) ^ 2 ≤ 3 * (9 * nv ^ 2 + nC ^ 2 + 225 * (s : ℝ) ^ 2) := by
    nlinarith [sq_nonneg (3 * nv - nC), sq_nonneg (3 * nv - 15 * s), sq_nonneg (nC - 15 * s)]
  nlinarith

end Spectral

end

end B0174
