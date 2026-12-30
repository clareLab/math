module

public import B0192.Propositions
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section

namespace B0192

open Matrix Module

variable {D : Type*} [DivisionRing D] {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ]

def mulVecRight (A : Matrix ι κ D) : (κ → D) →ₗ[Dᵐᵒᵖ] (ι → D) where
  toFun v := A *ᵥ v
  map_add' v w := mulVec_add A v w
  map_smul' c v := by
    funext i
    simp only [mulVec, dotProduct, Pi.smul_apply, MulOpposite.smul_eq_mul_unop,
      RingHom.id_apply, Finset.sum_mul, mul_assoc]

omit [Fintype ι] in
theorem mulVecRight_apply (A : Matrix ι κ D) (v : κ → D) : mulVecRight A v = A *ᵥ v := rfl

omit [Fintype ι] in
theorem mulVecRight_mul (A : Matrix ι κ D) (B : Matrix κ μ D) :
    mulVecRight (A * B) = mulVecRight A ∘ₗ mulVecRight B := by
  ext1 v
  simp only [mulVecRight_apply, LinearMap.comp_apply, mulVec_mulVec]

theorem eq_sum_single [DecidableEq κ] (v : κ → D) :
    v = ∑ l, MulOpposite.op (v l) • Pi.single l (1 : D) := by
  funext k
  simp [Finset.sum_apply, Pi.single_apply, MulOpposite.smul_eq_mul_unop]

def matrixOfLinearMap [DecidableEq κ] (f : (κ → D) →ₗ[Dᵐᵒᵖ] (ι → D)) : Matrix ι κ D :=
  Matrix.of fun i l => f (Pi.single l 1) i

omit [Fintype ι] in
theorem matrixOfLinearMap_mulVec [DecidableEq κ] (f : (κ → D) →ₗ[Dᵐᵒᵖ] (ι → D)) (v : κ → D) :
    matrixOfLinearMap f *ᵥ v = f v := by
  conv_rhs => rw [eq_sum_single v, map_sum]
  funext i
  simp [matrixOfLinearMap, mulVec, dotProduct, Finset.sum_apply, MulOpposite.smul_eq_mul_unop]

omit [Fintype ι] in
theorem ext_of_mulVec [DecidableEq κ] {A B : Matrix ι κ D} (h : ∀ v, A *ᵥ v = B *ᵥ v) :
    A = B := by
  ext i l
  have := congrFun (h (Pi.single l 1)) i
  simpa [mulVec_single] using this

theorem linearIndependent_single [DecidableEq ι] :
    LinearIndependent Dᵐᵒᵖ fun l : ι => (Pi.single l (1 : D) : ι → D) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg l
  have := congrFun hg l
  simp [Finset.sum_apply, Pi.single_apply, MulOpposite.smul_eq_mul_unop] at this
  exact this

theorem span_single [DecidableEq ι] :
    ⊤ ≤ Submodule.span Dᵐᵒᵖ (Set.range fun l : ι => (Pi.single l (1 : D) : ι → D)) := by
  intro v _
  rw [eq_sum_single v]
  exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)

noncomputable def basisSingle (ι : Type*) [Fintype ι] [DecidableEq ι] (D : Type*)
    [DivisionRing D] : Basis ι Dᵐᵒᵖ (ι → D) :=
  Basis.mk linearIndependent_single span_single

instance : Module.Finite Dᵐᵒᵖ (ι → D) := by
  classical
  exact Module.Finite.of_basis (basisSingle ι D)

theorem finrank_pi_opposite : finrank Dᵐᵒᵖ (ι → D) = Fintype.card ι := by
  classical
  exact finrank_eq_card_basis (basisSingle ι D)

theorem isUnit_iff_mulVec_injective [DecidableEq ι] {A : Matrix ι ι D} :
    IsUnit A ↔ ∀ v, A *ᵥ v = 0 → v = 0 := by
  constructor
  · intro hA v hv
    have := congrArg (fun w => Ring.inverse A *ᵥ w) hv
    simpa [mulVec_mulVec, Ring.inverse_mul_cancel A hA] using this
  · intro h
    have hinj : Function.Injective (mulVecRight A) := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      exact h
    have hsurj := LinearMap.injective_iff_surjective.1 hinj
    let e := LinearEquiv.ofBijective (mulVecRight A) ⟨hinj, hsurj⟩
    let C := matrixOfLinearMap (e.symm : (ι → D) →ₗ[Dᵐᵒᵖ] (ι → D))
    have h1 : A * C = 1 := ext_of_mulVec fun v => by
      rw [← mulVec_mulVec, matrixOfLinearMap_mulVec, one_mulVec]
      exact e.apply_symm_apply v
    have h2 : C * A = 1 := ext_of_mulVec fun v => by
      rw [← mulVec_mulVec, matrixOfLinearMap_mulVec, one_mulVec]
      exact e.symm_apply_apply v
    exact ⟨⟨A, C, h1, h2⟩, rfl⟩

noncomputable def columnRank (A : Matrix ι κ D) : ℕ :=
  finrank Dᵐᵒᵖ (Submodule.span Dᵐᵒᵖ (Set.range fun j i => A i j))

theorem rightRank_eq_columnRank {m n : ℕ} (A : Matrix (Fin m) (Fin n) D) :
    rightRank A = columnRank A :=
  rfl

omit [Fintype ι] in
theorem span_columns_eq_range (A : Matrix ι κ D) :
    Submodule.span Dᵐᵒᵖ (Set.range fun j i => A i j) = LinearMap.range (mulVecRight A) := by
  ext x
  rw [Submodule.mem_span_range_iff_exists_fun, LinearMap.mem_range]
  constructor
  · rintro ⟨c, rfl⟩
    refine ⟨fun j => (c j).unop, ?_⟩
    funext i
    simp [mulVecRight_apply, mulVec, dotProduct, Finset.sum_apply, MulOpposite.smul_eq_mul_unop]
  · rintro ⟨v, rfl⟩
    refine ⟨fun j => MulOpposite.op (v j), ?_⟩
    funext i
    simp [mulVecRight_apply, mulVec, dotProduct, Finset.sum_apply, MulOpposite.smul_eq_mul_unop]

omit [Fintype ι] in
theorem columnRank_eq_finrank_range (A : Matrix ι κ D) :
    columnRank A = finrank Dᵐᵒᵖ (LinearMap.range (mulVecRight A)) := by
  rw [columnRank, span_columns_eq_range]

omit [Fintype ι] in
theorem columnRank_le_card (A : Matrix ι κ D) : columnRank A ≤ Fintype.card κ :=
  finrank_range_le_card _

omit [Fintype ι] in
theorem columnRank_mul_le_left (A : Matrix ι κ D) (B : Matrix κ μ D) :
    columnRank (A * B) ≤ columnRank A := by
  rw [columnRank_eq_finrank_range, columnRank_eq_finrank_range]
  refine Submodule.finrank_mono ?_
  rintro _ ⟨v, rfl⟩
  exact ⟨B *ᵥ v, by simp only [mulVecRight_apply, mulVec_mulVec]⟩

omit [Fintype ι] in
theorem columnRank_mul_le_right (A : Matrix ι κ D) (B : Matrix κ μ D) :
    columnRank (A * B) ≤ columnRank B := by
  rw [columnRank_eq_finrank_range, columnRank_eq_finrank_range, mulVecRight_mul,
    LinearMap.range_comp]
  exact Submodule.finrank_map_le _ _

theorem columnRank_one [DecidableEq ι] : columnRank (1 : Matrix ι ι D) = Fintype.card ι := by
  have h : mulVecRight (1 : Matrix ι ι D) = LinearMap.id := by
    refine LinearMap.ext fun v => ?_
    simp [mulVecRight_apply]
  rw [columnRank_eq_finrank_range, h, LinearMap.range_id, finrank_top, finrank_pi_opposite]

theorem columnRank_of_isUnit [DecidableEq ι] {A : Matrix ι ι D} (hA : IsUnit A) :
    columnRank A = Fintype.card ι := by
  refine le_antisymm (columnRank_le_card A) ?_
  calc Fintype.card ι = columnRank (A * Ring.inverse A) := by
        rw [Ring.mul_inverse_cancel A hA, columnRank_one]
    _ ≤ columnRank A := columnRank_mul_le_left _ _

theorem isUnit_of_columnRank_eq [DecidableEq ι] {A : Matrix ι ι D}
    (h : columnRank A = Fintype.card ι) : IsUnit A := by
  have htop : LinearMap.range (mulVecRight A) = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq ?_
    rw [← columnRank_eq_finrank_range, h, finrank_pi_opposite]
  have hsurj : Function.Surjective (mulVecRight A) := LinearMap.range_eq_top.1 htop
  have hinj := LinearMap.injective_iff_surjective.2 hsurj
  rw [isUnit_iff_mulVec_injective]
  intro v hv
  exact hinj (by rw [mulVecRight_apply, hv, map_zero])

theorem isUnit_iff_columnRank_eq [DecidableEq ι] {A : Matrix ι ι D} :
    IsUnit A ↔ columnRank A = Fintype.card ι :=
  ⟨columnRank_of_isUnit, isUnit_of_columnRank_eq⟩

omit [Fintype κ] in
theorem columnRank_submatrix_le {ι' κ' : Type*} [Fintype ι'] [Fintype κ'] (A : Matrix ι κ D)
    (f₁ : ι' → ι) (f₂ : κ' → κ) : columnRank (A.submatrix f₁ f₂) ≤ columnRank A := by
  unfold columnRank
  refine le_trans (Submodule.finrank_mono ?_) (Submodule.finrank_map_le
    (LinearMap.funLeft Dᵐᵒᵖ D f₁) _)
  rw [Submodule.span_le]
  rintro _ ⟨j, rfl⟩
  exact Submodule.mem_map_of_mem (p := Submodule.span Dᵐᵒᵖ (Set.range fun j i => A i j))
    (Submodule.subset_span (Set.mem_range_self (f₂ j)))

theorem columnRank_submatrix {ι' κ' : Type*} [Fintype ι'] [Fintype κ'] (A : Matrix ι κ D)
    (e₁ : ι' ≃ ι) (e₂ : κ' ≃ κ) : columnRank (A.submatrix e₁ e₂) = columnRank A := by
  refine le_antisymm (columnRank_submatrix_le A e₁ e₂) ?_
  have h := columnRank_submatrix_le (A.submatrix e₁ e₂) e₁.symm e₂.symm
  simpa only [submatrix_submatrix, Equiv.self_comp_symm, submatrix_id_id] using h

theorem exists_factorization (A : Matrix ι κ D) :
    ∃ (B : Matrix ι (Fin (columnRank A)) D) (X : Matrix (Fin (columnRank A)) κ D)
      (C : Matrix (Fin (columnRank A)) ι D) (Y : Matrix κ (Fin (columnRank A)) D),
      A = B * X ∧ B = A * Y ∧ C * B = 1 := by
  classical
  let S := Submodule.span Dᵐᵒᵖ (Set.range fun j i => A i j)
  let b : Basis (Fin (columnRank A)) Dᵐᵒᵖ S := Module.finBasis Dᵐᵒᵖ S
  have hcol : ∀ j, (fun i => A i j) ∈ S := fun j => Submodule.subset_span ⟨j, rfl⟩
  have hb : ∀ k, ∃ c : κ → Dᵐᵒᵖ, ∑ j, c j • (fun i => A i j) = (b k : ι → D) := fun k =>
    (Submodule.mem_span_range_iff_exists_fun Dᵐᵒᵖ).1 (b k).2
  choose c hc using hb
  let B : Matrix ι (Fin (columnRank A)) D := Matrix.of fun i k => (b k : ι → D) i
  have hinj : ∀ v, B *ᵥ v = 0 → v = 0 := by
    intro v hv
    have hsum : ∑ k, MulOpposite.op (v k) • b k = 0 := by
      apply Subtype.ext
      funext i
      have := congrFun hv i
      simpa [B, mulVec, dotProduct, Submodule.coe_sum, Finset.sum_apply,
        MulOpposite.smul_eq_mul_unop] using this
    funext k
    have := Fintype.linearIndependent_iff.1 b.linearIndependent _ hsum k
    simpa using this
  have hker : LinearMap.ker (mulVecRight B) = ⊥ := LinearMap.ker_eq_bot'.2 hinj
  obtain ⟨g, hg⟩ := (mulVecRight B).exists_leftInverse_of_injective hker
  refine ⟨B, Matrix.of fun k j => (b.repr ⟨_, hcol j⟩ k).unop, matrixOfLinearMap g,
    Matrix.of fun j k => (c k j).unop, ?_, ?_, ?_⟩
  · ext i j
    have := congrArg (fun s : S => (s : ι → D) i) (b.sum_repr ⟨_, hcol j⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
      MulOpposite.smul_eq_mul_unop] at this
    rw [Matrix.mul_apply]
    exact this.symm
  · ext i k
    have := congrFun (hc k) i
    simp only [Finset.sum_apply, Pi.smul_apply, MulOpposite.smul_eq_mul_unop] at this
    rw [Matrix.mul_apply]
    exact this.symm
  · refine ext_of_mulVec fun v => ?_
    rw [← mulVec_mulVec, matrixOfLinearMap_mulVec, one_mulVec]
    exact congrArg (fun φ : (Fin (columnRank A) → D) →ₗ[Dᵐᵒᵖ] _ => φ v) hg

theorem columnRank_map {E : Type*} [DivisionRing E] (f : D →+* E) (A : Matrix ι κ D) :
    columnRank (A.map f) = columnRank A := by
  classical
  obtain ⟨B, X, C, Y, hBX, hAY, hCB⟩ := exists_factorization A
  apply le_antisymm
  · have e1 : A.map f = B.map f * X.map f := by
      rw [← Matrix.map_mul]
      exact congrArg (fun M => M.map f) hBX
    calc columnRank (A.map f) = columnRank (B.map f * X.map f) := by rw [e1]
      _ ≤ columnRank (B.map f) := columnRank_mul_le_left _ _
      _ ≤ Fintype.card (Fin (columnRank A)) := columnRank_le_card _
      _ = columnRank A := Fintype.card_fin _
  · have h1 : C.map f * A.map f * Y.map f = 1 := by
      rw [← Matrix.map_mul, ← Matrix.map_mul, Matrix.mul_assoc, ← hAY, hCB,
        Matrix.map_one _ (map_zero f) (map_one f)]
    calc columnRank A = columnRank (1 : Matrix (Fin (columnRank A)) (Fin (columnRank A)) E) := by
          rw [columnRank_one, Fintype.card_fin]
      _ = columnRank (C.map f * A.map f * Y.map f) := by rw [h1]
      _ ≤ columnRank (C.map f * A.map f) := columnRank_mul_le_left _ _
      _ ≤ columnRank (A.map f) := columnRank_mul_le_right _ _

end B0192
