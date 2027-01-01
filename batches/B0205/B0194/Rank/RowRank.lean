module

public import B0194.Lemmas

@[expose] public noncomputable section

namespace B0194

open Module Matrix Submodule

variable {E ι κ μ ν : Type*} [DivisionRing E]

theorem rowRank_eq_range [Fintype ι] (A : Matrix ι κ E) :
    rowRank A = finrank E (LinearMap.range A.vecMulLinear) := by
  rw [range_vecMulLinear]
  rfl

theorem rowRank_zero (ι κ E : Type*) [DivisionRing E] :
    rowRank (0 : Matrix ι κ E) = 0 := by
  have he : span E (Set.range (0 : Matrix ι κ E)) = ⊥ := by
    refine eq_bot_iff.mpr (span_le.mpr ?_)
    rintro _ ⟨i, rfl⟩
    exact zero_mem _
  rw [rowRank, he, finrank_bot]

theorem rowRank_one (ι E : Type*) [Fintype ι] [DecidableEq ι] [DivisionRing E] :
    rowRank (1 : Matrix ι ι E) = Fintype.card ι := by
  have he : (1 : Matrix ι ι E).vecMulLinear = LinearMap.id :=
    LinearMap.ext fun v => Matrix.vecMul_one v
  rw [rowRank_eq_range, he, LinearMap.range_id, finrank_top, finrank_pi]

theorem rowRank_submatrix_equiv {α β : Type*} (A : Matrix ι κ E)
    (e : α ≃ ι) (f : β ≃ κ) : rowRank (A.submatrix e f) = rowRank A := by
  let L : (κ → E) ≃ₗ[E] (β → E) :=
    { toFun := fun v => v ∘ f
      invFun := fun v => v ∘ f.symm
      left_inv := fun v => by funext i; simp
      right_inv := fun v => by funext i; simp
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have he : Set.range (A.submatrix e f) = L.toLinearMap '' Set.range A := by
    ext v
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨_, ⟨e i, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      obtain ⟨j, rfl⟩ := e.surjective i
      exact ⟨j, rfl⟩
  rw [rowRank, he, ← Submodule.map_span, LinearEquiv.finrank_map_eq]
  rfl

variable [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν]

omit [Fintype μ] in
theorem rowRank_mul_le (A : Matrix ι κ E) (B : Matrix κ μ E) :
    rowRank (A * B) ≤ rowRank A ∧ rowRank (A * B) ≤ rowRank B := by
  have he : (A * B).vecMulLinear = B.vecMulLinear.comp A.vecMulLinear := by
    apply LinearMap.ext
    intro x
    exact (Matrix.vecMul_vecMul x A B).symm
  rw [rowRank_eq_range, he, rowRank_eq_range, rowRank_eq_range]
  exact ⟨by rw [LinearMap.range_comp]; exact Submodule.finrank_map_le _ _,
    Submodule.finrank_mono (LinearMap.range_comp_le_range _ _)⟩

omit [Fintype ι] [Fintype ν] in
theorem rowRank_fromBlocks (A : Matrix ι κ E) (C : Matrix ι μ E) (B : Matrix ν μ E) :
    rowRank A + rowRank B ≤ rowRank (fromBlocks A C 0 B) ∧
    rowRank (fromBlocks A 0 0 B) = rowRank A + rowRank B := by
  let L : (κ → E) →ₗ[E] (κ ⊕ μ → E) :=
    { toFun := fun v => Sum.elim v 0
      map_add' := fun _ _ => by ext (_ | _) <;> simp
      map_smul' := fun _ _ => by ext (_ | _) <;> simp }
  let R : (μ → E) →ₗ[E] (κ ⊕ μ → E) :=
    { toFun := fun v => Sum.elim 0 v
      map_add' := fun _ _ => by ext (_ | _) <;> simp
      map_smul' := fun _ _ => by ext (_ | _) <;> simp }
  let P : (κ ⊕ μ → E) →ₗ[E] (κ → E) :=
    { toFun := fun v => v ∘ Sum.inl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let U := span E (Set.range A)
  let V := span E (Set.range B)
  have hl (X : Matrix ι μ E) : rowRank A + rowRank B ≤ rowRank (fromBlocks A X 0 B) := by
    let W := span E (Set.range (fromBlocks A X 0 B))
    have hu : U ≤ W.map P := by
      apply span_le.mpr
      rintro _ ⟨i, rfl⟩
      exact ⟨_, subset_span ⟨Sum.inl i, rfl⟩, rfl⟩
    have hv : V.map R ≤ W ⊓ LinearMap.ker P := by
      unfold V
      rw [Submodule.map_span]
      apply span_le.mpr
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      refine ⟨subset_span ⟨Sum.inr i, ?_⟩, rfl⟩
      funext j
      cases j <;> rfl
    have hi : Function.Injective R := fun _ _ h => funext fun j => congrFun h (Sum.inr j)
    have hd := (P.domRestrict W).finrank_range_add_finrank_ker
    rw [LinearMap.range_domRestrict, ← Submodule.finrank_map_subtype_eq W
      (LinearMap.ker (P.domRestrict W))] at hd
    have hk : (LinearMap.ker (P.domRestrict W)).map W.subtype = W ⊓ LinearMap.ker P := by
      exact le_antisymm (by rintro _ ⟨v, h, rfl⟩; exact ⟨v.property, h⟩)
        fun v hv => ⟨⟨v, hv.1⟩, hv.2, rfl⟩
    rw [hk] at hd
    have hb := Submodule.finrank_mono hv
    rw [← (Submodule.equivMapOfInjective R hi V).finrank_eq] at hb
    exact (Nat.add_le_add (Submodule.finrank_mono hu) hb).trans_eq hd
  refine ⟨hl C, le_antisymm ?_ (hl 0)⟩
  have hw : span E (Set.range (fromBlocks A 0 0 B)) ≤ U.map L ⊔ V.map R := by
    apply span_le.mpr
    rintro _ ⟨i | i, rfl⟩
    · refine Submodule.mem_sup_left ⟨_, subset_span ⟨i, rfl⟩, ?_⟩
      funext j
      cases j <;> rfl
    · refine Submodule.mem_sup_right ⟨_, subset_span ⟨i, rfl⟩, ?_⟩
      funext j
      cases j <;> rfl
  refine (Submodule.finrank_mono hw).trans ?_
  have hd := Submodule.finrank_sup_add_finrank_inf_eq (U.map L) (V.map R)
  exact (Nat.le.intro hd).trans
    (Nat.add_le_add (Submodule.finrank_map_le L U) (Submodule.finrank_map_le R V))

end B0194
