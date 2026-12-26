module

public import B0134.Kronecker.Decomposition

@[expose] public section

namespace B0134

open Module B0038 Matrix

universe u

noncomputable section

variable {K : Type u} [Field K] {ι : Type} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem rank_fromCols_eq (y z : Matrix ι ι K) :
    (fromCols y z).rank = rk (y.mulVecLin.coprod z.mulVecLin) := by
  let e := LinearEquiv.sumArrowLequivProdArrow ι ι K K
  have h : (fromCols y z).mulVecLin = y.mulVecLin.coprod z.mulVecLin ∘ₗ e.toLinearMap :=
    LinearMap.ext fun v => by
      simp only [Matrix.mulVecLin_apply, LinearMap.comp_apply, fromCols_mulVec]; rfl
  rw [Matrix.rank, h, LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range e)]
  rfl

omit [DecidableEq ι] in
theorem rank_fromRows_eq (y z : Matrix ι ι K) :
    (fromRows y z).rank = rk (y.mulVecLin.prod z.mulVecLin) := by
  let e := LinearEquiv.sumArrowLequivProdArrow ι ι K K
  have h : (fromRows y z).mulVecLin = e.symm.toLinearMap ∘ₗ y.mulVecLin.prod z.mulVecLin :=
    LinearMap.ext fun v => by
      simp only [Matrix.mulVecLin_apply, LinearMap.comp_apply, fromRows_mulVec]; rfl
  rw [Matrix.rank, h]
  exact rk_comp_of_injective _ _ e.symm.injective

omit [DecidableEq ι] in
theorem rank_toeplitz_eq (y z : Matrix ι ι K) :
    (fromRows (fromCols (fromCols y z) 0) (fromCols (fromCols 0 y) z)).rank =
      rk (toeplitzMap y.mulVecLin z.mulVecLin) := by
  let e₁ := LinearEquiv.sumArrowLequivProdArrow ι ι K K
  let e₃ : ((ι ⊕ ι) ⊕ ι → K) ≃ₗ[K] (ι → K) × (ι → K) × (ι → K) :=
    (LinearEquiv.sumArrowLequivProdArrow (ι ⊕ ι) ι K K).trans
      ((LinearEquiv.prodCongr e₁ (LinearEquiv.refl K (ι → K))).trans
        (LinearEquiv.prodAssoc K (ι → K) (ι → K) (ι → K)))
  have h : (fromRows (fromCols (fromCols y z) 0) (fromCols (fromCols 0 y) z)).mulVecLin =
      e₁.symm.toLinearMap ∘ₗ toeplitzMap y.mulVecLin z.mulVecLin ∘ₗ e₃.toLinearMap := by
    refine LinearMap.ext fun v => ?_
    show fromRows (fromCols (fromCols y z) 0) (fromCols (fromCols 0 y) z) *ᵥ v =
      Sum.elim (y *ᵥ (v ∘ Sum.inl ∘ Sum.inl) + z *ᵥ (v ∘ Sum.inl ∘ Sum.inr))
        (y *ᵥ (v ∘ Sum.inl ∘ Sum.inr) + z *ᵥ (v ∘ Sum.inr))
    simp only [fromRows_mulVec, fromCols_mulVec, zero_mulVec, add_zero, zero_add]; rfl
  have h₁ := rk_comp_of_injective (toeplitzMap y.mulVecLin z.mulVecLin ∘ₗ e₃.toLinearMap)
    e₁.symm.toLinearMap e₁.symm.injective
  unfold rk at h₁ ⊢
  rw [Matrix.rank, h, h₁, LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range e₃)]

theorem mulVecLin_pow (M : Matrix ι ι K) (n : ℕ) : (M ^ n).mulVecLin = M.mulVecLin ^ n := by
  induction n with
  | zero => simp only [pow_zero, Matrix.mulVecLin_one]; rfl
  | succ n ih => simp only [pow_succ, Matrix.mulVecLin_mul, ih]; rfl

theorem mulVec_monomial (a y z : Matrix ι ι K) (e : ℕ × ℕ × ℕ) (v : ι → K) :
    (a ^ e.1 * y ^ e.2.1 * z ^ e.2.2) *ᵥ v =
      (a.mulVecLin ^ e.1 * y.mulVecLin ^ e.2.1 * z.mulVecLin ^ e.2.2) v := by
  rw [← Matrix.mulVecLin_apply, Matrix.mulVecLin_mul, Matrix.mulVecLin_mul, mulVecLin_pow,
    mulVecLin_pow, mulVecLin_pow]; rfl

omit [DecidableEq ι] in
theorem commute_mulVecLin {M N : Matrix ι ι K} (h : M * N = N * M) :
    Commute M.mulVecLin N.mulVecLin := by
  show M.mulVecLin ∘ₗ N.mulVecLin = N.mulVecLin ∘ₗ M.mulVecLin
  rw [← Matrix.mulVecLin_mul, ← Matrix.mulVecLin_mul, h]

omit [DecidableEq ι] in
theorem mulVecLin_mul_eq_zero {M N : Matrix ι ι K} (h : M * N = 0) :
    M.mulVecLin * N.mulVecLin = 0 := by
  show M.mulVecLin ∘ₗ N.mulVecLin = 0
  rw [← Matrix.mulVecLin_mul, h, Matrix.mulVecLin_zero]

omit [DecidableEq ι] in
theorem rank_sub_eq (M N : Matrix ι ι K) : (M - N).rank = rk (M.mulVecLin - N.mulVecLin) :=
  congrArg (fun f => finrank K (LinearMap.range f))
    (LinearMap.ext fun v => Matrix.sub_mulVec M N v)

theorem isCyclicSubmodule_iff {a y z : Matrix ι ι K} {C : Submodule K (ι → K)} :
    Statements.IsCyclicSubmodule a y z C ↔ ∃ v : ι → K, C = Submodule.span K (Set.range
      fun e : ℕ × ℕ × ℕ => (a.mulVecLin ^ e.1 * y.mulVecLin ^ e.2.1 * z.mulVecLin ^ e.2.2) v) := by
  unfold Statements.IsCyclicSubmodule
  simp only [mulVec_monomial]

theorem cocyclic_of_isCocyclicSubmodule {a y z : Matrix ι ι K} {C : Submodule K (ι → K)}
    (h : Statements.IsCocyclicSubmodule a y z C) :
    (∀ x ∈ C, a.mulVecLin x ∈ C ∧ y.mulVecLin x ∈ C ∧ z.mulVecLin x ∈ C) ∧
      ∃ l : Module.Dual K (ι → K), ∀ x ∈ C, (∀ e : ℕ × ℕ × ℕ,
        l ((a.mulVecLin ^ e.1 * y.mulVecLin ^ e.2.1 * z.mulVecLin ^ e.2.2) x) = 0) → x = 0 := by
  obtain ⟨hinv, w, hw⟩ := h
  let l : Module.Dual K (ι → K) :=
    { toFun := fun v => w ⬝ᵥ v
      map_add' := dotProduct_add w
      map_smul' := fun c v => dotProduct_smul c w v }
  refine ⟨fun x hx => hinv x hx, l, fun x hx hx' => hw x hx fun e => ?_⟩
  rw [mulVec_monomial]
  exact hx' e

theorem square_zero_decomposition_bound :
    ∀ (K : Type u) [Field K] (ι : Type) [Fintype ι] [DecidableEq ι] (y₀ z₀ a y z : Matrix ι ι K),
      y₀ * y₀ = 0 → y₀ * z₀ = 0 → z₀ * z₀ = 0 → a * y = y * a → a * z = z * a → y * z = z * y →
      ∀ (k : ℕ) (C : Fin k → Submodule K (ι → K)), iSupIndep C →
        let r : ℤ := (y - y₀).rank + (z - z₀).rank
        let w : ℤ := (Fintype.card ι : ℤ) - finrank K ↥(⨆ i, C i)
        let θ : ℤ := ((fromRows (fromCols (fromCols y₀ z₀) 0) (fromCols (fromCols 0 y₀) z₀)).rank
          : ℤ) - Fintype.card ι
        let Ξ : ℤ := ((fromCols y₀ z₀).rank : ℤ) - (fromRows y₀ z₀).rank
        ((∀ i, Statements.IsCyclicSubmodule a y z (C i)) → θ - 5 * r ≤ 2 * w ∧ -Ξ - 5 * r ≤ w) ∧
          ((∀ i, Statements.IsCocyclicSubmodule a y z (C i)) → Ξ - 8 * r ≤ 2 * w) := by
  intro K _ ι _ _ y₀ z₀ a y z hy₀ hyz₀ hz₀ hay haz hyz k C hC
  dsimp only
  have hn : (Fintype.card ι : ℤ) = finrank K (ι → K) := by
    rw [Module.finrank_fintype_fun_eq_card]
  rw [rank_toeplitz_eq, rank_fromCols_eq, rank_fromRows_eq, rank_sub_eq, rank_sub_eq, hn]
  refine ⟨fun hcyc => ?_, fun hcoc => ?_⟩
  · have h := cyclic_decomposition_bound (mulVecLin_mul_eq_zero hy₀) (mulVecLin_mul_eq_zero hyz₀)
      (mulVecLin_mul_eq_zero hz₀) (commute_mulVecLin hay) (commute_mulVecLin haz)
      (commute_mulVecLin hyz) C hC fun i => isCyclicSubmodule_iff.1 (hcyc i)
    obtain ⟨h₁, h₂⟩ := h
    exact ⟨by omega, by omega⟩
  · have h := cocyclic_decomposition_bound (mulVecLin_mul_eq_zero hy₀)
      (mulVecLin_mul_eq_zero hyz₀) (mulVecLin_mul_eq_zero hz₀) (commute_mulVecLin hay)
      (commute_mulVecLin haz) (commute_mulVecLin hyz) C hC fun i =>
        cocyclic_of_isCocyclicSubmodule (hcoc i)
    omega

end

end B0134
