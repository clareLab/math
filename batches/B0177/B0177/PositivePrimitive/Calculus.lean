module

public import B0177.PositivePrimitive.Formula

@[expose] public section

namespace B0177

open Matrix

universe u

variable {R : Type u} [Ring R]

theorem SylvesterRank.rankOn_one (r : SylvesterRank R) {ι : Type*} [Fintype ι] [DecidableEq ι] :
    r.rankOn (1 : Matrix ι ι R) = Fintype.card ι := by
  rw [r.rankOn_eq (1 : Matrix ι ι R) (Fintype.equivFin ι).symm (Fintype.equivFin ι).symm,
    Matrix.submatrix_one_equiv, r.rank_one_eq]

namespace PPFormula

variable {ν ν' ν₁ ν₂ ι : Type} [Fintype ν] [Fintype ν'] [Fintype ν₁] [Fintype ν₂]
variable (r : SylvesterRank R)

theorem dim_eq_zeroFiber_add_proj (φ : PPFormula R (ν₁ ⊕ ν₂)) :
    φ.dim r = φ.zeroFiber.dim r + φ.proj.dim r := by
  have h : fromCols (φ.A.submatrix id Sum.inr) (fromCols (φ.A.submatrix id Sum.inl) φ.B) =
      (fromCols φ.A φ.B).submatrix (Equiv.refl φ.rel)
        ((Equiv.sumAssoc ν₂ ν₁ φ.wit).symm.trans
          (Equiv.sumCongr (Equiv.sumComm ν₂ ν₁) (Equiv.refl φ.wit))) := by
    ext i (j | j | l) <;> simp
  show (Fintype.card (ν₁ ⊕ ν₂) : ℝ) - r.rankOn (fromCols φ.A φ.B) + r.rankOn φ.B =
    ((Fintype.card ν₁ : ℝ) - r.rankOn (fromCols (φ.A.submatrix id Sum.inl) φ.B) +
      r.rankOn φ.B) +
    ((Fintype.card ν₂ : ℝ) - r.rankOn (fromCols (φ.A.submatrix id Sum.inr)
      (fromCols (φ.A.submatrix id Sum.inl) φ.B)) +
      r.rankOn (fromCols (φ.A.submatrix id Sum.inl) φ.B))
  rw [h, r.rankOn_submatrix_equiv, Fintype.card_sum, Nat.cast_add]
  ring

theorem dim_reindex (e : ν' ≃ ν) (φ : PPFormula R ν) : (φ.reindex e).dim r = φ.dim r := by
  have h : fromCols (φ.A.submatrix id e) φ.B =
      (fromCols φ.A φ.B).submatrix (Equiv.refl φ.rel) (Equiv.sumCongr e (Equiv.refl φ.wit)) := by
    ext i (j | l) <;> simp
  show (Fintype.card ν' : ℝ) - r.rankOn (fromCols (φ.A.submatrix id e) φ.B) + r.rankOn φ.B =
    (Fintype.card ν : ℝ) - r.rankOn (fromCols φ.A φ.B) + r.rankOn φ.B
  rw [h, r.rankOn_submatrix_equiv, Fintype.card_congr e]

theorem dim_top : (top ν : PPFormula R ν).dim r = Fintype.card ν := by
  show (Fintype.card ν : ℝ) - r.rankOn (fromCols (0 : Matrix Empty ν R)
    (0 : Matrix Empty Empty R)) + r.rankOn (0 : Matrix Empty Empty R) = _
  rw [fromCols_zero, r.rankOn_zero, r.rankOn_zero]
  ring

theorem dim_ker [Fintype ι] (P : Matrix ι ν R) :
    (ker P).dim r = Fintype.card ν - r.rankOn P := by
  have h : fromCols P (0 : Matrix ι Empty R) =
      P.submatrix (Equiv.refl ι) (Equiv.sumEmpty ν Empty) := by
    ext i (j | j)
    · simp
    · exact j.elim
  show (Fintype.card ν : ℝ) - r.rankOn (fromCols P (0 : Matrix ι Empty R)) +
    r.rankOn (0 : Matrix ι Empty R) = _
  rw [h, r.rankOn_submatrix_equiv, r.rankOn_zero, add_zero]

theorem dim_bot [DecidableEq ν] : (bot ν : PPFormula R ν).dim r = 0 := by
  rw [bot, dim_ker, r.rankOn_one, sub_self]

theorem dim_nonneg (φ : PPFormula R ν) : 0 ≤ φ.dim r := by
  classical
  calc (0 : ℝ) = (bot ν : PPFormula R ν).dim r := (dim_bot r).symm
    _ ≤ φ.dim r := dim_le_of_implies r fun M _ _ x hx => by
      rw [mem_bot_sol] at hx
      rw [hx]
      exact zero_mem_sol φ

theorem dim_le_card (φ : PPFormula R ν) : φ.dim r ≤ Fintype.card ν :=
  (dim_le_of_implies r fun _ _ _ x _ => mem_top_sol x).trans_eq (dim_top r)

theorem dim_eq_zeroFiber_add_proj_swap (φ : PPFormula R (ν₁ ⊕ ν₂)) :
    φ.dim r = (φ.reindex (Equiv.sumComm ν₂ ν₁)).zeroFiber.dim r +
      (φ.reindex (Equiv.sumComm ν₂ ν₁)).proj.dim r := by
  rw [← dim_eq_zeroFiber_add_proj, dim_reindex]

section Semantics

variable {M : Type*} [AddCommGroup M] [Module R M]

theorem mem_zeroFiber_reindex_sol (φ : PPFormula R (ν₁ ⊕ ν₂)) (x : ν₂ → M) :
    x ∈ (φ.reindex (Equiv.sumComm ν₂ ν₁)).zeroFiber.sol M ↔
      Sum.elim (0 : ν₁ → M) x ∈ φ.sol M := by
  rw [mem_zeroFiber_sol, mem_reindex_sol]
  have h : Sum.elim x (0 : ν₁ → M) ∘ (Equiv.sumComm ν₂ ν₁).symm =
      Sum.elim (0 : ν₁ → M) x := by
    ext (i | i) <;> simp
  rw [h]

theorem mem_proj_reindex_sol (φ : PPFormula R (ν₁ ⊕ ν₂)) (x : ν₁ → M) :
    x ∈ (φ.reindex (Equiv.sumComm ν₂ ν₁)).proj.sol M ↔
      ∃ x₂ : ν₂ → M, Sum.elim x x₂ ∈ φ.sol M := by
  rw [mem_proj_sol]
  refine exists_congr fun x₂ => ?_
  rw [mem_reindex_sol]
  have h : (Sum.elim x₂ x : ν₂ ⊕ ν₁ → M) ∘ (Equiv.sumComm ν₂ ν₁).symm = Sum.elim x x₂ := by
    ext (i | i) <;> simp
  rw [h]

end Semantics

theorem dim_graph [DecidableEq ν'] (P : Matrix ν' ν R) (φ : PPFormula R ν) :
    (graph P φ).dim r = φ.dim r := by
  rw [dim_eq_zeroFiber_add_proj_swap r (graph P φ)]
  have h1 : ((graph P φ).reindex (Equiv.sumComm ν' ν)).zeroFiber.dim r =
      (bot ν' : PPFormula R ν').dim r := by
    refine dim_eq_of_sol_eq r fun M _ _ => ?_
    ext z
    rw [mem_zeroFiber_reindex_sol, mem_graph_sol, mem_bot_sol, smulVec_zero]
    exact ⟨fun h => h.2.symm, fun h => ⟨zero_mem_sol φ, h.symm⟩⟩
  have h2 : ((graph P φ).reindex (Equiv.sumComm ν' ν)).proj.dim r = φ.dim r := by
    refine dim_eq_of_sol_eq r fun M _ _ => ?_
    ext x
    rw [mem_proj_reindex_sol]
    simp only [mem_graph_sol]
    exact ⟨fun ⟨_, h, _⟩ => h, fun h => ⟨_, h, rfl⟩⟩
  rw [h1, h2, dim_bot, zero_add]

theorem dim_eq_kernel_add_map [DecidableEq ν'] (P : Matrix ν' ν R) (φ : PPFormula R ν) :
    φ.dim r = (graph P φ).zeroFiber.dim r + (map P φ).dim r := by
  rw [← dim_graph r P φ]
  exact dim_eq_zeroFiber_add_proj r (graph P φ)

theorem dim_map_le [DecidableEq ν'] (P : Matrix ν' ν R) (φ : PPFormula R ν) :
    (map P φ).dim r ≤ φ.dim r := by
  rw [dim_eq_kernel_add_map r P φ]
  linarith [dim_nonneg r (graph P φ).zeroFiber]

theorem dim_map_top [DecidableEq ν'] (P : Matrix ν' ν R) :
    (map P (top ν)).dim r = r.rankOn P := by
  have h := dim_eq_kernel_add_map r P (top ν)
  have hk : (graph P (top ν)).zeroFiber.dim r = (ker P).dim r := by
    refine dim_eq_of_sol_eq r fun M _ _ => ?_
    ext x
    rw [mem_kernel_sol, mem_ker_sol]
    exact ⟨fun h => h.2, fun h => ⟨mem_top_sol x, h⟩⟩
  rw [dim_top, hk, dim_ker] at h
  linarith

theorem dim_prod (φ : PPFormula R ν₁) (ψ : PPFormula R ν₂) :
    (φ.prod ψ).dim r = φ.dim r + ψ.dim r := by
  rw [dim_eq_zeroFiber_add_proj r (φ.prod ψ)]
  congr 1
  · refine dim_eq_of_sol_eq r fun M _ _ => ?_
    ext x
    rw [mem_zeroFiber_sol, mem_prod_sol]
    exact ⟨fun h => h.1, fun h => ⟨h, zero_mem_sol ψ⟩⟩
  · refine dim_eq_of_sol_eq r fun M _ _ => ?_
    ext x
    rw [mem_proj_sol]
    simp only [mem_prod_sol]
    exact ⟨fun ⟨_, h⟩ => h.2, fun h => ⟨0, zero_mem_sol φ, h⟩⟩

theorem dim_sup_add_dim_inf [DecidableEq ν] (φ ψ : PPFormula R ν) :
    (φ.sup ψ).dim r + (φ.inf ψ).dim r = φ.dim r + ψ.dim r := by
  let P : PPFormula R (ν ⊕ ν) :=
    (φ.comap (fromCols (-1 : Matrix ν ν R) 1)).inf (ψ.comap (fromCols (1 : Matrix ν ν R) 0))
  have hP : ∀ (M : Type u) [AddCommGroup M] [Module R M] (w s : ν → M),
      Sum.elim w s ∈ P.sol M ↔ -w + s ∈ φ.sol M ∧ w ∈ ψ.sol M := by
    intro M _ _ w s
    rw [mem_inf_sol, mem_comap_sol, mem_comap_sol, fromCols_smulVec, fromCols_smulVec,
      neg_smulVec, one_smulVec, one_smulVec, zero_smulVec, add_zero]
  have h1 := dim_eq_zeroFiber_add_proj r P
  have h2 := dim_eq_zeroFiber_add_proj_swap r P
  have e1 : P.zeroFiber.dim r = (φ.inf ψ).dim r := by
    refine dim_eq_of_sol_eq r fun M _ _ => ?_
    ext w
    rw [mem_zeroFiber_sol, hP, mem_inf_sol, add_zero, neg_mem_sol_iff]
  have e2 : P.proj.dim r = (φ.sup ψ).dim r := by
    refine dim_eq_of_sol_eq r fun M _ _ => ?_
    ext s
    rw [mem_proj_sol, mem_sup_sol]
    simp only [hP]
    constructor
    · rintro ⟨w, hw, hw'⟩
      exact ⟨_, hw, w, hw', by abel⟩
    · rintro ⟨x, hx, x', hx', rfl⟩
      have h : -x' + (x + x') = x := by abel
      exact ⟨x', by rwa [h], hx'⟩
  have e3 : (P.reindex (Equiv.sumComm ν ν)).zeroFiber.dim r = φ.dim r := by
    refine dim_eq_of_sol_eq r fun M _ _ => ?_
    ext s
    rw [mem_zeroFiber_reindex_sol, hP, neg_zero, zero_add]
    exact ⟨fun h => h.1, fun h => ⟨h, zero_mem_sol ψ⟩⟩
  have e4 : (P.reindex (Equiv.sumComm ν ν)).proj.dim r = ψ.dim r := by
    refine dim_eq_of_sol_eq r fun M _ _ => ?_
    ext w
    rw [mem_proj_reindex_sol]
    simp only [hP]
    refine ⟨fun ⟨_, h⟩ => h.2, fun h => ⟨w, ?_, h⟩⟩
    rw [neg_add_cancel]
    exact zero_mem_sol φ
  linarith

end PPFormula

end B0177
