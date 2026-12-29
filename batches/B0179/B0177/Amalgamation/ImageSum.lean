module

public import B0177.Amalgamation.BaseChange
public import B0177.Relation.Basic

@[expose] public noncomputable section

namespace B0177

open Matrix

universe u

variable {S A : Type u} [Ring S] [Ring A] (f : S →+* A)

namespace PPFormula

def imageSum {m n : ℕ} (a b : RM A m n) (W : PPFormula S (Fin n)) : PPFormula A (Fin m) :=
  map (fromCols a b) ((top (Fin n)).prod (W.baseChange f))

theorem mem_imageSum_sol {X : Type*} [AddCommGroup X] [Module A X] {m n : ℕ} (a b : RM A m n)
    (W : PPFormula S (Fin n)) (z : Fin m → X) :
    z ∈ (imageSum f a b W).sol X ↔
      ∃ y w, w ∈ (W.baseChange f).sol X ∧ smulVec a y + smulVec b w = z := by
  rw [imageSum, mem_map_sol]
  constructor
  · rintro ⟨v, hv, rfl⟩
    rw [← Sum.elim_comp_inl_inr v, mem_prod_sol] at hv
    refine ⟨v ∘ Sum.inl, v ∘ Sum.inr, hv.2, ?_⟩
    rw [← fromCols_smulVec, Sum.elim_comp_inl_inr]
  · rintro ⟨y, w, hw, rfl⟩
    exact ⟨Sum.elim y w, (mem_prod_sol _ _ y w).2 ⟨mem_top_sol y, hw⟩, fromCols_smulVec a b y w⟩

theorem smulVec_map_eq_zero {X : Type u} [AddCommGroup X] [Module A X] {m n : ℕ}
    {c : RM S m n} {W : PPFormula S (Fin n)} (hW : W.Implies (ker c)) {w : Fin n → X}
    (hw : w ∈ (W.baseChange f).sol X) : smulVec (c.map f) w = 0 := by
  let _ : Module S X := Module.compHom X f
  exact (mem_ker_sol c w).1 (hW X hw)

theorem imageSum_mul_right {l m n : ℕ} (a' b' : RM A l m) (a b : RM A m n) (c : RM S m n)
    {W : PPFormula S (Fin n)} (hW : W.Implies (ker c)) :
    (imageSum f (a' * a) (a' * b + b' * c.map f) W).Implies (map a' (imageSum f a b W)) := by
  intro X _ _ z hz
  rw [mem_imageSum_sol] at hz
  obtain ⟨y, w, hw, rfl⟩ := hz
  have hcw := smulVec_map_eq_zero f hW hw
  rw [mem_map_sol]
  refine ⟨smulVec a y + smulVec b w, (mem_imageSum_sol f a b W _).2 ⟨y, w, hw, rfl⟩, ?_⟩
  simp only [smulVec_add, add_smulVec, mul_smulVec, hcw, smulVec_zero, add_zero]

theorem imageSum_mul_left {l m n : ℕ} (a' b' : RM A l m) (a b : RM A m n) (c : RM S m n)
    (W' : PPFormula S (Fin m)) :
    (imageSum f (a' * a) (a' * b + b' * c.map f) (W'.comap c)).Implies (imageSum f a' b' W') := by
  intro X _ _ z hz
  rw [mem_imageSum_sol] at hz
  obtain ⟨y, w, hw, rfl⟩ := hz
  have hw' : smulVec (c.map f) w ∈ (W'.baseChange f).sol X := by
    let _ : Module S X := Module.compHom X f
    exact (mem_comap_sol c W' w).1 hw
  refine (mem_imageSum_sol f a' b' W' _).2 ⟨smulVec a y + smulVec b w, smulVec (c.map f) w, hw',
    ?_⟩
  simp only [smulVec_add, add_smulVec, mul_smulVec]
  abel

theorem comp_add_comp {X Y : Type*} [Add Y] (u v : X → Y) {Z : Type*} (g : Z → X) :
    u ∘ g + v ∘ g = (u + v) ∘ g := rfl

theorem dim_imageSum_upperTriangular (r : SylvesterRank A) {m n s t : ℕ} (a₁ : RM A m n)
    (a₃ : RM A m t) (a₂ : RM A s t) (b₁ : RM A m n) (b₃ : RM A m t) (b₂ : RM A s t)
    (W : PPFormula S (Fin (n + t))) :
    (imageSum f a₁ b₁ (W.reindex finSumFinEquiv).zeroFiber).dim r +
      (imageSum f a₂ b₂ (W.reindex finSumFinEquiv).proj).dim r ≤
      (imageSum f (upperTriangular a₁ a₃ a₂) (upperTriangular b₁ b₃ b₂) W).dim r := by
  rw [← dim_reindex r (finSumFinEquiv : Fin m ⊕ Fin s ≃ Fin (m + s)), dim_eq_zeroFiber_add_proj]
  refine add_le_add (dim_le_of_implies r fun X _ _ z hz => ?_)
    (dim_le_of_implies r fun X _ _ z hz => ?_)
  · rw [mem_imageSum_sol] at hz
    obtain ⟨y, w, hw, rfl⟩ := hz
    rw [mem_zeroFiber_sol, mem_reindex_sol, mem_imageSum_sol]
    refine ⟨Sum.elim y 0 ∘ finSumFinEquiv.symm, Sum.elim w 0 ∘ finSumFinEquiv.symm, ?_, ?_⟩
    · let _ : Module S X := Module.compHom X f
      have h : w ∈ (W.reindex finSumFinEquiv).zeroFiber.sol X := hw
      rw [mem_zeroFiber_sol, mem_reindex_sol] at h
      exact h
    · rw [smulVec_upperTriangular, smulVec_upperTriangular, smulVec_zero, smulVec_zero,
        smulVec_zero, smulVec_zero, add_zero, add_zero, comp_add_comp, sumElim_add_sumElim,
        add_zero]
  · rw [mem_imageSum_sol] at hz
    obtain ⟨y, w, hw, rfl⟩ := hz
    have h : ∃ x₁ : Fin n → X, Sum.elim x₁ w ∘ finSumFinEquiv.symm ∈ (W.baseChange f).sol X := by
      let _ : Module S X := Module.compHom X f
      have h : w ∈ (W.reindex finSumFinEquiv).proj.sol X := hw
      rw [mem_proj_sol] at h
      obtain ⟨x₁, hx₁⟩ := h
      rw [mem_reindex_sol] at hx₁
      exact ⟨x₁, hx₁⟩
    obtain ⟨x₁, hx₁⟩ := h
    rw [mem_proj_sol]
    refine ⟨smulVec a₁ 0 + smulVec a₃ y + (smulVec b₁ x₁ + smulVec b₃ w), ?_⟩
    rw [mem_reindex_sol, mem_imageSum_sol]
    refine ⟨Sum.elim 0 y ∘ finSumFinEquiv.symm, Sum.elim x₁ w ∘ finSumFinEquiv.symm, hx₁, ?_⟩
    rw [smulVec_upperTriangular, smulVec_upperTriangular, comp_add_comp, sumElim_add_sumElim]

theorem dim_imageSum_directSum_le (r : SylvesterRank A) {m n s t : ℕ} (a : RM A m n)
    (a' : RM A s t) (b : RM A m n) (b' : RM A s t) (W₁ : PPFormula S (Fin n))
    (W₂ : PPFormula S (Fin t)) :
    (imageSum f (directSum a a') (directSum b b')
      ((W₁.prod W₂).reindex finSumFinEquiv.symm)).dim r ≤
      (imageSum f a b W₁).dim r + (imageSum f a' b' W₂).dim r := by
  rw [← dim_prod, ← dim_reindex r (finSumFinEquiv.symm : Fin (m + s) ≃ Fin m ⊕ Fin s)]
  refine dim_le_of_implies r fun X _ _ z hz => ?_
  rw [mem_imageSum_sol] at hz
  obtain ⟨y, w, hw, rfl⟩ := hz
  have hw' : w ∘ finSumFinEquiv ∈ ((W₁.prod W₂).baseChange f).sol X := by
    let _ : Module S X := Module.compHom X f
    have h : w ∈ ((W₁.prod W₂).reindex finSumFinEquiv.symm).sol X := hw
    rw [mem_reindex_sol, Equiv.symm_symm] at h
    exact h
  have hw₁ : w ∘ finSumFinEquiv ∘ Sum.inl ∈ (W₁.baseChange f).sol X ∧
      w ∘ finSumFinEquiv ∘ Sum.inr ∈ (W₂.baseChange f).sol X := by
    let _ : Module S X := Module.compHom X f
    have h : w ∘ finSumFinEquiv ∈ (W₁.prod W₂).sol X := hw'
    rw [← Sum.elim_comp_inl_inr (w ∘ finSumFinEquiv), mem_prod_sol] at h
    exact h
  rw [mem_reindex_sol, Equiv.symm_symm, eq_sumElim_comp_finSumFinEquiv y,
    eq_sumElim_comp_finSumFinEquiv w]
  rw [show directSum a a' = upperTriangular a 0 a' from rfl,
    show directSum b b' = upperTriangular b 0 b' from rfl, smulVec_upperTriangular,
    smulVec_upperTriangular, zero_smulVec, zero_smulVec, add_zero, add_zero, comp_add_comp,
    sumElim_add_sumElim, Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id,
    mem_prod_sol]
  exact ⟨(mem_imageSum_sol f a b W₁ _).2 ⟨_, _, hw₁.1, rfl⟩,
    (mem_imageSum_sol f a' b' W₂ _).2 ⟨_, _, hw₁.2, rfl⟩⟩

end PPFormula

end B0177
