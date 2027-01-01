module

public import B0177.Realization.Criterion

@[expose] public noncomputable section

namespace B0177

open Matrix PPFormula

universe u

namespace MatrixTest

variable {R : Type u} [Ring R] (r : SylvesterRank R) {n : ℕ}

def image (X : RM R n n) := PPFormula.map X (top (Fin n))

def intersection (X : RM R n n) := (image X).inf (ker X)

def defect (X J : RM R n n) := (X + 1) * J - J * X

def restricted (Y D : RM R n n) :=
  PPFormula.map Y (((ker (Y * Y)).inf (ker D)).inf (ker (D * Y)))

theorem dim_image (X : RM R n n) : (image X).dim r = r.rank X := by
  rw [image, dim_map_top, r.rankOn_fin]

theorem dim_intersection (X : RM R n n) :
    (intersection X).dim r = r.rank X - r.rank (X ^ 2) := by
  have h := dim_eq_kernel_add_map r X (image X)
  have he : (PPFormula.graph X (image X)).zeroFiber.dim r = (intersection X).dim r := by
    refine dim_eq_of_sol_eq r fun M _ _ => ?_
    ext x
    rw [mem_kernel_sol, intersection, mem_inf_sol, mem_ker_sol]
  have hi : (PPFormula.map X (image X)).dim r = (image (X ^ 2)).dim r := by
    refine dim_eq_of_sol_eq r fun M _ _ => ?_
    ext x
    rw [mem_map_sol, image, image, mem_map_sol, pow_two]
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [mem_map_sol] at hy
      obtain ⟨z, hz, rfl⟩ := hy
      exact ⟨z, hz, mul_smulVec _ _ _⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨_, (mem_map_sol _ _ _).2 ⟨z, hz, rfl⟩, (mul_smulVec _ _ z).symm⟩
  rw [he, hi, dim_image, dim_image] at h
  linarith

theorem intersection_eq (Y : RM R n n) :
    (intersection Y).dim r = (PPFormula.map Y (ker (Y * Y))).dim r := by
  refine dim_eq_of_sol_eq r fun M _ _ => ?_
  ext z
  rw [intersection, image, mem_inf_sol, mem_map_sol, mem_ker_sol, mem_map_sol]
  constructor
  · rintro ⟨⟨x, _, rfl⟩, hx⟩
    exact ⟨x, (mem_ker_sol _ _).2 ((mul_smulVec _ _ x).trans hx), rfl⟩
  · rintro ⟨x, hx, rfl⟩
    rw [mem_ker_sol, mul_smulVec] at hx
    exact ⟨⟨x, mem_top_sol _, rfl⟩, hx⟩

theorem dim_restricted (Y D : RM R n n) :
    (intersection Y).dim r - 2 * r.rank D ≤ (restricted Y D).dim r := by
  have h := dim_map_le_of_implies r (implies_trans
    (inf_implies_left ((ker (Y * Y)).inf (ker D)) (ker (D * Y)))
    (inf_implies_left _ _)) Y
  have h₁ := dim_inf_ge r (ker (Y * Y)) (ker D)
  have h₂ := dim_inf_ge r ((ker (Y * Y)).inf (ker D)) (ker (D * Y))
  rw [dim_ker r D, r.rankOn_fin] at h₁
  rw [dim_ker r (D * Y), r.rankOn_fin] at h₂
  rw [intersection_eq, restricted]
  linarith [r.rank_mul_le_left D Y]

theorem restricted_implies (Y D : RM R n n) :
    (restricted Y D).Implies (intersection Y) := by
  intro M _ _ x hx
  rw [restricted, mem_map_sol] at hx
  obtain ⟨z, hz, rfl⟩ := hx
  rw [mem_inf_sol, mem_inf_sol, mem_ker_sol, mul_smulVec] at hz
  rw [intersection, image, mem_inf_sol, mem_map_sol, mem_ker_sol]
  exact ⟨⟨z, mem_top_sol _, rfl⟩, hz.1.1⟩

theorem dim_fromCols (X J K : RM R n n) :
    (PPFormula.map (fromCols J K) ((image X).prod (image X))).dim r =
      r.rank (concatCols (J * X) (K * X)) := by
  rw [concatCols, ← r.rankOn_fin, show (id : Fin n → Fin n) = (Equiv.refl (Fin n)) from rfl,
    r.rankOn_submatrix_equiv, ← dim_map_top]
  refine dim_eq_of_sol_eq r fun M _ _ => ?_
  ext z
  rw [mem_map_sol, mem_map_sol]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [← Sum.elim_comp_inl_inr x, mem_prod_sol, image, mem_map_sol, mem_map_sol] at hx
    obtain ⟨⟨a, _, ha⟩, ⟨b, _, hb⟩⟩ := hx
    refine ⟨Sum.elim a b, mem_top_sol _, ?_⟩
    rw [← Sum.elim_comp_inl_inr x, fromCols_smulVec, fromCols_smulVec,
      mul_smulVec, mul_smulVec, ha, hb]
  · rintro ⟨x, _, rfl⟩
    rw [← Sum.elim_comp_inl_inr x, fromCols_smulVec, mul_smulVec, mul_smulVec]
    refine ⟨Sum.elim (smulVec X (x ∘ Sum.inl)) (smulVec X (x ∘ Sum.inr)), ?_,
      fromCols_smulVec _ _ _ _⟩
    rw [mem_prod_sol, image, mem_map_sol, mem_map_sol]
    exact ⟨⟨_, mem_top_sol _, rfl⟩, ⟨_, mem_top_sol _, rfl⟩⟩

theorem dim_joint_le (X J K : RM R n n) (L N H : PPFormula R (Fin n))
    (hL : L.Implies (image X)) (hN : N.Implies (image X))
    (hJ : (PPFormula.map J L).Implies H) (hK : (PPFormula.map K N).Implies H) :
    r.rank (concatCols (J * X) (K * X)) ≤ H.dim r + 2 * r.rank X - (L.dim r + N.dim r) := by
  have h : (L.prod N).Implies ((image X).prod (image X)) := by
    refine implies_of_sumElim fun M _ _ x y hxy => ?_
    rw [mem_prod_sol] at hxy ⊢
    exact ⟨hL M hxy.1, hN M hxy.2⟩
  have h' : (PPFormula.map (fromCols J K) (L.prod N)).Implies H := by
    intro M _ _ z hz
    rw [mem_map_sol] at hz
    obtain ⟨x, hx, rfl⟩ := hz
    rw [← Sum.elim_comp_inl_inr x, mem_prod_sol] at hx
    rw [← Sum.elim_comp_inl_inr x, fromCols_smulVec]
    exact H.add_mem_sol (hJ M ((mem_map_sol _ _ _).2 ⟨_, hx.1, rfl⟩))
      (hK M ((mem_map_sol _ _ _).2 ⟨_, hx.2, rfl⟩))
  have he := dim_map_le_of_implies r h (fromCols J K)
  rw [dim_fromCols, dim_prod, dim_prod, dim_image] at he
  linarith [dim_le_of_implies r h']

end MatrixTest

end B0177
