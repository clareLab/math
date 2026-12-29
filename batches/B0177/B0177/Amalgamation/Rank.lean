module

public import B0177.Amalgamation.ImageSum
public import B0177.Amalgamation.TriangularRing
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

@[expose] public noncomputable section

namespace B0177

open Matrix PPFormula

universe u

variable {A₁ A₂ S : Type u} [Ring A₁] [Ring A₂] [Ring S] {ι₁ : S →+* A₁} {ι₂ : S →+* A₂}

namespace TriRing

variable (ι₁ ι₂) in
def b₁Hom : TriRing ι₁ ι₂ →+ A₁ where
  toFun := b₁
  map_zero' := rfl
  map_add' _ _ := rfl

variable (ι₁ ι₂) in
def b₂Hom : TriRing ι₁ ι₂ →+ A₂ where
  toFun := b₂
  map_zero' := rfl
  map_add' _ _ := rfl

theorem map_mul_b₁ {l m n : ℕ} (N : RM (TriRing ι₁ ι₂) l m)
    (M : RM (TriRing ι₁ ι₂) m n) :
    (N * M).map b₁ =
      N.map (a₁Hom ι₁ ι₂) * M.map b₁ + N.map b₁ * (M.map (cHom ι₁ ι₂)).map ι₁ := by
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.add_apply]
  rw [show (∑ k, N i k * M k j).b₁ = ∑ k, (N i k * M k j).b₁ from map_sum (b₁Hom ι₁ ι₂) _ _]
  simp only [mul_b₁, Finset.sum_add_distrib]
  rfl

theorem map_mul_b₂ {l m n : ℕ} (N : RM (TriRing ι₁ ι₂) l m)
    (M : RM (TriRing ι₁ ι₂) m n) :
    (N * M).map b₂ =
      N.map (a₂Hom ι₁ ι₂) * M.map b₂ + N.map b₂ * (M.map (cHom ι₁ ι₂)).map ι₂ := by
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.add_apply]
  rw [show (∑ k, N i k * M k j).b₂ = ∑ k, (N i k * M k j).b₂ from map_sum (b₂Hom ι₁ ι₂) _ _]
  simp only [mul_b₂, Finset.sum_add_distrib]
  rfl

theorem map_one_b₁ {n : ℕ} : (1 : RM (TriRing ι₁ ι₂) n n).map b₁ = 0 := by
  ext i j
  by_cases h : i = j <;> simp [h]

theorem map_one_b₂ {n : ℕ} : (1 : RM (TriRing ι₁ ι₂) n n).map b₂ = 0 := by
  ext i j
  by_cases h : i = j <;> simp [h]

end TriRing

open TriRing

variable (r₁ : SylvesterRank A₁) (r₂ : SylvesterRank A₂)

def dimBound {m n : ℕ} (M : RM (TriRing ι₁ ι₂) m n) (W : PPFormula S (Fin n)) : ℝ :=
  (n : ℝ) - W.dim (r₁.comap ι₁) + (imageSum ι₁ (M.map (a₁Hom ι₁ ι₂)) (M.map b₁) W).dim r₁ +
    (imageSum ι₂ (M.map (a₂Hom ι₁ ι₂)) (M.map b₂) W).dim r₂

def subspaces {m n : ℕ} (M : RM (TriRing ι₁ ι₂) m n) : Set (PPFormula S (Fin n)) :=
  {W | W.Implies (ker (M.map (cHom ι₁ ι₂)))}

def rankInf {m n : ℕ} (M : RM (TriRing ι₁ ι₂) m n) : ℝ :=
  sInf (dimBound r₁ r₂ M '' subspaces M)

section Basic

variable {m n : ℕ} (M : RM (TriRing ι₁ ι₂) m n)

theorem dimBound_nonneg (W : PPFormula S (Fin n)) : 0 ≤ dimBound r₁ r₂ M W := by
  unfold dimBound
  have h1 := dim_le_card (r₁.comap ι₁) W
  rw [Fintype.card_fin] at h1
  have h2 := dim_nonneg r₁ (imageSum ι₁ (M.map (a₁Hom ι₁ ι₂)) (M.map b₁) W)
  have h3 := dim_nonneg r₂ (imageSum ι₂ (M.map (a₂Hom ι₁ ι₂)) (M.map b₂) W)
  linarith

theorem ker_mem_subspaces : ker (M.map (cHom ι₁ ι₂)) ∈ subspaces M :=
  implies_refl _

theorem rankInf_le {W : PPFormula S (Fin n)} (hW : W ∈ subspaces M) :
    rankInf r₁ r₂ M ≤ dimBound r₁ r₂ M W :=
  csInf_le ⟨0, by
    rintro _ ⟨W', _, rfl⟩
    exact dimBound_nonneg r₁ r₂ M W'⟩ ⟨W, hW, rfl⟩

theorem le_rankInf {a : ℝ} (h : ∀ W ∈ subspaces M, a ≤ dimBound r₁ r₂ M W) :
    a ≤ rankInf r₁ r₂ M :=
  le_csInf ⟨_, _, ker_mem_subspaces M, rfl⟩ (by
    rintro _ ⟨W, hW, rfl⟩
    exact h W hW)

theorem rankInf_nonneg : 0 ≤ rankInf r₁ r₂ M :=
  le_rankInf r₁ r₂ M fun W _ => dimBound_nonneg r₁ r₂ M W

end Basic

section Lemmas

variable {T : Type u} [Ring T]

theorem dim_imageSum_zero (f : S →+* T) (r : SylvesterRank T) {m n : ℕ}
    (W : PPFormula S (Fin n)) : (imageSum f (0 : RM T m n) 0 W).dim r = 0 := by
  rw [← dim_bot r (ν := Fin m)]
  refine dim_eq_of_sol_eq r fun X _ _ => ?_
  ext z
  rw [mem_imageSum_sol, mem_bot_sol]
  constructor
  · rintro ⟨y, w, -, rfl⟩
    rw [zero_smulVec, zero_smulVec, add_zero]
  · rintro rfl
    exact ⟨0, 0, zero_mem_sol _, by rw [zero_smulVec, add_zero]⟩

theorem dim_comap_ge (r : SylvesterRank S) {m n : ℕ} (c : RM S m n) (W' : PPFormula S (Fin m)) :
    (n : ℝ) - m + W'.dim r ≤ (W'.comap c).dim r := by
  have h := dim_eq_kernel_add_map r c (W'.comap c)
  have e₁ : (PPFormula.graph c (W'.comap c)).zeroFiber.dim r = (ker c).dim r := by
    refine dim_eq_of_sol_eq r fun X _ _ => ?_
    ext x
    rw [mem_kernel_sol, mem_ker_sol, mem_comap_sol]
    exact ⟨fun h => h.2, fun h => ⟨by rw [h]; exact zero_mem_sol W', h⟩⟩
  have h2 : (W'.inf (map c (top (Fin n)))).Implies (map c (W'.comap c)) := by
    intro X _ _ z hz
    rw [mem_inf_sol, mem_map_sol] at hz
    obtain ⟨hz, y, -, rfl⟩ := hz
    exact (mem_map_sol _ _ _).2 ⟨y, (mem_comap_sol c W' y).2 hz, rfl⟩
  have h3 := dim_le_of_implies r h2
  have h4 := dim_inf_ge r W' (map c (top (Fin n)))
  rw [dim_map_top, Fintype.card_fin] at h4
  rw [e₁, dim_ker, Fintype.card_fin] at h
  linarith

theorem sumElim_comp_symm_eq_zero {X : Type*} [AddCommGroup X] {n t : ℕ} {u : Fin n → X}
    {v : Fin t → X} (h : Sum.elim u v ∘ finSumFinEquiv.symm = 0) : u = 0 ∧ v = 0 := by
  have h' : Sum.elim u v ∘ finSumFinEquiv.symm =
      Sum.elim (0 : Fin n → X) (0 : Fin t → X) ∘ finSumFinEquiv.symm := by
    rw [h, Sum.elim_zero_zero]
    rfl
  have := finSumFinEquiv.symm.surjective.injective_comp_right h'
  exact (sumElim_eq_zero u v).1 (this.trans Sum.elim_zero_zero)

end Lemmas

section Axioms

theorem rankInf_zero (m n : ℕ) : rankInf r₁ r₂ (0 : RM (TriRing ι₁ ι₂) m n) = 0 := by
  refine le_antisymm ((rankInf_le r₁ r₂ _ (W := top (Fin n)) ?_).trans_eq ?_)
    (rankInf_nonneg r₁ r₂ _)
  · intro X _ _ x _
    rw [mem_ker_sol, Matrix.map_zero _ (map_zero _), zero_smulVec]
  · unfold dimBound
    rw [Matrix.map_zero _ (map_zero _), Matrix.map_zero _ (map_zero _),
      Matrix.map_zero (b₁ : TriRing ι₁ ι₂ → A₁) rfl,
      Matrix.map_zero (b₂ : TriRing ι₁ ι₂ → A₂) rfl, dim_imageSum_zero, dim_imageSum_zero,
      dim_top, Fintype.card_fin]
    ring

theorem dimBound_one {W : PPFormula S (Fin 1)}
    (hW : W ∈ subspaces (1 : RM (TriRing ι₁ ι₂) 1 1)) :
    dimBound r₁ r₂ (1 : RM (TriRing ι₁ ι₂) 1 1) W = 3 := by
  have hc : (1 : RM (TriRing ι₁ ι₂) 1 1).map (cHom ι₁ ι₂) = 1 :=
    Matrix.map_one _ (map_zero _) (map_one _)
  have hW' : W.dim (r₁.comap ι₁) = 0 := by
    refine le_antisymm ?_ (dim_nonneg _ _)
    have h := dim_le_of_implies (r₁.comap ι₁) hW
    rw [hc, dim_ker, SylvesterRank.rankOn_one, sub_self] at h
    exact h
  have himage : ∀ {T : Type u} [Ring T] (f : S →+* T) (r : SylvesterRank T),
      (imageSum f (1 : RM T 1 1) 0 W).dim r = 1 := by
    intro T _ f r
    refine le_antisymm ((dim_le_card r _).trans_eq (by simp)) ?_
    rw [show (1 : ℝ) = (top (Fin 1) : PPFormula T (Fin 1)).dim r by rw [dim_top]; simp]
    refine dim_le_of_implies r fun X _ _ z _ => ?_
    exact (mem_imageSum_sol f _ _ W z).2 ⟨z, 0, zero_mem_sol _, by
      rw [one_smulVec, zero_smulVec, add_zero]⟩
  unfold dimBound
  rw [Matrix.map_one _ (map_zero _) (map_one _), Matrix.map_one _ (map_zero _) (map_one _),
    map_one_b₁, map_one_b₂, himage, himage, hW']
  norm_num

theorem rankInf_one : rankInf r₁ r₂ (1 : RM (TriRing ι₁ ι₂) 1 1) = 3 :=
  le_antisymm ((rankInf_le r₁ r₂ _ (ker_mem_subspaces _)).trans_eq
    (dimBound_one r₁ r₂ (ker_mem_subspaces _)))
    (le_rankInf r₁ r₂ _ fun _ hW => (dimBound_one r₁ r₂ hW).symm.le)

theorem rankInf_mul_le_right {l m n : ℕ} (A : RM (TriRing ι₁ ι₂) l m)
    (B : RM (TriRing ι₁ ι₂) m n) : rankInf r₁ r₂ (A * B) ≤ rankInf r₁ r₂ B := by
  refine le_rankInf r₁ r₂ B fun W hW => ?_
  have hW' : W ∈ subspaces (A * B) := by
    intro X _ _ x hx
    have h := (mem_ker_sol _ x).1 (hW X hx)
    rw [mem_ker_sol, Matrix.map_mul, mul_smulVec, h, smulVec_zero]
  refine (rankInf_le r₁ r₂ _ hW').trans ?_
  unfold dimBound
  rw [Matrix.map_mul, Matrix.map_mul, map_mul_b₁, map_mul_b₂]
  have h₁ := (dim_le_of_implies r₁ (imageSum_mul_right ι₁ (A.map (a₁Hom ι₁ ι₂)) (A.map b₁)
    (B.map (a₁Hom ι₁ ι₂)) (B.map b₁) (B.map (cHom ι₁ ι₂)) hW)).trans (dim_map_le r₁ _ _)
  have h₂ := (dim_le_of_implies r₂ (imageSum_mul_right ι₂ (A.map (a₂Hom ι₁ ι₂)) (A.map b₂)
    (B.map (a₂Hom ι₁ ι₂)) (B.map b₂) (B.map (cHom ι₁ ι₂)) hW)).trans (dim_map_le r₂ _ _)
  linarith

theorem rankInf_mul_le_left {l m n : ℕ} (A : RM (TriRing ι₁ ι₂) l m)
    (B : RM (TriRing ι₁ ι₂) m n) : rankInf r₁ r₂ (A * B) ≤ rankInf r₁ r₂ A := by
  refine le_rankInf r₁ r₂ A fun W' hW' => ?_
  have hW : W'.comap (B.map (cHom ι₁ ι₂)) ∈ subspaces (A * B) := by
    intro X _ _ x hx
    rw [mem_comap_sol] at hx
    have h := (mem_ker_sol _ _).1 (hW' X hx)
    rw [mem_ker_sol, Matrix.map_mul, mul_smulVec, h]
  refine (rankInf_le r₁ r₂ _ hW).trans ?_
  unfold dimBound
  rw [Matrix.map_mul, Matrix.map_mul, map_mul_b₁, map_mul_b₂]
  have h₀ := dim_comap_ge (r₁.comap ι₁) (B.map (cHom ι₁ ι₂)) W'
  have h₁ := dim_le_of_implies r₁ (imageSum_mul_left ι₁ (A.map (a₁Hom ι₁ ι₂)) (A.map b₁)
    (B.map (a₁Hom ι₁ ι₂)) (B.map b₁) (B.map (cHom ι₁ ι₂)) W')
  have h₂ := dim_le_of_implies r₂ (imageSum_mul_left ι₂ (A.map (a₂Hom ι₁ ι₂)) (A.map b₂)
    (B.map (a₂Hom ι₁ ι₂)) (B.map b₂) (B.map (cHom ι₁ ι₂)) W')
  linarith

theorem le_sInf_add_sInf {a : ℝ} {m n s t : ℕ} (A : RM (TriRing ι₁ ι₂) m n)
    (B : RM (TriRing ι₁ ι₂) s t)
    (h : ∀ W₁ ∈ subspaces A, ∀ W₂ ∈ subspaces B,
      a ≤ dimBound r₁ r₂ A W₁ + dimBound r₁ r₂ B W₂) :
    a ≤ rankInf r₁ r₂ A + rankInf r₁ r₂ B := by
  have h' : a - rankInf r₁ r₂ A ≤ rankInf r₁ r₂ B := by
    refine le_rankInf r₁ r₂ B fun W₂ hW₂ => ?_
    have : a - dimBound r₁ r₂ B W₂ ≤ rankInf r₁ r₂ A :=
      le_rankInf r₁ r₂ A fun W₁ hW₁ => by linarith [h W₁ hW₁ W₂ hW₂]
    linarith
  linarith

theorem rankInf_directSum_le {m n s t : ℕ} (A : RM (TriRing ι₁ ι₂) m n)
    (B : RM (TriRing ι₁ ι₂) s t) :
    rankInf r₁ r₂ (directSum A B) ≤ rankInf r₁ r₂ A + rankInf r₁ r₂ B := by
  refine le_sInf_add_sInf r₁ r₂ A B fun W₁ hW₁ W₂ hW₂ => ?_
  have hW : (W₁.prod W₂).reindex finSumFinEquiv.symm ∈ subspaces (directSum A B) := by
    intro X _ _ x hx
    rw [mem_reindex_sol, Equiv.symm_symm] at hx
    rw [← Sum.elim_comp_inl_inr (x ∘ finSumFinEquiv), mem_prod_sol] at hx
    have h₁ : smulVec (A.map (cHom ι₁ ι₂)) (x ∘ finSumFinEquiv ∘ Sum.inl) = 0 :=
      (mem_ker_sol _ _).1 (hW₁ X hx.1)
    have h₂ : smulVec (B.map (cHom ι₁ ι₂)) (x ∘ finSumFinEquiv ∘ Sum.inr) = 0 :=
      (mem_ker_sol _ _).1 (hW₂ X hx.2)
    rw [mem_ker_sol, map_directSum, eq_sumElim_comp_finSumFinEquiv x,
      show directSum (A.map (cHom ι₁ ι₂)) (B.map (cHom ι₁ ι₂)) =
        upperTriangular (A.map (cHom ι₁ ι₂)) 0 (B.map (cHom ι₁ ι₂)) from rfl,
      smulVec_upperTriangular, zero_smulVec, add_zero, h₁, h₂, Sum.elim_zero_zero]
    rfl
  refine (rankInf_le r₁ r₂ _ hW).trans ?_
  unfold dimBound
  rw [map_directSum, map_directSum, map_directSum_of_map_zero (f := b₁) rfl,
    map_directSum_of_map_zero (f := b₂) rfl, dim_reindex, dim_prod]
  have h₁ := dim_imageSum_directSum_le ι₁ r₁ (A.map (a₁Hom ι₁ ι₂)) (B.map (a₁Hom ι₁ ι₂))
    (A.map b₁) (B.map b₁) W₁ W₂
  have h₂ := dim_imageSum_directSum_le ι₂ r₂ (A.map (a₂Hom ι₁ ι₂)) (B.map (a₂Hom ι₁ ι₂))
    (A.map b₂) (B.map b₂) W₁ W₂
  push_cast
  linarith

theorem le_rankInf_upperTriangular {m n s t : ℕ} (A : RM (TriRing ι₁ ι₂) m n)
    (C : RM (TriRing ι₁ ι₂) m t) (B : RM (TriRing ι₁ ι₂) s t) :
    rankInf r₁ r₂ A + rankInf r₁ r₂ B ≤ rankInf r₁ r₂ (upperTriangular A C B) := by
  refine le_rankInf r₁ r₂ _ fun W hW => ?_
  have hU : (upperTriangular A C B).map (cHom ι₁ ι₂) =
      upperTriangular (A.map (cHom ι₁ ι₂)) (C.map (cHom ι₁ ι₂)) (B.map (cHom ι₁ ι₂)) :=
    map_upperTriangular _ A C B
  have hW₁ : (W.reindex finSumFinEquiv).zeroFiber ∈ subspaces A := by
    intro X _ _ x hx
    rw [mem_zeroFiber_sol, mem_reindex_sol] at hx
    have h := (mem_ker_sol _ _).1 (hW X hx)
    rw [hU, smulVec_upperTriangular, smulVec_zero, smulVec_zero, add_zero] at h
    rw [mem_ker_sol]
    exact (sumElim_comp_symm_eq_zero h).1
  have hW₂ : (W.reindex finSumFinEquiv).proj ∈ subspaces B := by
    intro X _ _ x hx
    rw [mem_proj_sol] at hx
    obtain ⟨x₁, hx₁⟩ := hx
    rw [mem_reindex_sol] at hx₁
    have h := (mem_ker_sol _ _).1 (hW X hx₁)
    rw [hU, smulVec_upperTriangular] at h
    rw [mem_ker_sol]
    exact (sumElim_comp_symm_eq_zero h).2
  have e₁ := rankInf_le r₁ r₂ A hW₁
  have e₂ := rankInf_le r₁ r₂ B hW₂
  refine (add_le_add e₁ e₂).trans ?_
  unfold dimBound
  rw [map_upperTriangular (a₁Hom ι₁ ι₂), map_upperTriangular (a₂Hom ι₁ ι₂),
    map_upperTriangular_of_map_zero (f := b₁) rfl, map_upperTriangular_of_map_zero (f := b₂) rfl]
  have h₀ := dim_eq_zeroFiber_add_proj (r₁.comap ι₁) (W.reindex finSumFinEquiv)
  rw [dim_reindex] at h₀
  have h₁ := dim_imageSum_upperTriangular ι₁ r₁ (A.map (a₁Hom ι₁ ι₂)) (C.map (a₁Hom ι₁ ι₂))
    (B.map (a₁Hom ι₁ ι₂)) (A.map b₁) (C.map b₁) (B.map b₁) W
  have h₂ := dim_imageSum_upperTriangular ι₂ r₂ (A.map (a₂Hom ι₁ ι₂)) (C.map (a₂Hom ι₁ ι₂))
    (B.map (a₂Hom ι₁ ι₂)) (A.map b₂) (C.map b₂) (B.map b₂) W
  push_cast
  linarith

end Axioms

def triRank : SylvesterRank (TriRing ι₁ ι₂) where
  rank M := rankInf r₁ r₂ M / 3
  rank_nonneg M := div_nonneg (rankInf_nonneg r₁ r₂ M) (by norm_num)
  rank_zero m n := by rw [rankInf_zero, zero_div]
  rank_one := by
    rw [rankInf_one]
    norm_num
  rank_mul_le_left A B := div_le_div_of_nonneg_right (rankInf_mul_le_left r₁ r₂ A B)
    (by norm_num)
  rank_mul_le_right A B := div_le_div_of_nonneg_right (rankInf_mul_le_right r₁ r₂ A B)
    (by norm_num)
  rank_directSum A B := by
    rw [← add_div]
    congr 1
    exact le_antisymm (rankInf_directSum_le r₁ r₂ A B)
      (le_rankInf_upperTriangular r₁ r₂ A 0 B)
  le_rank_upperTriangular A C B := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right (le_rankInf_upperTriangular r₁ r₂ A C B) (by norm_num)

theorem triRank_rank {m n : ℕ} (M : RM (TriRing ι₁ ι₂) m n) :
    (triRank r₁ r₂).rank M = rankInf r₁ r₂ M / 3 := rfl

end B0177
