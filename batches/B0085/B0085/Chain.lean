module

public import B0085.ChainSteps
public import B0085.Product

@[expose] public section

namespace B0085

open Matrix Statements
open scoped ComplexOrder Kronecker

section Reindexing

variable {κ : Type} [Fintype κ] [DecidableEq κ] {d : κ → ℕ} {E : Type} [Fintype E] [DecidableEq E]

def idxUniv (d : κ → ℕ) : Idx d ≃ IdxIn d (Finset.univ : Finset κ) where
  toFun x i := x i.1
  invFun u i := u ⟨i, Finset.mem_univ i⟩
  left_inv _ := rfl
  right_inv _ := rfl

def fullEquiv (E : Type) (d : κ → ℕ) : E × IdxIn d (Finset.univ : Finset κ) ≃ E × Idx d :=
  Equiv.prodCongr (Equiv.refl E) (idxUniv d).symm

theorem idxUniv_symm_eq_join (S : Finset κ) (u : IdxIn d (Finset.univ : Finset κ))
    (t : IdxIn d S) (hu : restrictIdx (Finset.subset_univ S) u = t) :
    (idxUniv d).symm u = join S t (fun i => u ⟨i.1, Finset.mem_univ _⟩) := by
  funext i
  by_cases hi : i ∈ S
  · rw [← hu]
    simp [idxUniv, join, restrictIdx, hi]
  · simp [idxUniv, join, hi]

omit [Fintype E] [DecidableEq E] in
theorem marginalOn_eq_partialTrace (S : Finset κ) (ρ : Matrix (E × Idx d) (E × Idx d) ℂ) :
    marginalOn S ρ = partialTrace (Finset.subset_univ S)
      (ρ.submatrix (fullEquiv E d) (fullEquiv E d)) := by
  ext x y
  rw [partialTrace_apply', ← Finset.sum_filter]
  simp only [marginalOn, Matrix.submatrix_apply]
  symm
  refine Finset.sum_nbij' (fun u => fun i => u ⟨i.1, Finset.mem_univ _⟩)
    (fun v => idxUniv d (join S x.2 v)) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_ ?_
  · intro v _
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    funext i
    simp [restrictIdx, idxUniv, join, i.2]
  · intro u hu
    have hu' := (Finset.mem_filter.mp hu).2
    rw [← idxUniv_symm_eq_join S u x.2 hu']
    exact (idxUniv d).apply_symm_apply u
  · intro v _
    funext i
    simp [idxUniv, join, i.2]
  · intro u hu
    have hu' := (Finset.mem_filter.mp hu).2
    simp only [fullEquiv, Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply]
    rw [idxUniv_symm_eq_join S u x.2 hu', idxUniv_symm_eq_join S (glueIdx u y.2) y.2
      (restrictIdx_glueIdx _ u y.2)]
    congr 3
    funext i
    simp [glueIdx, i.2]

end Reindexing

section Construction

variable {κ : Type} [Fintype κ] [DecidableEq κ] {d : κ → ℕ} {E : Type} [Fintype E] [DecidableEq E]
  {k : ℕ} (S : Fin k → Finset κ) (W : Matrix E E ℂ) (c : Fin k → ℝ)
  (ρ : Matrix (E × IdxIn d (Finset.univ : Finset κ)) (E × IdxIn d (Finset.univ : Finset κ)) ℂ)

noncomputable def boundOp (j : Fin k) : Matrix (E × IdxIn d (S j)) (E × IdxIn d (S j)) ℂ :=
  (c j : ℂ) • (W ⊗ₖ (1 : Matrix (IdxIn d (S j)) (IdxIn d (S j)) ℂ))

noncomputable def chainProduct :
    ℕ → Matrix (E × IdxIn d (Finset.univ : Finset κ)) (E × IdxIn d (Finset.univ : Finset κ)) ℂ
  | 0 => 1
  | m + 1 => if hm : m < k then
      liftOp (Finset.subset_univ (S ⟨m, hm⟩))
        (filterOp (partialTrace (Finset.subset_univ (S ⟨m, hm⟩))
          (chainProduct m * ρ * (chainProduct m)ᴴ)) (boundOp S W c ⟨m, hm⟩)) * chainProduct m
    else chainProduct m

noncomputable def chainState (m : ℕ) :
    Matrix (E × IdxIn d (Finset.univ : Finset κ)) (E × IdxIn d (Finset.univ : Finset κ)) ℂ :=
  chainProduct S W c ρ m * ρ * (chainProduct S W c ρ m)ᴴ

noncomputable def chainFilter (m : ℕ) (hm : m < k) :
    Matrix (E × IdxIn d (S ⟨m, hm⟩)) (E × IdxIn d (S ⟨m, hm⟩)) ℂ :=
  filterOp (partialTrace (Finset.subset_univ (S ⟨m, hm⟩)) (chainState S W c ρ m))
    (boundOp S W c ⟨m, hm⟩)

theorem chainProduct_succ (m : ℕ) (hm : m < k) :
    chainProduct S W c ρ (m + 1) =
      liftOp (Finset.subset_univ (S ⟨m, hm⟩)) (chainFilter S W c ρ m hm) *
        chainProduct S W c ρ m := by
  simp [chainProduct, hm, chainFilter, chainState]

theorem chainState_succ (m : ℕ) (hm : m < k) :
    chainState S W c ρ (m + 1) =
      liftOp (Finset.subset_univ (S ⟨m, hm⟩)) (chainFilter S W c ρ m hm) * chainState S W c ρ m *
        (liftOp (Finset.subset_univ (S ⟨m, hm⟩)) (chainFilter S W c ρ m hm))ᴴ := by
  rw [chainState, chainState, chainProduct_succ S W c ρ m hm, conjTranspose_mul]
  simp only [Matrix.mul_assoc]

variable {S W c ρ}

omit [Fintype κ] [DecidableEq κ] [Fintype E] [DecidableEq E] in
theorem posSemidef_boundOp (hW : W.PosSemidef) (hc : ∀ j, 0 ≤ c j) (j : Fin k) :
    (boundOp (d := d) S W c j).PosSemidef := by
  rw [boundOp, ofReal_smul_eq]
  exact (posSemidef_kronecker_one hW).smul (hc j)

theorem posSemidef_chainState (hρ : ρ.PosSemidef) (m : ℕ) : (chainState S W c ρ m).PosSemidef :=
  hρ.mul_mul_conjTranspose_same _

theorem posSemidef_one_sub_liftOp {T : Finset κ} (h : T ⊆ Finset.univ)
    {F : Matrix (E × IdxIn d T) (E × IdxIn d T) ℂ} (hF : (1 - Fᴴ * F).PosSemidef) :
    (1 - (liftOp h F)ᴴ * liftOp h F).PosSemidef := by
  rw [conjTranspose_liftOp, liftOp_mul, ← liftOp_one h, ← liftOp_sub]
  exact posSemidef_liftOp h hF

theorem posSemidef_one_sub_chainProduct (hρ : ρ.PosSemidef) (hW : W.PosSemidef)
    (hc : ∀ j, 0 ≤ c j) : ∀ m, (1 - (chainProduct S W c ρ m)ᴴ * chainProduct S W c ρ m).PosSemidef
  | 0 => by
    rw [chainProduct, conjTranspose_one, Matrix.one_mul, sub_self]
    exact PosSemidef.zero
  | m + 1 => by
    by_cases hm : m < k
    · rw [chainProduct_succ S W c ρ m hm]
      refine posSemidef_one_sub_mul (posSemidef_one_sub_liftOp _ ?_)
        (posSemidef_one_sub_chainProduct hρ hW hc m)
      exact posSemidef_one_sub_filterOp (posSemidef_partialTrace _ (posSemidef_chainState hρ m))
        (posSemidef_boundOp hW hc _)
    · have e : chainProduct S W c ρ (m + 1) = chainProduct S W c ρ m := by
        simp [chainProduct, hm]
      rw [e]
      exact posSemidef_one_sub_chainProduct hρ hW hc m

theorem posSemidef_boundOp_sub_chainState (hS : Antitone S) (hρ : ρ.PosSemidef)
    (hW : W.PosSemidef) (hc : ∀ j, 0 < c j) :
    ∀ m, m ≤ k → ∀ j : Fin k, j.val < m →
      (boundOp S W c j - partialTrace (Finset.subset_univ (S j)) (chainState S W c ρ m)).PosSemidef
  | 0 => fun _ j hj => absurd hj (Nat.not_lt_zero _)
  | m + 1 => by
    intro hmk j hj
    have hm : m < k := hmk
    have hc0 : ∀ j, 0 ≤ c j := fun j => (hc j).le
    have hτ := posSemidef_partialTrace (Finset.subset_univ (S ⟨m, hm⟩))
      (posSemidef_chainState (S := S) (W := W) (c := c) hρ m)
    have hDm := posSemidef_boundOp (d := d) (S := S) hW hc0 ⟨m, hm⟩
    rw [chainState_succ S W c ρ m hm]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjm | hjm
    · have hsub : S ⟨m, hm⟩ ⊆ S j :=
        hS (show j ≤ ⟨m, hm⟩ from Fin.le_iff_val_le_val.mpr hjm.le)
      have ih := posSemidef_boundOp_sub_chainState hS hρ hW hc m hm.le j hjm
      rw [partialTrace_liftOp_conj_of_subset (Finset.subset_univ (S j)) hsub]
      set F := chainFilter S W c ρ m hm
      set L := liftOp hsub F
      have h1 := posSemidef_sub_congr ih L
      have hb := posSemidef_sub_filterOp_conj_bound hτ hDm
      have hb' : ((W ⊗ₖ (1 : Matrix (IdxIn d (S ⟨m, hm⟩)) (IdxIn d (S ⟨m, hm⟩)) ℂ)) - F *
          (W ⊗ₖ (1 : Matrix (IdxIn d (S ⟨m, hm⟩)) (IdxIn d (S ⟨m, hm⟩)) ℂ)) * Fᴴ).PosSemidef := by
        have h2 := hb.smul (inv_nonneg.mpr (hc ⟨m, hm⟩).le)
        convert h2 using 1
        rw [boundOp, Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, ofReal_smul_eq, smul_smul,
          inv_mul_cancel₀ (hc ⟨m, hm⟩).ne', one_smul]
        rfl
      have h3 := posSemidef_liftOp hsub (hb'.smul (hc j).le)
      have eD : boundOp S W c j = liftOp hsub ((c j : ℂ) •
          (W ⊗ₖ (1 : Matrix (IdxIn d (S ⟨m, hm⟩)) (IdxIn d (S ⟨m, hm⟩)) ℂ))) := by
        rw [liftOp_smul, liftOp_kronecker_one]
        rfl
      have eL : L * boundOp S W c j * Lᴴ = liftOp hsub (F * ((c j : ℂ) •
          (W ⊗ₖ (1 : Matrix (IdxIn d (S ⟨m, hm⟩)) (IdxIn d (S ⟨m, hm⟩)) ℂ))) * Fᴴ) := by
        rw [eD, conjTranspose_liftOp, liftOp_mul, liftOp_mul]
      have e1 : liftOp hsub (c j • ((W ⊗ₖ (1 : Matrix (IdxIn d (S ⟨m, hm⟩))
          (IdxIn d (S ⟨m, hm⟩)) ℂ)) - F * (W ⊗ₖ (1 : Matrix (IdxIn d (S ⟨m, hm⟩))
            (IdxIn d (S ⟨m, hm⟩)) ℂ)) * Fᴴ)) = boundOp S W c j - L * boundOp S W c j * Lᴴ := by
        rw [eL, eD, ← liftOp_sub, ← ofReal_smul_eq, Matrix.mul_smul, Matrix.smul_mul, smul_sub]
      have e : boundOp S W c j - L * partialTrace (Finset.subset_univ (S j))
          (chainState S W c ρ m) * Lᴴ = (boundOp S W c j - L * boundOp S W c j * Lᴴ) +
            (L * boundOp S W c j * Lᴴ - L * partialTrace (Finset.subset_univ (S j))
              (chainState S W c ρ m) * Lᴴ) := by
        abel
      rw [e, ← e1]
      exact h3.add h1
    · have hj' : j = ⟨m, hm⟩ := Fin.ext hjm
      subst hj'
      rw [partialTrace_liftOp_conj]
      exact posSemidef_sub_filterOp_conj_self hτ hDm

end Construction

end B0085
