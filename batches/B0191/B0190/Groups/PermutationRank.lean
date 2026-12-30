module

public import B0190.Statements.Criteria
public import B0062.Linear.Perm

@[expose] public section

namespace B0190

noncomputable section

open B0062.Statements (IsSofic IsLinearSofic)
open B0062 (pmat pmat_apply pmat_one pmat_mul)

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (k : Type*) [Field k]

theorem exists_disjoint_image (σ : Equiv.Perm ι) :
    ∃ S : Finset ι, (∀ x ∈ S, σ x ∉ S) ∧
      Fintype.card ι ≤ 3 * S.card + (Finset.univ.filter fun x => σ x = x).card := by
  classical
  let P := fun S : Finset ι => ∀ x ∈ S, σ x ∉ S
  obtain ⟨S, hS, hmax⟩ := Finset.exists_max_image (Finset.univ.filter P) Finset.card
    ⟨∅, by simp [P]⟩
  have hs := (Finset.mem_filter.mp hS).2
  refine ⟨S, hs, ?_⟩
  let F := Finset.univ.filter fun x => σ x = x
  have hcov : Finset.univ ⊆ S ∪ S.image σ ∪ S.image σ.symm ∪ F := by
    intro x _
    by_contra h
    simp only [Finset.mem_union, not_or] at h
    have hne : σ x ≠ x := fun he => h.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩)
    have hP : P (insert x S) := by
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy
      · intro h'
        rcases Finset.mem_insert.mp h' with he | h'
        · exact hne he
        · exact h.1.2 (Finset.mem_image.mpr ⟨_, h', σ.symm_apply_apply _⟩)
      · intro h'
        rcases Finset.mem_insert.mp h' with he | h'
        · exact h.1.1.2 (Finset.mem_image.mpr ⟨_, hy, he⟩)
        · exact hs y hy h'
    have hle := hmax (insert x S) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP⟩)
    rw [Finset.card_insert_of_notMem h.1.1.1] at hle
    omega
  have hle := Finset.card_le_card hcov
  rw [Finset.card_univ] at hle
  refine hle.trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_right ?_ _))
  have h₁ := Finset.card_union_le (S ∪ S.image σ) (S.image σ.symm)
  have h₂ := Finset.card_union_le S (S.image σ)
  rw [Finset.card_image_of_injective _ σ.symm.injective] at h₁
  rw [Finset.card_image_of_injective _ σ.injective] at h₂
  omega

theorem rank_pmat_lower (σ : Equiv.Perm ι) :
    Fintype.card ι ≤ 3 * (pmat k σ - 1).rank + (Finset.univ.filter fun x => σ x = x).card := by
  obtain ⟨S, hs, hle⟩ := exists_disjoint_image σ
  have hr : S.card ≤ (pmat k σ - 1).rank := by
    refine B0062.card_le_rank_of_diag _ _ id ?_ ?_
    · intro x hx y hy hxy
      have hh : σ x ≠ y := fun he => hs x hx (he.symm ▸ hy)
      simp [pmat_apply, hh, hxy.symm]
    · intro x hx
      have hh : σ x ≠ x := fun he => hs x hx (he.symm ▸ hx)
      simp [pmat_apply, hh]
  omega

def pmatHom : Equiv.Perm ι →* Matrix ι ι k where
  toFun := pmat k
  map_one' := pmat_one
  map_mul' := pmat_mul

theorem isLinearSofic_of_isSofic {G : Type*} [Group G] (h : IsSofic G) :
    IsLinearSofic k G := by
  refine ⟨fun _ => 1 / 6, fun _ _ => by norm_num, fun F ε hε => ?_⟩
  obtain ⟨n, σ, hn, h1, hm, hs⟩ := h F (min ε (1 / 2)) (by positivity)
  let f : Equiv.Perm (Fin n) →* GL (Fin n) k := (pmatHom k).toHomUnits
  refine ⟨n, f ∘ σ, hn, by simp [h1], ?_, ?_⟩
  · intro x hx y hy
    change ((pmat k (σ (x * y)) - pmat k (σ x) * pmat k (σ y)).rank : ℝ) ≤ _
    rw [← pmat_mul]
    exact (Nat.cast_le.mpr (B0062.rank_pmat_sub_le _ _)).trans
      ((hm x hx y hy).trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _)))
  · intro x hx hne
    change 1 / 6 * (n : ℝ) ≤ ((pmat k (σ x) - 1).rank : ℝ)
    have hle := (hs x hx hne).trans
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg _))
    have hr := Nat.cast_le (α := ℝ) |>.mpr (rank_pmat_lower k (σ x))
    rw [Fintype.card_fin] at hr
    push_cast at hr
    linarith

end

end B0190
