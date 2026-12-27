module

public import B0163.Subspace.MatrixAction
public import B0163.Subspace.Nested

@[expose] public section

namespace B0163

open Matrix Module

variable {L : Type*} [Field L] {ι : Type*} [Fintype ι] [DecidableEq ι] {G : Type*} [Group G]

def homAction (τ : G →* GL ι L) (g : G) : ((ι → L) × (ι → L)) ≃ₗ[L] ((ι → L) × (ι → L)) :=
  (unitsToLinearEquiv (τ g)).prodCongr (unitsToLinearEquiv (τ g))

theorem homAction_apply (τ : G →* GL ι L) (g : G) (x : (ι → L) × (ι → L)) :
    homAction τ g x = ((τ g : Matrix ι ι L) *ᵥ x.1, (τ g : Matrix ι ι L) *ᵥ x.2) :=
  rfl

abbrev homSubspaceAction (τ : G →* GL ι L) (g : G) (Y : Submodule L ((ι → L) × (ι → L))) :
    Submodule L ((ι → L) × (ι → L)) :=
  Y.map (homAction τ g : ((ι → L) × (ι → L)) →ₗ[L] ((ι → L) × (ι → L)))

theorem isSubspaceAction_hom (τ : G →* GL ι L) : IsSubspaceAction (homSubspaceAction τ) :=
  isSubspaceAction_of_proportional (homAction τ) fun g h =>
    ⟨1, one_ne_zero, fun x => by
      simp [homAction_apply, Matrix.mulVec_mulVec, map_mul, Units.val_mul]⟩

omit [DecidableEq ι] in
theorem sum_smul_mulVec_finset {α : Type*} (s : Finset α) (u : α → L) (M : α → Matrix ι ι L)
    (v : ι → L) : (∑ j ∈ s, u j • M j) *ᵥ v = ∑ j ∈ s, u j • (M j *ᵥ v) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Matrix.add_mulVec, Matrix.smul_mulVec, ih]

theorem rank_commutator_sum_le [DecidableEq G] (τ : G →* GL ι L) (X : Matrix ι ι L) (ρ : ℕ)
    {Q : Finset G} (hQ : Q.Nonempty)
    (hX : ∀ q ∈ Q, ((τ q : Matrix ι ι L) * X - X * τ q).rank ≤ ρ) (P : Finset G)
    (hP : ∀ v ∈ P, (((Q.image (v * ·)) \ Q).card : ℝ) ≤ 1 / 128 * Q.card) (a : G → L) :
    (X * (∑ v ∈ P, a v • (τ v : Matrix ι ι L)) -
      (∑ v ∈ P, a v • (τ v : Matrix ι ι L)) * X).rank ≤ 8 * ρ := by
  set p := ∑ v ∈ P, a v • (τ v : Matrix ι ι L) with hp
  have ha := isSubspaceAction_hom τ
  set W := X.mulVecLin.graph with hW
  have hρ : ∀ q ∈ Q, finrank L W ≤ finrank L ↥(W ⊓ homSubspaceAction τ q W) + ρ :=
    fun q hq => (finrank_graph_le_inf_map X (τ q)).trans (Nat.add_le_add_left (hX q hq) _)
  obtain ⟨Lm, L', Lp, h1, h2, h3, h4, h5⟩ :=
    ha.exists_nested_triple W hQ ρ hρ P (by norm_num : (0 : ℝ) < 1 / 128) (by norm_num) hP
  have hmap : L'.map (p.mulVecLin.prodMap p.mulVecLin) ≤ Lp := by
    rintro _ ⟨x, hx, rfl⟩
    have e : (p.mulVecLin.prodMap p.mulVecLin) x = ∑ v ∈ P, a v • homAction τ v x := by
      refine Prod.ext ?_ ?_
      · simp only [LinearMap.prodMap_apply, Matrix.mulVecLin_apply, hp, Prod.fst_sum,
          Prod.smul_fst, homAction_apply]
        exact sum_smul_mulVec_finset P a _ x.1
      · simp only [LinearMap.prodMap_apply, Matrix.mulVecLin_apply, hp, Prod.snd_sum,
          Prod.smul_snd, homAction_apply]
        exact sum_smul_mulVec_finset P a _ x.2
    rw [e]
    exact Submodule.sum_mem _ fun v hv => Submodule.smul_mem _ _ ((h3 v hv).2 ⟨x, hx, rfl⟩)
  have hcomm := finrank_range_commutator_add_le X.mulVecLin p.mulVecLin L' Lp h2 hmap
  have hrange : finrank L (LinearMap.range (p.mulVecLin ∘ₗ X.mulVecLin - X.mulVecLin ∘ₗ
      p.mulVecLin)) = (X * p - p * X).rank := by
    rw [rank_sub_comm]
    unfold Matrix.rank
    rw [← mulVecLin_sub, Matrix.mulVecLin_mul, Matrix.mulVecLin_mul]
  rw [hrange, Module.finrank_fintype_fun_eq_card] at hcomm
  have hWr : finrank L W = Fintype.card ι := finrank_matrix_graph X
  rw [hWr] at h4
  have hLLp : (finrank L Lm : ℝ) ≤ finrank L L' := by exact_mod_cast Submodule.finrank_mono h1
  have c1 : ((X * p - p * X).rank : ℝ) + 2 * finrank L ↥(W ⊓ L') ≤
      Fintype.card ι + finrank L Lp := by exact_mod_cast hcomm
  have hfin : ((X * p - p * X).rank : ℝ) ≤ 8 * ρ := by
    have hρ0 : (0 : ℝ) ≤ ρ := Nat.cast_nonneg _
    linarith
  exact_mod_cast hfin

end B0163
