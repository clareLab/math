module

public import B0163.Rank.Graph
public import B0163.NearRepresentation.Irreducible

@[expose] public section

namespace B0163

open Matrix Module

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem unitsToLinearEquiv_symm_apply (P : GL ι K) (x : ι → K) :
    (unitsToLinearEquiv P).symm x = ((P⁻¹ : GL ι K) : Matrix ι ι K) *ᵥ x :=
  rfl

theorem graph_map_units (Y : Matrix ι ι K) (P : GL ι K) :
    Y.mulVecLin.graph.map ((unitsToLinearEquiv P).prodCongr (unitsToLinearEquiv P) :
      (ι → K) × (ι → K) →ₗ[K] (ι → K) × (ι → K)) =
      ((P : Matrix ι ι K) * Y * ((P⁻¹ : GL ι K) : Matrix ι ι K)).mulVecLin.graph := by
  rw [LinearEquiv.coe_prodCongr, graph_map_prodMap]
  congr 1
  refine LinearMap.ext fun v => ?_
  simp [unitsToLinearEquiv_apply, unitsToLinearEquiv_symm_apply, Matrix.mulVec_mulVec]

omit [DecidableEq ι] in
theorem mulVecLin_sub (Y Z : Matrix ι ι K) :
    Y.mulVecLin - Z.mulVecLin = (Y - Z).mulVecLin :=
  LinearMap.ext fun v => by simp

omit [DecidableEq ι] in
theorem finrank_graph_inf_add_rank (Y Z : Matrix ι ι K) :
    finrank K ↥(Y.mulVecLin.graph ⊓ Z.mulVecLin.graph) + (Y - Z).rank = Fintype.card ι := by
  have h := finrank_range_sub_add_finrank_graph_inf Y.mulVecLin Z.mulVecLin
  rw [Module.finrank_fintype_fun_eq_card, mulVecLin_sub] at h
  unfold Matrix.rank
  omega

omit [DecidableEq ι] in
theorem finrank_matrix_graph (Y : Matrix ι ι K) :
    finrank K Y.mulVecLin.graph = Fintype.card ι := by
  rw [finrank_graph, Module.finrank_fintype_fun_eq_card]

theorem rank_sub_conj (Y : Matrix ι ι K) (P : GL ι K) :
    (Y - (P : Matrix ι ι K) * Y * ((P⁻¹ : GL ι K) : Matrix ι ι K)).rank =
      ((P : Matrix ι ι K) * Y - Y * P).rank := by
  rw [← rank_mul_units _ P]
  have e : (Y - (P : Matrix ι ι K) * Y * ((P⁻¹ : GL ι K) : Matrix ι ι K)) * (P : Matrix ι ι K) =
      -((P : Matrix ι ι K) * Y - Y * P) := by
    rw [sub_mul, mul_assoc _ _ (P : Matrix ι ι K), Units.inv_mul, mul_one]
    abel
  rw [e, rank_neg]

theorem finrank_graph_le_inf_map (Y : Matrix ι ι K) (P : GL ι K) :
    finrank K Y.mulVecLin.graph ≤
      finrank K ↥(Y.mulVecLin.graph ⊓ Y.mulVecLin.graph.map
        ((unitsToLinearEquiv P).prodCongr (unitsToLinearEquiv P) :
          (ι → K) × (ι → K) →ₗ[K] (ι → K) × (ι → K))) +
        ((P : Matrix ι ι K) * Y - Y * P).rank := by
  rw [graph_map_units, finrank_matrix_graph, ← rank_sub_conj]
  exact (finrank_graph_inf_add_rank _ _).ge

theorem exists_commuting_rank_le {G : Type*} [Group G] [Fintype G] (τ : G →* GL ι K)
    (hG : (Fintype.card G : K) ≠ 0) (Y : Matrix ι ι K) (c : ℕ)
    (hY : ∀ g, ((τ g : Matrix ι ι K) * Y - Y * τ g).rank ≤ c) :
    ∃ X : Matrix ι ι K, (∀ g, (τ g : Matrix ι ι K) * X = X * τ g) ∧ (X - Y).rank ≤ 2 * c := by
  classical
  set σ : G → (ι → K) ≃ₗ[K] (ι → K) := fun g => unitsToLinearEquiv (τ g) with hσ
  set τ2 : G → ((ι → K) × (ι → K)) ≃ₗ[K] ((ι → K) × (ι → K)) :=
    fun g => (σ g).prodCongr (σ g) with hτ2
  have hprop : ∀ g h, ∃ c : K, c ≠ 0 ∧ ∀ x, τ2 (g * h) x = c • τ2 g (τ2 h x) := fun g h =>
    ⟨1, one_ne_zero, fun x => by
      simp [hτ2, hσ, unitsToLinearEquiv_apply, Matrix.mulVec_mulVec]⟩
  have hact := isSubspaceAction_of_proportional τ2 hprop
  have hW : ∀ g, finrank K Y.mulVecLin.graph ≤
      finrank K ↥(Y.mulVecLin.graph ⊓ Y.mulVecLin.graph.map (τ2 g : _ →ₗ[K] _)) + c :=
    fun g => (finrank_graph_le_inf_map Y (τ g)).trans (Nat.add_le_add_left (hY g) _)
  obtain ⟨L, hL, hLW⟩ := hact.exists_invariant Y.mulVecLin.graph c hW
  have hR : IsAveragingSet (fun g => (σ g).prodCongr (σ g)) (Finset.univ : Finset G) := by
    refine ⟨by simpa using hG, fun g => ⟨⟨fun x => ⟨g * x, Finset.mem_univ _⟩,
      fun x => ⟨g⁻¹ * x, Finset.mem_univ _⟩, fun x => Subtype.ext (by simp),
      fun x => Subtype.ext (by simp)⟩, fun x => ⟨1, one_ne_zero, fun v => ?_⟩⟩⟩
    simp [hσ, unitsToLinearEquiv_apply, Matrix.mulVec_mulVec]
  obtain ⟨X, hX, hXr⟩ := exists_equivariant_rank_le σ σ hR Y.mulVecLin L fun g => (hL g).le
  refine ⟨LinearMap.toMatrix' X, fun g => ?_, ?_⟩
  · apply Matrix.toLin'.injective
    refine LinearMap.ext fun v => ?_
    rw [Matrix.toLin'_apply, Matrix.toLin'_apply, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec]
    have := hX g v
    simp only [hσ, unitsToLinearEquiv_apply] at this
    exact this.symm
  · have e : (LinearMap.toMatrix' X - Y).mulVecLin = X - Y.mulVecLin := by
      rw [← mulVecLin_sub, ← Matrix.toLin'_apply', Matrix.toLin'_toMatrix']
    have h1 : (LinearMap.toMatrix' X - Y).rank = finrank K (LinearMap.range (X - Y.mulVecLin)) := by
      unfold Matrix.rank
      rw [e]
    rw [finrank_matrix_graph] at hLW
    rw [inf_comm, Module.finrank_fintype_fun_eq_card] at hXr
    omega

end B0163
