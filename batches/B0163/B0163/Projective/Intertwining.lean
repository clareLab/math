module

public import B0163.Subspace.MatrixAction

@[expose] public section

namespace B0163

open Matrix Module

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem graph_map_units_prod (Y : Matrix ι ι K) (P Q : GL ι K) :
    Y.mulVecLin.graph.map ((unitsToLinearEquiv P).prodCongr (unitsToLinearEquiv Q) :
      (ι → K) × (ι → K) →ₗ[K] (ι → K) × (ι → K)) =
      ((Q : Matrix ι ι K) * Y * ((P⁻¹ : GL ι K) : Matrix ι ι K)).mulVecLin.graph := by
  rw [LinearEquiv.coe_prodCongr, graph_map_prodMap]
  congr 1
  refine LinearMap.ext fun v => ?_
  simp [unitsToLinearEquiv_apply, unitsToLinearEquiv_symm_apply, Matrix.mulVec_mulVec]

theorem rank_sub_conj_prod (Y : Matrix ι ι K) (P Q : GL ι K) :
    (Y - (Q : Matrix ι ι K) * Y * ((P⁻¹ : GL ι K) : Matrix ι ι K)).rank =
      ((Q : Matrix ι ι K) * Y - Y * P).rank := by
  rw [← rank_mul_units _ P]
  have e : (Y - (Q : Matrix ι ι K) * Y * ((P⁻¹ : GL ι K) : Matrix ι ι K)) * (P : Matrix ι ι K) =
      -((Q : Matrix ι ι K) * Y - Y * P) := by
    rw [sub_mul, mul_assoc _ _ (P : Matrix ι ι K), Units.inv_mul, mul_one]
    abel
  rw [e, rank_neg]

theorem finrank_graph_le_inf_map_prod (Y : Matrix ι ι K) (P Q : GL ι K) :
    finrank K Y.mulVecLin.graph ≤
      finrank K ↥(Y.mulVecLin.graph ⊓ Y.mulVecLin.graph.map
        ((unitsToLinearEquiv P).prodCongr (unitsToLinearEquiv Q) :
          (ι → K) × (ι → K) →ₗ[K] (ι → K) × (ι → K))) +
        ((Q : Matrix ι ι K) * Y - Y * P).rank := by
  rw [graph_map_units_prod, finrank_matrix_graph, ← rank_sub_conj_prod]
  exact (finrank_graph_inf_add_rank _ _).ge

omit [DecidableEq ι] in
theorem mulVec_of_mul_eq_smul {A B C : Matrix ι ι K} (a : Kˣ) (h : A * B = (a : K) • C)
    (x : ι → K) : C *ᵥ x = ((a⁻¹ : Kˣ) : K) • (A *ᵥ (B *ᵥ x)) := by
  rw [Matrix.mulVec_mulVec, h, Matrix.smul_mulVec, smul_smul, Units.inv_mul, one_smul]

theorem exists_intertwining_rank_le {G : Type*} [Group G] [Fintype G] (τ₁ τ₂ : G → GL ι K)
    (a : G → G → Kˣ)
    (h₁ : ∀ g h, (τ₁ g : Matrix ι ι K) * τ₁ h = (a g h : K) • (τ₁ (g * h) : Matrix ι ι K))
    (h₂ : ∀ g h, (τ₂ g : Matrix ι ι K) * τ₂ h = (a g h : K) • (τ₂ (g * h) : Matrix ι ι K))
    (hG : (Fintype.card G : K) ≠ 0) (Y : Matrix ι ι K) (c : ℕ)
    (hY : ∀ g, ((τ₂ g : Matrix ι ι K) * Y - Y * τ₁ g).rank ≤ c) :
    ∃ X : Matrix ι ι K, (∀ g, (τ₂ g : Matrix ι ι K) * X = X * τ₁ g) ∧ (X - Y).rank ≤ 2 * c := by
  classical
  set σ₁ : G → (ι → K) ≃ₗ[K] (ι → K) := fun g => unitsToLinearEquiv (τ₁ g) with hσ₁
  set σ₂ : G → (ι → K) ≃ₗ[K] (ι → K) := fun g => unitsToLinearEquiv (τ₂ g) with hσ₂
  set τ : G → ((ι → K) × (ι → K)) ≃ₗ[K] ((ι → K) × (ι → K)) :=
    fun g => (σ₁ g).prodCongr (σ₂ g) with hτ
  have hprop : ∀ g h, ∃ c : K, c ≠ 0 ∧ ∀ x, τ (g * h) x = c • τ g (τ h x) := fun g h =>
    ⟨((a g h)⁻¹ : Kˣ), Units.ne_zero _, fun x => Prod.ext
      (by simpa [hτ, hσ₁, unitsToLinearEquiv_apply] using mulVec_of_mul_eq_smul _ (h₁ g h) x.1)
      (by simpa [hτ, hσ₂, unitsToLinearEquiv_apply] using mulVec_of_mul_eq_smul _ (h₂ g h) x.2)⟩
  have hact := isSubspaceAction_of_proportional τ hprop
  have hW : ∀ g, finrank K Y.mulVecLin.graph ≤
      finrank K ↥(Y.mulVecLin.graph ⊓ Y.mulVecLin.graph.map (τ g : _ →ₗ[K] _)) + c :=
    fun g => (finrank_graph_le_inf_map_prod Y (τ₁ g) (τ₂ g)).trans (Nat.add_le_add_left (hY g) _)
  obtain ⟨L, hL, hLW⟩ := hact.exists_invariant Y.mulVecLin.graph c hW
  have hR : IsAveragingSet (fun g => (σ₁ g).prodCongr (σ₂ g)) (Finset.univ : Finset G) := by
    refine ⟨by simpa using hG, fun g => ⟨⟨fun x => ⟨g * x, Finset.mem_univ _⟩,
      fun x => ⟨g⁻¹ * x, Finset.mem_univ _⟩, fun x => Subtype.ext (by simp),
      fun x => Subtype.ext (by simp)⟩, fun x => ⟨(a g x : K), Units.ne_zero _, fun v => ?_⟩⟩⟩
    refine Prod.ext ?_ ?_
    · simp only [LinearEquiv.prodCongr_apply, hσ₁, unitsToLinearEquiv_apply, Prod.smul_fst,
        Matrix.mulVec_mulVec, h₁, Matrix.smul_mulVec]
      rfl
    · simp only [LinearEquiv.prodCongr_apply, hσ₂, unitsToLinearEquiv_apply, Prod.smul_snd,
        Matrix.mulVec_mulVec, h₂, Matrix.smul_mulVec]
      rfl
  obtain ⟨X, hX, hXr⟩ := exists_equivariant_rank_le σ₁ σ₂ hR Y.mulVecLin L fun g => (hL g).le
  refine ⟨LinearMap.toMatrix' X, fun g => ?_, ?_⟩
  · apply Matrix.toLin'.injective
    refine LinearMap.ext fun v => ?_
    rw [Matrix.toLin'_apply, Matrix.toLin'_apply, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec]
    have := hX g v
    simp only [hσ₁, hσ₂, unitsToLinearEquiv_apply] at this
    exact this.symm
  · have e : (LinearMap.toMatrix' X - Y).mulVecLin = X - Y.mulVecLin := by
      rw [← mulVecLin_sub, ← Matrix.toLin'_apply', Matrix.toLin'_toMatrix']
    have h1 : (LinearMap.toMatrix' X - Y).rank =
        finrank K (LinearMap.range (X - Y.mulVecLin)) := by
      unfold Matrix.rank
      rw [e]
    rw [finrank_matrix_graph] at hLW
    rw [inf_comm, Module.finrank_fintype_fun_eq_card] at hXr
    omega

end B0163
