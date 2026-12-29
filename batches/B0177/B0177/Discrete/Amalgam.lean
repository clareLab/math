module

public import B0177.Discrete.Basic

@[expose] public noncomputable section

namespace B0177

open Matrix PPFormula TriRing RelationHom SylvesterRank.HasDenominator

universe u

variable {A₁ A₂ S : Type u} [Ring A₁] [Ring A₂] [Ring S] (ι₁ : S →+* A₁) (ι₂ : S →+* A₂)
  (r₁ : SylvesterRank A₁) (r₂ : SylvesterRank A₂)

theorem triRank_hasDenominator {d : ℝ} (h₁ : r₁.HasDenominator d) (h₂ : r₂.HasDenominator d) :
    (triRank r₁ r₂ : SylvesterRank (TriRing ι₁ ι₂)).HasDenominator (3 * d) := by
  intro m n M
  have he : IntegralMultiple d (rankInf r₁ r₂ M) := by
    let T := dimBound r₁ r₂ M '' subspaces M
    have hn : T.Nonempty := ⟨_, _, ker_mem_subspaces M, rfl⟩
    have hb : BddBelow T := by
      refine ⟨0, ?_⟩
      rintro _ ⟨W, _, rfl⟩
      exact dimBound_nonneg r₁ r₂ M W
    have ht : T ⊆ {x | IntegralMultiple d x} := by
      rintro _ ⟨W, _, rfl⟩
      exact (((h₁.one.natCast n).sub (dim (comap h₁ ι₁) W)).add (h₁.dim _)).add (h₂.dim _)
    exact closure_minimal ht (isClosed_integralMultiple d) (csInf_mem_closure hn hb)
  obtain ⟨z, hz⟩ := he
  refine ⟨z, ?_⟩
  rw [triRank_rank, ← hz]
  ring

theorem amalgamRank_hasDenominator {d : ℝ} (h₁ : r₁.HasDenominator d)
    (h₂ : r₂.HasDenominator d) : (amalgamRank ι₁ ι₂ r₁ r₂).HasDenominator d := by
  intro m n M
  rw [amalgamRank, SylvesterRank.comapScaled_rank, cornerVal_one, endRank_rankOf_scalar,
    triRank_rankOf_embS_one]
  rw [IntegralMultiple, show ∀ x : ℝ, d * (x / (1 / 3)) = 3 * d * x from fun x => by ring]
  exact SylvesterRank.HasDenominator.endRank (triRank_hasDenominator ι₁ ι₂ r₁ r₂ h₁ h₂) _

variable (k : Type*) [CommSemiring k] [Algebra k A₁] [Algebra k A₂] [Algebra k S]
variable (h₁ : ∀ c : k, ι₁ (algebraMap k S c) = algebraMap k A₁ c)
  (h₂ : ∀ c : k, ι₂ (algebraMap k S c) = algebraMap k A₂ c)
include h₁ h₂ in
theorem exists_amalgam_algebra_discrete
    (hcompat : ∀ (m n : ℕ) (X : RM S m n), r₁.rank (X.map ι₁) = r₂.rank (X.map ι₂)) :
    ∃ (W : Type u) (_ : Ring W) (_ : Algebra k W) (w : SylvesterRank W) (j₁ : A₁ →ₐ[k] W)
      (j₂ : A₂ →ₐ[k] W), j₁.toRingHom.comp ι₁ = j₂.toRingHom.comp ι₂ ∧ w.IsFaithful ∧
        r₁.InducedBy j₁.toRingHom w ∧ r₂.InducedBy j₂.toRingHom w ∧
        ∀ d, r₁.HasDenominator d → r₂.HasDenominator d → w.HasDenominator d := by
  let _inst : Algebra k (Amalgam ι₁ ι₂ r₁ r₂) := amalgamAlgebra ι₁ ι₂ r₁ r₂ k h₁ h₂
  exact ⟨_, inferInstance, _inst, amalgamRank ι₁ ι₂ r₁ r₂,
    { amalgamHom₁ ι₁ ι₂ r₁ r₂ with commutes' := amalgamHom₁_algebraMap ι₁ ι₂ r₁ r₂ k h₁ },
    { amalgamHom₂ ι₁ ι₂ r₁ r₂ hcompat with
      commutes' := amalgamHom₂_algebraMap ι₁ ι₂ r₁ r₂ k h₂ hcompat },
    amalgamHom_comp ι₁ ι₂ r₁ r₂ hcompat, amalgamRank_isFaithful ι₁ ι₂ r₁ r₂,
    amalgamHom₁_inducedBy ι₁ ι₂ r₁ r₂, amalgamHom₂_inducedBy ι₁ ι₂ r₁ r₂ hcompat,
    fun _ => amalgamRank_hasDenominator ι₁ ι₂ r₁ r₂⟩

end B0177
