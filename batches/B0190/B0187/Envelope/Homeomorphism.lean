module

public import B0187.Envelope.Extension
public import B0187.Envelope.Uniqueness
public import B0187.Envelope.DyadicCompletion

@[expose] public section

namespace B0187

noncomputable section

open Filter Topology Statements

universe u v

variable {A : Type u} [Ring A]

section Subring

variable (S : Subring (Operator A)) (h₁ : translation 1 ∈ S) (h₂ : translation (-1) ∈ S)
  (hE : parityProjection ∈ S) (hsc : ∀ a, scalar a ∈ S) (β : ℕ → A)
  (hgen : envelopeGenerators β ⊆ S)
  (hS : S ≤ Subring.closure (envelopeGenerators β ∪ Set.range (scalar : A → Operator A)))

include β hgen hS in
theorem exists_uniform_dyadic_approximation {a b : ℕ} (X : Matrix (Fin a) (Fin b) S) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ (M : ℕ) (Y : Matrix (Fin a) (Fin b) (Matrix (Fin (2 ^ M)) (Fin (2 ^ M)) A)),
      ∀ r : RankFunction S, IsSylvesterRank r →
        |r a b X - r a b (Y.map (dyadicMap S h₁ h₂ hE hsc M))| ≤ ε := by
  classical
  set δ : ℝ := ε / ((a : ℝ) * b + 1) with hδ
  have hδ0 : 0 < δ := by positivity
  choose m₀ hm₀ using fun p : Fin a × Fin b =>
    eventually_dense_dyadicMap S h₁ h₂ hE hsc β hgen hS (X p.1 p.2) δ hδ0
  set M := Finset.univ.sup m₀
  choose Y hY using fun p : Fin a × Fin b => hm₀ p M (Finset.le_sup (Finset.mem_univ p))
  refine ⟨M, Matrix.of fun i j => Y (i, j), fun r hr => ?_⟩
  set Z := (Matrix.of fun i j => Y (i, j)).map (dyadicMap S h₁ h₂ hE hsc M)
  have hsum : ∑ i, ∑ j, entryRank r ((X - Z) i j) ≤ (a : ℝ) * b * δ := by
    calc ∑ i, ∑ j, entryRank r ((X - Z) i j)
        = ∑ i, ∑ j, entryRank r (X i j - dyadicMap S h₁ h₂ hE hsc M (Y (i, j))) := rfl
      _ ≤ ∑ _i : Fin a, ∑ _j : Fin b, δ :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => (hY (i, j) r hr).le
      _ = (a : ℝ) * b * δ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  have hab : (a : ℝ) * b * δ ≤ ε := by
    rw [hδ, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith
  have f := (hr.rank_le_sum_entryRank (X - Z)).trans hsum
  have e₁ := hr.rank_le_rank_add_rank_sub X Z
  have e₂ := hr.rank_le_rank_add_rank_sub Z X
  rw [hr.rank_sub_comm] at e₂
  rw [abs_le]
  constructor <;> linarith

include h₁ h₂ hE hsc hgen in
theorem continuous_extendedRank_apply {a b : ℕ} (X : Matrix (Fin a) (Fin b) S) :
    Continuous fun ρ : SylvesterRankSpace A => extendedRank S β hS ρ.1 a b X := by
  refine continuous_iff_continuousAt.2 fun ρ₀ => Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨M, Y, hY⟩ := exists_uniform_dyadic_approximation S h₁ h₂ hE hsc β hgen hS X
    (ε := ε / 3) (by positivity)
  have happrox : ∀ ρ : SylvesterRankSpace A, |extendedRank S β hS ρ.1 a b X -
      ρ.1 (a * 2 ^ M) (b * 2 ^ M) (blockExpand Y) / 2 ^ M| ≤ ε / 3 := by
    intro ρ
    have h := hY _ (isSylvesterRank_extendedRank S β hS ρ.2)
    rwa [rank_map_dyadicMap S h₁ h₂ hE hsc _ (isSylvesterRank_extendedRank S β hS ρ.2),
      comap_extendedRank S β hS ρ.2 hsc] at h
  have hG : Continuous fun ρ : SylvesterRankSpace A =>
      ρ.1 (a * 2 ^ M) (b * 2 ^ M) (blockExpand Y) / 2 ^ M :=
    ((continuous_apply (blockExpand Y)).comp ((continuous_apply (b * 2 ^ M)).comp
      ((continuous_apply (a * 2 ^ M)).comp continuous_subtype_val))).div_const _
  filter_upwards [Metric.tendsto_nhds.1 hG.continuousAt (ε / 3) (by positivity)] with ρ hρ
  rw [Real.dist_eq] at hρ ⊢
  have e₁ := happrox ρ
  have e₂ := happrox ρ₀
  rw [abs_le] at e₁ e₂
  rw [abs_lt] at hρ ⊢
  constructor <;> linarith [hρ.1, hρ.2, e₁.1, e₁.2, e₂.1, e₂.2]

include h₁ h₂ hE β hgen hS in
theorem isRankHomeomorphism_subring :
    IsRankHomeomorphism ((scalar : A →+* Operator A).codRestrict S hsc) := by
  set f := (scalar : A →+* Operator A).codRestrict S hsc
  let e : SylvesterRankSpace S ≃ SylvesterRankSpace A :=
    { toFun := fun r => ⟨RankFunction.comap f r.1, isSylvesterRank_comap f r.2⟩
      invFun := fun ρ => ⟨extendedRank S β hS ρ.1, isSylvesterRank_extendedRank S β hS ρ.2⟩
      left_inv := fun r => Subtype.ext (rank_eq_of_comap_eq S h₁ h₂ hE hsc β hgen hS _ _
        (isSylvesterRank_extendedRank S β hS (isSylvesterRank_comap f r.2)) r.2
        (comap_extendedRank S β hS (isSylvesterRank_comap f r.2) hsc))
      right_inv := fun ρ => Subtype.ext (comap_extendedRank S β hS ρ.2 hsc) }
  refine ⟨{ e with continuous_toFun := ?_, continuous_invFun := ?_ }, fun r => rfl,
    fun _ _ _ _ h m n X => h m n (X.map f)⟩
  · refine Continuous.subtype_mk (continuous_pi fun a => continuous_pi fun b =>
      continuous_pi fun X => ?_) _
    exact (continuous_apply _).comp ((continuous_apply _).comp
      ((continuous_apply _).comp continuous_subtype_val))
  · exact Continuous.subtype_mk (continuous_pi fun a => continuous_pi fun b =>
      continuous_pi fun X => continuous_extendedRank_apply S h₁ h₂ hE hsc β hgen hS X) _

end Subring

theorem isRankHomeomorphism_envelopeRingHom (β : ℕ → A) (hβ : Function.Surjective β) :
    IsRankHomeomorphism (envelopeRingHom β hβ) := by
  obtain ⟨h₁, h₂, hE⟩ := generators_mem_closure β
  exact isRankHomeomorphism_subring _ h₁ h₂ hE (scalar_mem_envelopeSubring β hβ) β
    Subring.subset_closure (Subring.closure_mono Set.subset_union_left)

theorem isRankHomeomorphism_envelopeAlgHom (k : Type v) [CommRing k] [Algebra k A]
    (β : ℕ → A) (hβ : Submodule.span k (Set.range β) = ⊤) :
    IsRankHomeomorphism ((envelopeAlgHom k β hβ : A →ₐ[k] envelopeSubalgebra k β) :
      A →+* envelopeSubalgebra k β) := by
  set S := (envelopeSubalgebra k β).toSubring
  have hgen : envelopeGenerators β ⊆ S := fun _ hx => Algebra.subset_adjoin hx
  have h₁ : translation 1 ∈ S := hgen (by simp [envelopeGenerators])
  have h₂ : translation (-1) ∈ S := hgen (by simp [envelopeGenerators])
  have hE : parityProjection ∈ S := hgen (by simp [envelopeGenerators])
  have hS : S ≤ Subring.closure (envelopeGenerators β ∪ Set.range (scalar : A → Operator A)) := by
    show (envelopeSubalgebra k β).toSubring ≤ _
    rw [envelopeSubalgebra, Algebra.adjoin_eq_ring_closure]
    refine Subring.closure_mono (Set.union_subset ?_ Set.subset_union_left)
    rintro _ ⟨c, rfl⟩
    exact Set.mem_union_right _ ⟨algebraMap k A c, (algebraMap_operator c).symm⟩
  exact isRankHomeomorphism_subring S h₁ h₂ hE (scalar_mem_envelopeSubalgebra k β hβ) β hgen hS

end

end B0187
