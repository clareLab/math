module

public import B0187.Envelope.Realization
public import B0187.Envelope.Faithful
public import B0187.Rank.LinearSofic

@[expose] public section

namespace B0187

noncomputable section

open Filter Topology Statements

universe u w

@[instance_reducible]
def subringAlgebra {A : Type u} [Ring A] {k : Type w} [Field k] [Algebra k A]
    (T : Subring (Operator A)) (hT : ∀ c : k, algebraMap k (Operator A) c ∈ T) : Algebra k T :=
  RingHom.toAlgebra' ((algebraMap k (Operator A)).codRestrict T hT) fun c x =>
    Subtype.ext (Algebra.commutes c (x : Operator A))

section Smul

variable {A : Type u} [Ring A] {k : Type w} [Field k] [Algebra k A] {S : Subring (Operator A)}
  {β : ℕ → A}
  {hS : S ≤ Subring.closure (envelopeGenerators β ∪ Set.range (scalar : A → Operator A))}
  {n : ℕ → ℕ} {θ : A → (i : ℕ) → Matrix (Fin (n i)) (Fin (n i)) k} {ω : Ultrafilter ℕ}
  {ρ : RankFunction A}

theorem isNegligible_pairedMap_smul_of_eq (hρ : IsSylvesterRank ρ)
    (hρrank : ∀ a b (X : Matrix (Fin a) (Fin b) A),
      Tendsto (fun i => ((expandMatrix θ X i).rank : ℝ) / n i) ω (𝓝 (ρ a b X)))
    (hadd : ∀ a b, IsNegligible ω fun i => θ (a + b) i - θ a i - θ b i)
    (hsmul : ∀ (c : k) a, IsNegligible ω fun i => θ (c • a) i - c • θ a i) (c : k)
    (d x : S) (hx : (x : Operator A) = algebraMap k (Operator A) c * d) :
    IsNegligible (pairedUltrafilter ω) fun j =>
      pairedMap S β hS θ x j - c • pairedMap S β hS θ d j := by
  obtain ⟨K, hK⟩ := exists_rank_truncationHom_sub_le β (expressionOf S β hS x)
    (FreeRing.of (Sum.inr (algebraMap k A c)) * expressionOf S β hS d) (by
      rw [map_mul, evaluation_expressionOf, evaluation_expressionOf, hx, algebraMap_operator]
      simp [evaluation])
  refine isNegligible_paired hρrank (fun p => levelMatrix S β hS θ x p -
    c • levelMatrix S β hS θ d p) K fun m hm => ?_
  set Y₁ := truncationHom β m (expressionOf S β hS x)
  set Y₂ := truncationHom β m (expressionOf S β hS d)
  have hdiag : truncationHom β m (FreeRing.of (Sum.inr (algebraMap k A c)) *
      expressionOf S β hS d) = c • Y₂ := by
    rw [map_mul]
    ext y z
    simp [truncationHom, Algebra.smul_def, Y₂]
  refine ⟨Y₁ - c • Y₂, fun y z i => θ (Y₁ y z) i - c • θ (Y₂ y z) i, ?_, fun y z => ?_,
    fun i => rfl⟩
  · have := hK m hm ρ hρ
    rwa [hdiag] at this
  · refine ((isNegligible_sub_of_add hadd (Y₁ y z) (c • Y₂ y z)).add
      (hsmul c (Y₂ y z))).congr fun i => ?_
    simp only [Matrix.sub_apply, Matrix.smul_apply]
    abel

end Smul

section Algebra

variable {A : Type u} [Ring A] {k : Type w} [Field k] [Algebra k A]
  (S : Subring (Operator A)) (β : ℕ → A) (h₁ : translation 1 ∈ S)
  (h₂ : translation (-1) ∈ S) (hE : parityProjection ∈ S) (hsc : ∀ a, scalar a ∈ S)
  (hgen : envelopeGenerators β ⊆ S)
  (hS : S ≤ Subring.closure (envelopeGenerators β ∪ Set.range (scalar : A → Operator A)))
  [Algebra k S]
  (hsm : ∀ c : k, ((algebraMap k S c : S) : Operator A) = algebraMap k (Operator A) c)
  (f : A →ₐ[k] S) (hf : (f : A →+* S) = (scalar : A →+* Operator A).codRestrict S hsc)

include h₁ h₂ hE hgen hS hsm hf in
theorem isAlgebraRealizable_iff_of_subring (r : RankFunction S) (hr : IsSylvesterRank r) :
    IsAlgebraRealizable k r ↔ IsAlgebraRealizable k (RankFunction.comap (f : A →+* S) r) := by
  refine ⟨isAlgebraRealizable_comap f, fun h => ?_⟩
  rw [hf] at h
  have hρ := isSylvesterRank_comap ((scalar : A →+* Operator A).codRestrict S hsc) hr
  obtain ⟨ω, n, θ, hn, hadd, hmul, hsmul, hone, hrank⟩ := h
  rw [eq_extendedRank S h₁ h₂ hE hsc β hgen hS r hr]
  exact ⟨pairedUltrafilter ω, pairedSize n, pairedMap S β hS θ,
    fun j => Nat.mul_pos (Nat.two_pow_pos _) (hn _),
    fun a b => isNegligible_pairedMap_add hρ hrank hadd a b (a + b) rfl,
    fun a b => isNegligible_pairedMap_mul hρ hrank hadd hmul a b (a * b) rfl,
    fun c d => isNegligible_pairedMap_smul_of_eq hρ hrank hadd hsmul c d _
      (by rw [Algebra.smul_def, Subring.coe_mul, hsm]),
    isNegligible_pairedMap_one hρ hrank hadd hone 1 rfl,
    fun a b X => tendsto_rank_pairedMap hρ hrank X⟩

include h₁ h₂ hE hgen hS hsm hf in
theorem isLinearSoficAlgebra_iff_of_subring (hLC : S ≤ locallyConstantSubring) :
    IsLinearSoficAlgebra k S ↔ IsLinearSoficAlgebra k A := by
  have hval : ∀ a, ((f a : S) : Operator A) = scalar a := fun a =>
    congrArg Subtype.val (RingHom.congr_fun hf a)
  have hinj : Function.Injective f := fun a b hab =>
    scalar_injective ((hval a).symm.trans ((congrArg Subtype.val hab).trans (hval b)))
  refine ⟨isLinearSoficAlgebra_of_injective f hinj, fun h => ?_⟩
  obtain ⟨ρ, hρ, hρf, hρr⟩ := exists_rank_of_isLinearSoficAlgebra h
  have hr := isSylvesterRank_extendedRank S β hS hρ
  have hcomap := comap_extendedRank S β hS hρ hsc
  refine isLinearSoficAlgebra_of_rank (extendedRank S β hS ρ)
    ((isFaithful_iff_subring S h₁ h₂ hE hsc hLC _ hr).2 ?_)
    ((isAlgebraRealizable_iff_of_subring S β h₁ h₂ hE hsc hgen hS hsm f hf _ hr).2 ?_)
  · rw [hcomap]
    exact hρf
  · rw [hf, hcomap]
    exact hρr

end Algebra

end

end B0187
