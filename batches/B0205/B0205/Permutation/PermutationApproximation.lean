module

public import B0205.Permutation.CyclicLimit
public import B0194.Rank.DivisionEquivalence

@[expose] public noncomputable section

namespace B0205

open B0194 Filter Topology MonoidAlgebra
open scoped Classical

universe u v

theorem exists_hughesFree_limit {G E I : Type u} [Group G] [DivisionRing E] {X : I → Type u}
    [∀ i, MulAction G (X i)] [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)] (ω : Ultrafilter I)
    (hX : StabilizerGrowth G X ω) :
    ∃ (D : Type u) (_ : DivisionRing D) (ψ : MonoidAlgebra E G →+* D), IsHughesFree E G D ψ ∧
      ∀ m n (A : Mat (MonoidAlgebra E G) m n),
        Tendsto (fun i => permRank (X i) A) ω (𝓝 (rowRank (A.map ψ) : ℝ)) := by
  obtain ⟨D, _, ψ, hψ, he⟩ := exists_hughesFree_permutation ω (Ec := fun _ => E) hX
    (DivisionUltraproduct.diagonal ω E)
  refine ⟨D, inferInstance, ψ, hψ, fun m n A => ?_⟩
  rw [← he]
  let ψ := permFamily (G := G) (X := X) (Ec := fun _ => E)
  have hΦ : embedding ω ψ (DivisionUltraproduct.diagonal ω E) =
      (MatrixUltraproduct.mk ω (fun _ => E) X).comp (RingHom.pi ψ) := by
    refine MonoidAlgebra.ringHom_ext (fun r => ?_) (fun g => ?_)
    · exact embedding_single ω _ _ 1 r (fun _ => r) rfl
    · exact embedding_single ω _ _ g 1 (fun _ => 1) rfl
  have hm : A.map (embedding ω ψ (DivisionUltraproduct.diagonal ω E)) =
      (liftMatrix ψ fun _ => A).map (MatrixUltraproduct.mk ω (fun _ => E) X) := by
    rw [hΦ]
    rfl
  rw [hm]
  exact tendsto_permRank ω (fun _ => A)

theorem permutation_approximation : Statements.PermutationApproximation.{u, v} := by
  intro G E I _ _ l _ X _ _ _ hX
  have hl := locallyIndicable_of_growth hX
  obtain ⟨D, _, ψ, hψ, _⟩ :=
    exists_hughesFree_limit (E := E) (Ultrafilter.of l) (hX.mono (Ultrafilter.of_le l))
  refine ⟨hl, ⟨⟨D, inferInstance, ψ, hψ⟩, fun _ _ _ _ _ _ h₁ h₂ => h₁.unique_equiv h₂ hl⟩, ?_⟩
  intro F _ φ hφ m n A
  rw [Filter.tendsto_iff_ultrafilter]
  intro ω hω
  obtain ⟨L, _, ρ, hρ, ht⟩ := exists_hughesFree_limit (E := E) ω (hX.mono hω)
  rw [(rowRank_eq_iff_unique_equiv φ ρ hφ.2.1 hρ.2.1).mpr (hφ.unique_equiv hρ hl) m n A]
  exact ht m n A

end B0205
