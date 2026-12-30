module

public import B0192.Criteria.Cyclic.Theorems
public import B0192.Criteria.CommutingSquares.Covering
public import B0192.Topology.FiniteRelations.Theorems

@[expose] public section

namespace B0192

open FundamentalInclusion

universe u v

namespace FundamentalInclusion

variable {E : Type u} [TopologicalSpace E] {e : E} {A : Set E}

def ExcludesFactorization (ha : e ∈ A) (P : ∀ H : Type u, [Group H] → Prop) : Prop :=
  ∃ (F : Finset (FundamentalGroup A ⟨e, ha⟩)) (B : Set E), A ⊆ B ∧ IsCompact B ∧
    (∀ (C : Set E) (h : A ⊆ C), B ⊆ C → ∀ g ∈ F, inclusion ha h g = 1) ∧
    ∀ (H : Type u) [Group H] (q : FundamentalGroup A ⟨e, ha⟩ →* H)
      (r : H →* FundamentalGroup E e), (∀ x, r (q x) = ambient ha x) →
        (∀ x ∈ F, q x = 1) → ¬ P H

theorem ExcludesFactorization.of_not_forall (ha : e ∈ A) (hc : IsCompact A)
    (P : ∀ H : Type u, [Group H] → Prop)
    (hn : ¬ ∀ F : Finset (FundamentalGroup A ⟨e, ha⟩),
      (F : Set (FundamentalGroup A ⟨e, ha⟩)) ⊆ (ambient ha).ker →
      ∃ (H : Type u) (_ : Group H) (q : FundamentalGroup A ⟨e, ha⟩ →* H)
        (r : H →* FundamentalGroup E e), (∀ x, r (q x) = ambient ha x) ∧
          (∀ x ∈ F, q x = 1) ∧ P H) : ExcludesFactorization ha P := by
  obtain ⟨F, hf⟩ := not_forall.mp hn
  obtain ⟨hk, h⟩ := not_imp.mp hf
  obtain ⟨B, hb, hB, he⟩ := exists_compact_relations ha hc F hk
  exact ⟨F, B, hb, hB, he, fun H _ q r hr hq hp =>
    h ⟨H, inferInstance, q, r, hr, hq, hp⟩⟩

theorem ExcludesFactorization.of_not_linnell (K : Type u) [DivisionRing K]
    (ha : e ∈ A) (hc : IsCompact A) (hs : Function.Surjective (ambient ha))
    (hn : ¬ (IsVirtuallyLocallyIndicable (FundamentalGroup E e) ∧
      HasLinnellDivisionRings K (FundamentalGroup E e))) :
    ExcludesFactorization ha (fun H _ => ∀ Y : CrossedProduct K H,
      ∃ V : DivRep (Y.sub ⊤), Y.IsLinnell ⊤ V) ∨
    ∀ (Q : Type v) [Group Q] [Finite Q],
      ExcludesFactorization ha (fun H _ => ∃ d : H →* Q, IsLocallyIndicable d.ker) := by
  by_cases hl : ∀ X : CrossedProduct K (FundamentalGroup E e),
      ∃ U : DivRep (X.sub ⊤), X.IsLinnell ⊤ U
  · right
    intro Q _ _
    apply ExcludesFactorization.of_not_forall ha hc
    intro hf
    have hu : ∃ d : FundamentalGroup E e →* Q, IsLocallyIndicable d.ker := by
      apply (locallyIndicableKernelFiniteRelations _ _ (ambient ha) hs Q).mpr
      intro F hF
      obtain ⟨H, t, q, r, hr, hq, d, hd⟩ := hf F hF
      exact ⟨H, t, q, r, d, hr, hq, hd⟩
    obtain ⟨d, hd⟩ := hu
    have : Finite d.range := Finite.of_injective _ d.range.subtype_injective
    refine hn ⟨⟨d.ker, inferInstance, inferInstance, hd⟩, fun X => ?_⟩
    obtain ⟨U, hU⟩ := hl X
    exact X.hasUniqueLinnell_of_finiteIndex hd hU
  exact Or.inl (ExcludesFactorization.of_not_forall ha hc _
    (mt (linnellFiniteRelations _ _ K (ambient ha) hs).mpr hl))

end FundamentalInclusion

theorem exists_cover_excluding_factorizations
    {M K : Type u} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ConnectedSpace M] [DivisionRing K] (o : M) (hm : IsThreeManifold M)
    (ht : IsTorsionFreeGroup (FundamentalGroup M o))
    (X : CrossedProduct K (FundamentalGroup M o)) (hx : ¬ X.HasUniqueLinnell) :
    ∃ (E : Type u) (_ : TopologicalSpace E) (p : E → M) (e : E), IsCoveringMap p ∧
      p e = o ∧ T2Space E ∧ SecondCountableTopology E ∧ PathConnectedSpace E ∧
      IsThreeManifold E ∧ IsTorsionFreeGroup (FundamentalGroup E e) ∧
      IsMulFG (FundamentalGroup E e) ∧ IsFreelyIndecomposable (FundamentalGroup E e) ∧
      (∃ a b : FundamentalGroup E e, a ^ 2 * b ^ 2 ≠ b ^ 2 * a ^ 2) ∧
      (∀ (Q : Type u) [Group Q] [IsCyclic Q] (f : FundamentalGroup E e →* Q),
        ∃ a b : f.ker, a * b ≠ b * a) ∧
      ∃ (A : Set E) (ha : e ∈ A), IsCompact A ∧ IsPathConnected A ∧
        Function.Surjective (ambient ha) ∧
        (ExcludesFactorization ha (fun H _ => ∀ Y : CrossedProduct K H,
          ∃ V : DivRep (Y.sub ⊤), Y.IsLinnell ⊤ V) ∨
        ∀ (Q : Type v) [Group Q] [Finite Q],
          ExcludesFactorization ha (fun H _ => ∃ d : H →* Q, IsLocallyIndicable d.ker)) := by
  obtain ⟨E, t, p, e, hp, he, h₂, hc, hE, h₃, ht', hf, hi, hs, _, hn⟩ :=
    exists_indecomposable_cover_of_not_linnell o hm ht X hx
  let _ := t
  obtain ⟨A, ha, hA, htA, hsA⟩ := exists_compact_surjective e
  refine ⟨E, t, p, e, hp, he, h₂, hc, hE, h₃, ht', hf, hi, hs, ?_, A, ha, hA, htA, hsA,
    ExcludesFactorization.of_not_linnell K ha hA hsA hn⟩
  intro Q _ _ f
  by_contra! h
  have hh := (abelianByCyclicDivision _ Q ht' f h).1
  exact hn (virtualIndicability_and_linnell_of_hughesFree K
    (isHughesFreeEmbeddable_of_mulEquiv Subgroup.topEquiv (hh ⊤)))


end B0192
