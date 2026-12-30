module

public import B0192.Criteria.Cyclic.Tree
public import B0192.Criteria.Cyclic.Covering

public section

namespace B0192

open MulAction Monoid.Coprod FundamentalInclusion

universe u v

variable {G A B K : Type u} [Group G] [Group A] [Group B] [DivisionRing K]

theorem virtualIndicability_and_linnell_of_cyclic_factors [IsMulFG G]
    [IsCyclic A] [IsCyclic B] (ht : IsTorsionFreeGroup G)
    (p : G →* Monoid.Coprod A B) (hc : ∀ a b : p.ker, a * b = b * a) :
    IsVirtuallyLocallyIndicable G ∧ HasLinnellDivisionRings K G := by
  let h := isAmalgam_coprod (A := A) (B := B)
  refine virtualIndicability_and_linnell_of_cyclic_stabilizers ht p hc h.tree h.freeOnEdges ?_
  let P (D : Type u) [Group D] := IsCyclic D
  apply cosetTree_stabilizer h.isTree (P := @P)
  · intro U V _ _ e he
    let _ : IsCyclic U := he
    exact isCyclic_of_surjective e e.surjective
  · let i := MonoidHom.ofInjective
      (show Function.Injective (inl : A →* Monoid.Coprod A B) from inl_injective)
    exact isCyclic_of_surjective i i.surjective
  let i := MonoidHom.ofInjective
    (show Function.Injective (inr : B →* Monoid.Coprod A B) from inr_injective)
  exact isCyclic_of_surjective i i.surjective

theorem hasLinnellDivisionRings_of_cyclic_factors [IsCyclic A] [IsCyclic B]
    (ht : IsTorsionFreeGroup G) (p : G →* Monoid.Coprod A B)
    (hc : ∀ a b : p.ker, a * b = b * a) : HasLinnellDivisionRings K G := by
  intro X
  apply X.hasUniqueLinnell_of_fg
  intro L hl
  let _ : IsMulFG L := hl
  let f := p.comp L.subtype
  have hh (a b : f.ker) : a * b = b * a := by
    let i (x : f.ker) : p.ker := ⟨x.val.val, x.2⟩
    exact Subtype.ext (Subtype.ext (congrArg (fun z : p.ker => z.val) (hc (i a) (i b))))
  exact (virtualIndicability_and_linnell_of_cyclic_factors (K := K)
    (isTorsionFreeGroup_subgroup ht L) f hh).2 (X.restrict L)

theorem exists_cover_of_not_linnell_of_cyclic_stabilizers
    {M : Type u} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ConnectedSpace M] (o : M) (hm : IsThreeManifold M)
    (ht : IsTorsionFreeGroup (FundamentalGroup M o))
    (X : CrossedProduct K (FundamentalGroup M o)) (hx : ¬ X.HasUniqueLinnell) :
    ∃ (E : Type u) (_ : TopologicalSpace E) (p : E → M) (e : E), IsCoveringMap p ∧
      p e = o ∧ T2Space E ∧ SecondCountableTopology E ∧ PathConnectedSpace E ∧
      IsThreeManifold E ∧ IsTorsionFreeGroup (FundamentalGroup E e) ∧
      IsMulFG (FundamentalGroup E e) ∧ IsFreelyIndecomposable (FundamentalGroup E e) ∧
      (∃ a b : FundamentalGroup E e, a ^ 2 * b ^ 2 ≠ b ^ 2 * a ^ 2) ∧
      (∀ (Q : Type u) [Group Q] (f : FundamentalGroup E e →* Q) (T : TreeAction Q),
        T.FreeOnEdges → (∀ v : T.V, IsCyclic (stabilizer Q v)) →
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
  intro Q _ f T h h'
  by_contra! hcomm
  exact hn (virtualIndicability_and_linnell_of_cyclic_stabilizers ht' f hcomm T h h')


end B0192
