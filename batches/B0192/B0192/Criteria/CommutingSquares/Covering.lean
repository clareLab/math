module

public import B0192.Criteria.CommutingSquares.Theorems
public import B0192.Criteria.FreeFactors.Theorems
public import B0192.GraphRing.Relators.Theorems
public import B0192.CrossedProduct.ExtensionClosure

public section

namespace B0192

universe u

theorem exists_indecomposable_cover_of_not_linnell
    {M K : Type u} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ConnectedSpace M] [DivisionRing K] (o : M) (hm : IsThreeManifold M)
    (ht : IsTorsionFreeGroup (FundamentalGroup M o))
    (X : CrossedProduct K (FundamentalGroup M o)) (hx : ¬ X.HasUniqueLinnell) :
    ∃ (E : Type u) (_ : TopologicalSpace E) (p : E → M) (e : E), IsCoveringMap p ∧
      p e = o ∧ T2Space E ∧ SecondCountableTopology E ∧ PathConnectedSpace E ∧
      IsThreeManifold E ∧ IsTorsionFreeGroup (FundamentalGroup E e) ∧
      IsMulFG (FundamentalGroup E e) ∧ IsFreelyIndecomposable (FundamentalGroup E e) ∧
      (∃ a b : FundamentalGroup E e, a ^ 2 * b ^ 2 ≠ b ^ 2 * a ^ 2) ∧
      (∀ (χ : FundamentalGroup E e →* Multiplicative ℤ) (ι : Type u) (r : FreeGroup ι),
        IsTorsionFreeGroup (FreeGroup ι ⧸ Subgroup.normalClosure {r}) →
        ∀ f : χ.ker →* (FreeGroup ι ⧸ Subgroup.normalClosure {r}), ¬ Function.Injective f) ∧
      ¬ (IsVirtuallyLocallyIndicable (FundamentalGroup E e) ∧
        HasLinnellDivisionRings K (FundamentalGroup E e)) := by
  by_contra h
  apply hx
  apply X.hasUniqueLinnell_of_fg
  intro L hl
  obtain ⟨S, hs⟩ := Group.isMulFG_iff.mp (show IsMulFG L from hl)
  suffices hv : IsVirtuallyLocallyIndicable L ∧ HasLinnellDivisionRings K L from
    hv.2 (X.restrict L)
  refine virtualIndicability_and_linnell_by_generators ht ?_ S.card L L.subtype
    L.subtype_injective S hs le_rfl
  intro H _ hf _ i hi hd
  obtain ⟨E, t, p, e, hp, he, h₂, hc, hE, h₃, ⟨d⟩⟩ := hm.exists_cover o i.range
  let _ := t
  let a := d.trans (MonoidHom.ofInjective hi).symm
  have ht' := isTorsionFreeGroup_of_injective (i.comp a.toMonoidHom) (hi.comp a.injective) ht
  have hf' : IsMulFG (FundamentalGroup E e) :=
    IsMulFG.of_surjective a.symm.toMonoidHom a.symm.surjective
  apply virtualIndicability_and_linnell_of_equiv a
  by_contra hn
  refine h ⟨E, t, p, e, hp, he, h₂, hc, hE, h₃, ht', hf', ?_, ?_, ?_, hn⟩
  · rintro A B _ _ _ _ ⟨b⟩
    exact hd A B ⟨b.trans a⟩
  · by_contra! hcomm
    exact hn (virtualIndicability_and_linnell_of_commuting_squares ht' hcomm)
  intro χ ι r hr f hfi
  exact hn (virtualIndicability_and_linnell_of_hughesFree K
    (isHughesFreeEmbeddable_of_character χ
      (isHughesFreeEmbeddable_of_injective f hfi (oneRelatorEmbedding ι r hr))))


end B0192
