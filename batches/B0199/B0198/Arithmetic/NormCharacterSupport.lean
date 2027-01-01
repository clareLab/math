module

public import B0198.Arithmetic.RelationCharacter

@[expose] public section

namespace B0198.Arithmetic

open NumberField Finset
open scoped Classical

variable {K : Type*} [Field K] [NumberField K]
variable {a : Kˣ} {S T : Finset (PrimeIdeal K)} {V : Finset (Place K)}

def isNormCharacter (a : Kˣ) (S : Finset (PrimeIdeal K))
    (f : Kˣ →* Multiplicative (ZMod 2)) : Prop :=
  (IsSquare a.val ∧ f = 1) ∨
    (∃ V, normRelation a S V ∧ f = relationCharacter a V) ∧
    ∃ T : Finset (PrimeIdeal K), S ⊆ T ∧ ∀ p : PrimeIdeal K, p ∉ T →
      ¬ nonsplit a (.inl p) → ∀ x : Kˣ,
        (∀ q : PrimeIdeal K, q ∉ S → ord q x = if q = p then 1 else 0) → f x = 1

theorem normRelation_sum_eq {x y : Kˣ} (h : normRelation a S V)
    (he : ∀ p : PrimeIdeal K, p ∉ S → ord p x = ord p y) :
    relationCharacter a V x = relationCharacter a V y := by
  have ht : isSUnit S (x / y) := by
    intro p hp
    have hu := he p hp
    simp only [ord, map_div, toAdd_div] at hu ⊢
    omega
  have hf : relationCharacter a V (x / y) = 1 :=
    congrArg Multiplicative.ofAdd (h.2.2 _ ht)
  rwa [map_div, div_eq_one] at hf

theorem exists_normCharacter (hs : containsRamification a S) (hc : outsidePrincipal S) :
    ∃ f, isNormCharacter a S f := by
  by_cases ha : IsSquare a.val
  · exact ⟨1, Or.inl ⟨ha, rfl⟩⟩
  obtain ⟨L, _, _, _, hd, hl⟩ := exists_quadratic_extension a ha
  let : Algebra.IsQuadraticExtension K L := ⟨hd⟩
  obtain ⟨T, B, ht, he, hc', hb⟩ := principalPlacesAbove L S
  have hs' : containsRamification a T := fun p hp => ht (hs p hp)
  obtain ⟨V, hV⟩ := exists_normRelation ha hs' hc'
  let W := V ∩ allPlaces S
  refine ⟨relationCharacter a W, Or.inr ⟨⟨W, normRelation_restrict hs hc ht hV, rfl⟩,
    T, ht, ?_⟩⟩
  intro p hp hn x hx
  obtain ⟨y, hy, hv⟩ := splitPrimeNorm hd a ha hl he hb p hp hn
  have hg := normRelation_sum_eq (x := x) (y := y) hV (fun q hq =>
    (hx q (fun e => hq (ht e))).trans (hv q hq).symm)
  have hz : relationCharacter a V y = 1 := by
    exact congrArg Multiplicative.ofAdd (sum_eq_zero fun v _ => hilbertSymbol_of_norm a y hy v)
  have hw : relationCharacter a W x = relationCharacter a V x := by
    apply congrArg Multiplicative.ofAdd
    apply normRelation_restrict_sum hs hV
    intro q hq hn
    rw [hx q hn, ite_eq_right (show q ≠ p from fun e => hp (e ▸ hq))]
  exact hw.trans (hg.trans hz)

variable {f : Kˣ →* Multiplicative (ZMod 2)}

theorem isNormCharacter.ker (h : isNormCharacter a S f) : rayKernel S ≤ f.ker := by
  rcases h with ⟨_, rfl⟩ | ⟨⟨V, hV, rfl⟩, _⟩
  · exact fun _ _ => rfl
  · exact hV.ker

theorem isNormCharacter.eq_one_iff (h : isNormCharacter a S f) :
    f = 1 ↔ IsSquare a.val := by
  rcases h with ⟨ha, rfl⟩ | ⟨⟨V, hV, rfl⟩, _⟩
  · exact iff_of_true rfl ha
  · obtain ⟨v, hv⟩ := hV.2.1
    exact iff_of_false hV.nontrivial
      (nonsplit_not_square _ _ (mem_filter.mp (hV.1 hv)).2)

end B0198.Arithmetic
