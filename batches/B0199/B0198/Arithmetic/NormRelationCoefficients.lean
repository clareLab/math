module

public import B0198.Arithmetic.UnitLocalization
public import B0198.Arithmetic.CharacterExhaustion

public section

namespace B0198.Arithmetic

open NumberField Finset
open scoped Classical

variable {K : Type*} [Field K] [NumberField K]
variable {a : Kˣ} {S : Finset (PrimeIdeal K)} {V : Finset (Place K)} {v : Place K}

theorem containsRamification_of_sUnit (hd : ∀ p : PrimeIdeal K, (2 : 𝓞 K) ∈ p.asIdeal → p ∈ S)
    (hu : a ∈ sUnits S) : containsRamification a S := by
  intro p h
  by_contra hp
  exact h.elim (fun e => hp (hd p e)) (fun e =>
    e (by rw [(mem_sUnits S a).mp hu p hp]; exact Even.zero))

theorem normRelation.ker_erase (h : normRelation a S V) (hv : v ∉ V) :
    localSquaresOn ((allPlaces S).erase v) ⊔ sUnits S ≤ (relationCharacter a V).ker := by
  refine sup_le ?_ (le_trans le_sup_right h.ker)
  intro x hx
  apply congrArg Multiplicative.ofAdd
  apply sum_eq_zero
  intro w hw
  have hn := (mem_localSquaresOn _ _).mp hx w (mem_erase.mpr
    ⟨fun e => hv (e ▸ hw), (mem_filter.mp (h.1 hw)).1⟩)
  rw [hilbertSymbol_symm]
  exact hilbertSymbol_split _ _ _ hn

theorem normRelation_coefficients (hc : outsidePrincipal S)
    (hd : ∀ p : PrimeIdeal K, (2 : 𝓞 K) ∈ p.asIdeal → p ∈ S)
    (hv : v ∈ allPlaces S)
    (hi : localSquaresOn ((allPlaces S).erase v) ⊓ sUnits S ≤ (squareProjection K).ker)
    (hb : Nat.card (LocalClasses S) ≤ (2 ^ (S.card + Fintype.card (InfinitePlace K))) ^ 2)
    (hu : a ∈ sUnits S) (hn : nonsplit a v) {f : Kˣ →* Multiplicative (ZMod 2)}
    (hf : isNormCharacter a S f) :
    ¬ localSquaresOn ((allPlaces S).erase v) ⊔ sUnits S ≤ f.ker := by
  intro hk
  apply (mem_localSquares a v).mp _ hn
  have h := localSquaresOn_sup S v hv
  have he := localSquaresOn_inf S v hv
  have hm : (localSquareClasses S).ker.index = Nat.card (LocalClasses S) := by
    rw [Subgroup.index_ker (G' := LocalClasses S) (localSquareClasses S),
      MonoidHom.range_eq_top_of_surjective _ (localSquareClasses_surjective S), Subgroup.card_top]
  refine character_exhaustion (P := SquareClass K) (squareProjection K) _ _ _ h ?_ hi ?_ ?_
    (fun x g => isNormCharacter x S g) ?_ ?_ a hu f hf hk
  · rw [he, ← localSquaresOn_ker]
    intro x hx
    exact (mem_localSquaresOn _ _).mpr fun w _ =>
      (mem_localSquares x w).mp (mem_localSquares_of_square ((mem_squareProjection_ker x).mp hx) w)
  · rw [he, hm]
    have := finiteLocalClasses K S
    exact Nat.card_pos.ne'
  · rwa [he, hm, sUnit_square_index]
  · intro x hx
    obtain ⟨g, hg⟩ := exists_normCharacter (containsRamification_of_sUnit hd hx.2) hc
    refine ⟨g, hg, ?_⟩
    rcases hg with ⟨_, rfl⟩ | ⟨⟨W, hW, rfl⟩, _⟩
    · exact fun _ _ => rfl
    · exact hW.ker_erase fun hw => (mem_localSquares x v).mp hx.1 (mem_filter.mp (hW.1 hw)).2
  · intro x hx y hy g hg hg'
    exact (squareProjection_eq _ _).mpr (normCharacter_distinct
      (containsRamification_of_sUnit hd hx) (containsRamification_of_sUnit hd hy) hc hg hg')

theorem full_normRelation (hc : outsidePrincipal S)
    (hd : ∀ p : PrimeIdeal K, (2 : 𝓞 K) ∈ p.asIdeal → p ∈ S)
    (hi : (normUnitSubgroup a S).index = 2)
    (hb : Nat.card (LocalClasses S) ≤ (2 ^ (S.card + Fintype.card (InfinitePlace K))) ^ 2)
    (hu : a ∈ sUnits S) (hV : normRelation a S V) (hv : v ∈ nonsplitPlaces a S)
    (he : localSquaresOn ((allPlaces S).erase v) ⊓ sUnits S ≤ (squareProjection K).ker) :
    v ∈ V := by
  obtain ⟨hp, hn⟩ := mem_filter.mp hv
  obtain ⟨f, hf⟩ := exists_normCharacter (containsRamification_of_sUnit hd hu) hc
  have h := normRelation_coefficients hc hd hp he hb hu hn hf
  rcases hf with ⟨ha, _⟩ | ⟨⟨W, hW, rfl⟩, _⟩
  · exact False.elim (nonsplit_not_square _ _ hn ha)
  rw [normRelation_unique a S hV hW hi]
  exact Classical.byContradiction fun h' => h (hW.ker_erase h')

end B0198.Arithmetic
