module

public import B0198.Arithmetic.NormRelationExistence

@[expose] public section

namespace B0198.Arithmetic

open NumberField Finset
open scoped Classical

variable {K : Type*} [Field K] [NumberField K]
variable {a : Kˣ} {S T : Finset (PrimeIdeal K)} {V : Finset (Place K)}

def containsRamification (a : Kˣ) (S : Finset (PrimeIdeal K)) : Prop :=
  ∀ p : PrimeIdeal K, (2 : 𝓞 K) ∈ p.asIdeal ∨ ¬ Even (ord p a) → p ∈ S

theorem hilbertSymbol_outside (hs : containsRamification a S)
    (b : Kˣ) (p : PrimeIdeal K) (hp : p ∉ S) :
    hilbertSymbol a b (.inl p) = if nonsplit a (.inl p) then (ord p b : ZMod 2) else 0 := by
  have hh := mt (hs p) hp
  push Not at hh
  exact hilbertSymbol_odd a p hh.1 hh.2 b

theorem normRelation_restrict_sum (hs : containsRamification a S) (hV : normRelation a T V)
    (b : Kˣ) (hb : ∀ p ∈ T, p ∉ S → ord p b = 0) :
    ∑ v ∈ V ∩ allPlaces S, hilbertSymbol a b v = ∑ v ∈ V, hilbertSymbol a b v := by
  apply sum_subset inter_subset_left
  intro v hv hn
  have hj := (mem_filter.mp (hV.1 hv)).1
  have hn' : v ∉ allPlaces S := fun h => hn (mem_inter.mpr ⟨hv, h⟩)
  cases v with
  | inr w => exact False.elim (hn' (inr_mem_disjSum.mpr (mem_univ w)))
  | inl p =>
    have hp : p ∉ S := mt inl_mem_disjSum.mpr hn'
    rw [hilbertSymbol_outside hs _ _ hp, hb _ (inl_mem_disjSum.mp hj) hp]
    simp

theorem normRelation_restrict (hs : containsRamification a S) (hc : outsidePrincipal S)
    (h : S ⊆ T) (hV : normRelation a T V) : normRelation a S (V ∩ allPlaces S) := by
  refine ⟨fun v hv => mem_filter.mpr ⟨(mem_inter.mp hv).2,
    (mem_filter.mp (hV.1 (mem_inter.mp hv).1)).2⟩, ?_, ?_⟩
  · by_contra hn
    have hu (v : Place K) (hv : v ∈ V) : v ∉ allPlaces S :=
      fun he => hn ⟨v, mem_inter.mpr ⟨hv, he⟩⟩
    obtain ⟨p | w, hp⟩ := hV.2.1
    · have hp' : p ∉ S := mt inl_mem_disjSum.mpr (hu _ hp)
      have ht := mem_filter.mp (hV.1 hp)
      obtain ⟨x, hx⟩ := hc p hp'
      have he := hV.2.2 x (fun q hq => by
        rw [hx q (fun e => hq (h e)), ite_eq_right (show q ≠ p from fun e =>
          hq (e.symm ▸ inl_mem_disjSum.mp ht.1))])
      rw [sum_eq_single_of_mem _ hp, hilbertSymbol_outside hs _ _ hp', ite_eq_left ht.2,
        hx p hp', ite_eq_left rfl, Int.cast_one] at he
      · exact one_ne_zero he
      rintro (q | v) hv hq
      · have hq' : q ∉ S := mt inl_mem_disjSum.mpr (hu _ hv)
        rw [hilbertSymbol_outside hs _ _ hq', hx q hq',
          ite_eq_right (mt (congrArg Sum.inl) hq)]
        simp
      · exact False.elim (hu _ hv (inr_mem_disjSum.mpr (mem_univ v)))
    · exact hu _ hp (inr_mem_disjSum.mpr (mem_univ w))
  · intro b hb
    rw [normRelation_restrict_sum hs hV b (fun p _ => hb p)]
    exact hV.2.2 b (fun p hp => hb p (fun e => hp (h e)))

theorem exists_normRelation (ha : ¬ IsSquare a.val) (hs : containsRamification a S)
    (hc : outsidePrincipal S) : ∃ V, normRelation a S V := by
  obtain ⟨T, ht, _, _, _, hi⟩ := normPlaces_extension a ha S
  obtain ⟨V, hV⟩ := normRelation_exists a T hi
  exact ⟨_, normRelation_restrict hs hc ht hV⟩

end B0198.Arithmetic
