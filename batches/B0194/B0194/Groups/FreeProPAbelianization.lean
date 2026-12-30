module

public import B0194.Groups.FreeProPLifting
public import B0194.Groups.CyclicQuotient
public import B0194.Groups.CompactAbelianization

@[expose] public noncomputable section

namespace B0194

universe u v

section

variable {F : Type u} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
  {p : ℕ} [hp : Fact p.Prime]

theorem IsFreeProP.cyclic_quotient (hF : IsFreeProP p F) (H : Subgroup F)
    [Nontrivial H] {n : ℕ} (hn : 0 < n) :
    ∃ g : H →* Multiplicative (ZMod (p ^ n)), IsOpen (g.ker : Set H) ∧
      Function.Surjective g := by
  obtain ⟨x, hx, hx'⟩ := H.exists_ne_one_of_nontrivial
  obtain ⟨Q, _, _, q, hQ, ho, hqx⟩ := hF.1 x hx'
  have : Nontrivial (H.map q) :=
    (H.map q).nontrivial_iff_exists_ne_one.mpr ⟨q x, ⟨x, hx, rfl⟩, hqx⟩
  have hpQ : IsPGroup p Q := IsPGroup.iff_card.mpr hQ
  obtain ⟨f, hf⟩ := exists_prime_quotient (hpQ.to_subgroup (H.map q))
  obtain ⟨g, hg, he⟩ := IsFreeProP.lift_subgroup.{u,0} hF H q hQ ho
    ⟨n, card_cyclic (p ^ n)⟩ ⟨1, (card_cyclic p).trans (pow_one p).symm⟩
    (cyclicReduction hn) (cyclicReduction_surjective hn) f
  refine ⟨g, hg, surjective_of_cyclicReduction hn g ?_⟩
  rw [he]
  exact hf.comp (q.subgroupMap_surjective H)

theorem IsFreeProP.infinite_abelianization (hF : IsFreeProP p F)
    {D : Type*} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [Nontrivial D]
    (i : D →* F) (hi : Function.Injective i) (hc : Continuous i) :
    Infinite (TopologicalAbelianization D) := by
  by_contra hf
  have : Finite (TopologicalAbelianization D) := not_infinite_iff_finite.mp hf
  let n := Nat.card (TopologicalAbelianization D)
  have hn : 0 < n := Nat.card_pos
  have : Nontrivial i.range := Function.Injective.nontrivial
    (show Function.Injective i.rangeRestrict from fun _ _ he => hi (congrArg Subtype.val he))
  obtain ⟨g, hg, hs⟩ := hF.cyclic_quotient i.range hn
  let a := g.comp i.rangeRestrict
  have ha : IsOpen (a.ker : Set D) := hg.preimage (hc.subtype_mk _)
  have hle : (commutator D).topologicalClosure ≤ a.ker :=
    Subgroup.topologicalClosure_minimal _ (Group.Abelianization.commutator_le_ker a)
      (a.ker.isClosed_of_isOpen ha)
  have hsur : Function.Surjective a := hs.comp i.rangeRestrict_surjective
  have h := Nat.card_le_card_of_surjective _
    (QuotientGroup.lift_surjective_of_surjective _ a hsur hle)
  rw [card_cyclic] at h
  exact (show n < p ^ n from Nat.lt_pow_self hp.out.one_lt).not_ge h

end

theorem infinite_abelianization_of_free_kernel {K : Type u} [Group K] [TopologicalSpace K]
    [IsTopologicalGroup K] {A : Type v} [CommGroup A] [TopologicalSpace A] [T2Space A]
    {p : ℕ} [Fact p.Prime] (q : K →* A) (hc : Continuous q) (ht : IsTorsionFree A)
    (hf : IsFreeProP p q.ker) (H : Subgroup K) [Nontrivial H] :
    Infinite (TopologicalAbelianization H) := by
  by_cases h : H ≤ q.ker
  · exact hf.infinite_abelianization (Subgroup.inclusion h)
      (Subgroup.inclusion_injective h) (continuous_subtype_val.subtype_mk _)
  by_contra hfin
  have : Finite (TopologicalAbelianization H) := not_infinite_iff_finite.mp hfin
  let a := q.comp H.subtype
  have hle : (commutator H).topologicalClosure ≤ a.ker :=
    Subgroup.topologicalClosure_minimal _ (Group.Abelianization.commutator_le_ker a)
      (isClosed_singleton.preimage (hc.comp continuous_subtype_val))
  let r := QuotientGroup.lift _ a hle
  apply h
  intro x hx
  let y := QuotientGroup.mk' (commutator H).topologicalClosure (⟨x, hx⟩ : H)
  change r y = 1
  apply ht
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨Nat.card (TopologicalAbelianization H),
    Nat.card_pos, by rw [← map_pow, pow_card_eq_one', map_one]⟩

theorem freeProPAbelianImages : Statements.FreeProPAbelianImages.{u,v} := by
  intro p _ K I _ _ _ _ A _ _ _ _ q hc ht hf P l _ ho hi hr G _ f hinj H hn
  have he (i : I) : H.map ((P.π i).comp f) = (H.map f).map (P.π i) :=
    (Subgroup.map_map _ _ _).symm
  refine Filter.Tendsto.congr' (f₁ := fun i =>
    Nat.card (Group.Abelianization ((H.map f).map (P.π i)))) ?_
    ((compactAbelianization K I P l ho hi hr (H.map f)).mpr ?_)
  · exact Filter.Eventually.of_forall fun i =>
      congrArg (fun S : Subgroup (P.Q i) => Nat.card (Group.Abelianization S)) (he i).symm
  obtain ⟨x, hx, hx'⟩ := H.bot_or_exists_ne_one.resolve_left hn
  have : Nontrivial (H.map f).topologicalClosure :=
    (H.map f).topologicalClosure.nontrivial_iff_exists_ne_one.mpr
      ⟨f x, (H.map f).le_topologicalClosure ⟨x, hx, rfl⟩,
        fun h => hx' (hinj (h.trans (map_one f).symm))⟩
  exact infinite_abelianization_of_free_kernel q hc ht hf _

end B0194
