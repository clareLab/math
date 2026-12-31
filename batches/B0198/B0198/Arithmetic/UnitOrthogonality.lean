module

public import B0198.Arithmetic.HilbertReciprocity

@[expose] public section

namespace B0198.Arithmetic

open NumberField Finset Subgroup
open scoped Classical

variable {K : Type*} [Field K] [NumberField K] {S : Finset (PrimeIdeal K)}

noncomputable def unitOrthogonal (S : Finset (PrimeIdeal K)) : Subgroup Kˣ :=
  ⨅ u : sUnits S, (relationCharacter u.val (allPlaces S)).ker

theorem mem_unitOrthogonal (x : Kˣ) :
    x ∈ unitOrthogonal S ↔ ∀ u : sUnits S, ∑ v ∈ allPlaces S, hilbertSymbol u.val x v = 0 := by
  simp only [unitOrthogonal, mem_iInf, MonoidHom.mem_ker, relationCharacter,
    MonoidHom.coe_mk, OneHom.coe_mk, ofAdd_eq_one]

theorem square_on_units (hc : outsidePrincipal S)
    (hd : ∀ p : PrimeIdeal K, (2 : 𝓞 K) ∈ p.asIdeal → p ∈ S) :
    (localSquareClasses S).ker ⊓ sUnits S ≤ (squareProjection K).ker := by
  intro x hx
  rw [mem_squareProjection_ker]
  by_contra hn
  obtain ⟨V, hV⟩ := exists_normRelation hn (containsRamification_of_sUnit hd hx.2) hc
  obtain ⟨v, hv⟩ := hV.2.1
  obtain ⟨hs, he⟩ := mem_filter.mp (hV.1 hv)
  exact (mem_localSquaresOn x _).mp ((localSquaresOn_ker S).symm ▸ hx.1) v hs he

theorem rayKernel_le_orthogonal
    (hd : ∀ p : PrimeIdeal K, (2 : 𝓞 K) ∈ p.asIdeal → p ∈ S) :
    rayKernel S ≤ unitOrthogonal S := by
  apply sup_le
  · intro x hx
    apply (mem_unitOrthogonal _).mpr
    exact fun u => sum_eq_zero fun v hv =>
      (hilbertSymbol_eq_zero _ _ _).mpr (localSquareClasses_ker u.val S hx v hv)
  · intro x hx
    apply (mem_unitOrthogonal _).mpr
    intro u
    have h := hilbertSymbol_support_subset u.val x S
      (containsRamification_of_sUnit hd u.property) ((mem_sUnits S x).mp hx)
    exact (finsum_eq_sum_of_support_subset _ (s := allPlaces S)
      (fun v hv => (mem_filter.mp (h hv)).1)).symm.trans (quadraticReciprocity K u.val x).2

theorem unitOrthogonal_lower (hc : outsidePrincipal S)
    (hd : ∀ p : PrimeIdeal K, (2 : 𝓞 K) ∈ p.asIdeal → p ∈ S)
    (hn : (unitOrthogonal S).index ≠ 0) :
    (squareProjection K).ker.relIndex (sUnits S) ≤ (unitOrthogonal S).index := by
  let G := unitOrthogonal S
  let A := (sUnits S).map (squareProjection K)
  let X := {f : Kˣ →* Multiplicative (ZMod 2) // G ≤ f.ker}
  have : Finite (Kˣ ⧸ G) := Nat.finite_of_card_ne_zero hn
  let l (g : X) := QuotientGroup.lift G g.val g.property
  have : Finite ((Kˣ ⧸ G) →* Multiplicative (ZMod 2)) :=
    Finite.of_injective DFunLike.coe DFunLike.coe_injective
  have : Finite X := Finite.of_injective l fun u v e => Subtype.ext (MonoidHom.ext fun t =>
    DFunLike.congr_fun e (QuotientGroup.mk t))
  have hr (a : A) : ∃ u ∈ sUnits S, squareProjection K u = a.val := a.property
  choose r hr hs using hr
  let f (a : A) : X := ⟨relationCharacter (r a) (allPlaces S),
    fun _ hx => (mem_iInf.mp hx) ⟨r a, hr a⟩⟩
  have hi : Function.Injective f := by
    intro a b he
    have ht : r a * r b ∈ sUnits S := (sUnits S).mul_mem (hr a) (hr b)
    have hq : r a * r b ∈ (localSquareClasses S).ker := by
      rw [← localSquaresOn_ker, mem_localSquaresOn]
      intro v hv hn'
      obtain ⟨x, hx⟩ := hilbertSymbol_single (r a * r b) S v
      have hh := DFunLike.congr_fun (congrArg Subtype.val he) x
      have hh' := congrArg Multiplicative.toAdd hh
      change ∑ w ∈ allPlaces S, hilbertSymbol (r a) x w =
        ∑ w ∈ allPlaces S, hilbertSymbol (r b) x w at hh'
      have hz : ∑ w ∈ allPlaces S, hilbertSymbol (r a * r b) x w = 0 := by
        simp only [hilbertSymbol_mul_left, sum_add_distrib, hh']
        exact (show ∀ z : ZMod 2, z + z = 0 by decide) _
      rw [sum_eq_single_of_mem _ hv, hx _ (mem_filter.mpr ⟨hv, hn'⟩), ite_eq_left rfl] at hz
      · exact one_ne_zero hz
      intro w hw hne
      by_cases h : nonsplit (r a * r b) w
      · rw [hx _ (mem_filter.mpr ⟨hw, h⟩), ite_eq_right hne]
      · exact hilbertSymbol_split _ _ _ h
    apply Subtype.ext
    rw [← hs, ← hs, squareProjection_eq, ← mem_squareProjection_ker]
    exact square_on_units hc hd ⟨hq, ht⟩
  rw [relIndex_ker]
  exact (Nat.card_le_card_of_injective f hi).trans (binary_character_bound G hn)

theorem unitOrthogonal_eq (hc : outsidePrincipal S)
    (hd : ∀ p : PrimeIdeal K, (2 : 𝓞 K) ∈ p.asIdeal → p ∈ S) :
    unitOrthogonal S = rayKernel S := by
  let A := (localSquareClasses S).ker
  have hA : A.index = Nat.card (LocalClasses S) := by
    unfold A
    rw [index_ker (G' := LocalClasses S) (localSquareClasses S),
      MonoidHom.range_eq_top_of_surjective _ (localSquareClasses_surjective S), card_top]
  have := finiteLocalClasses K S
  have hn : A.index ≠ 0 := hA.symm ▸ Nat.card_pos.ne'
  have hu : rayKernel S ≤ unitOrthogonal S := rayKernel_le_orthogonal hd
  have hne := ne_zero_of_dvd_ne_zero hn (index_dvd_of_le (show A ≤ unitOrthogonal S from
    le_trans le_sup_left hu))
  have hl := unitOrthogonal_lower hc hd hne
  have hh : (squareProjection K).ker ≤ A := by
    rw [show A = localSquaresOn (allPlaces S) from (localSquaresOn_ker S).symm]
    intro x hx
    rw [mem_localSquaresOn]
    exact fun v _ => (mem_localSquares x v).mp
      (mem_localSquares_of_square ((mem_squareProjection_ker x).mp hx) v)
  have he := character_index_bound A ⊤ (squareProjection K).ker (sUnits S)
    (sup_top_eq _) (by simpa using hh) (square_on_units hc hd) (by simpa using hn)
    (by rw [inf_top_eq, hA, sUnit_square_index]; exact localSquareClassBound S)
  rw [top_inf_eq] at he
  have : (unitOrthogonal S).FiniteIndex := ⟨hne⟩
  have hp : (rayKernel S).index ≠ 0 :=
    ne_zero_of_dvd_ne_zero hn (index_dvd_of_le (show A ≤ rayKernel S from le_sup_left))
  exact (eq_of_index_dvd_index hu (dvd_of_eq
    (le_antisymm (he.trans hl) (Nat.le_of_dvd (Nat.pos_of_ne_zero hp)
      (index_dvd_of_le hu))))).symm

theorem exists_generator_locally_square (hc : outsidePrincipal S)
    (hd : ∀ p : PrimeIdeal K, (2 : 𝓞 K) ∈ p.asIdeal → p ∈ S)
    (p : PrimeIdeal K) (hp : p ∉ S)
    (hs : ∀ u : sUnits S, ¬ nonsplit u.val (.inl p)) :
    ∃ x : Kˣ, localize S (QuotientGroup.mk x) = 1 ∧
      ∀ q : PrimeIdeal K, q ∉ S → ord q x = if q = p then 1 else 0 := by
  obtain ⟨y, hy⟩ := hc p hp
  have he : y ∈ unitOrthogonal S := by
    rw [mem_unitOrthogonal]
    intro u
    have hu := containsRamification_of_sUnit hd u.property
    have hv : Function.support (hilbertSymbol u.val y) ⊆ ↑(allPlaces S) := by
      rintro (q | v) h
      · apply inl_mem_disjSum.mpr
        by_contra hq
        apply h
        rw [hilbertSymbol_outside hu y q hq]
        by_cases e : q = p
        · rw [e, ite_eq_right (hs u)]
        · rw [hy q hq, ite_eq_right e]
          simp
      · exact inr_mem_disjSum.mpr (mem_univ v)
    exact (finsum_eq_sum_of_support_subset _ hv).symm.trans (quadraticReciprocity K u.val y).2
  rw [unitOrthogonal_eq hc hd] at he
  obtain ⟨x, hx, z, hz, rfl⟩ := Subgroup.mem_sup.mp he
  refine ⟨x, hx, fun q hq => ?_⟩
  have ht := hy q hq
  have hu := (mem_sUnits S z).mp hz q hq
  simp only [ord, map_mul, toAdd_mul] at hu ht ⊢
  omega

end B0198.Arithmetic
