module

public import B0198.Arithmetic.SUnitSquares

public section

namespace B0198.Arithmetic

open NumberField Finset
open scoped Classical

variable {K : Type*} [Field K] [NumberField K]

theorem localSquaresOn_inf (S : Finset (PrimeIdeal K)) (v : Place K) (hv : v ∈ allPlaces S) :
    localSquaresOn ((allPlaces S).erase v) ⊓ localSquares v = (localSquareClasses S).ker := by
  rw [← localSquaresOn_ker]
  ext x
  rw [Subgroup.mem_inf, mem_localSquaresOn, mem_localSquares, mem_localSquaresOn]
  exact ⟨fun h w hw => by
    rcases eq_or_ne w v with rfl | hn
    · exact h.2
    · exact h.1 _ (mem_erase.mpr ⟨hn, hw⟩),
    fun h => ⟨fun _ hw => h _ (mem_erase.mp hw).2, h v hv⟩⟩

theorem mem_localSquares_of_square {x : Kˣ} (hx : IsSquare x.val) (v : Place K) :
    x ∈ localSquares v :=
  (mem_localSquares _ _).mpr fun hn => nonsplit_not_square x v hn hx

theorem nonsplit_of_squareProjection_eq (x y : Kˣ)
    (he : squareProjection K x = squareProjection K y) (v : Place K) :
    nonsplit x v ↔ nonsplit y v := by
  have hh : x⁻¹ * y ∈ (squareProjection K).ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, he, inv_mul_cancel]
  have hm := mem_localSquares_of_square ((mem_squareProjection_ker _).mp hh) v
  rw [← not_iff_not, ← mem_localSquares, ← mem_localSquares]
  exact ⟨fun hx => by simpa using (localSquares v).mul_mem hx hm,
    fun hy => by simpa using (localSquares v).mul_mem hy ((localSquares v).inv_mem hm)⟩

theorem exists_separating_primes (S : Finset (PrimeIdeal K)) :
    ∃ T : Finset (PrimeIdeal K), S ⊆ T ∧ ∀ x : Kˣ,
      (∀ p : PrimeIdeal K, p ∉ S → Even (ord p x)) →
      (∀ p ∈ T, p ∉ S → ¬ nonsplit x (.inl p)) → IsSquare x.val := by
  let A := (outsideParity S).ker
  have : Finite A := finite_outsideParity_ker S
  let := Fintype.ofFinite A
  choose r hr using (fun a : A => QuotientGroup.mk_surjective a.val)
  have he (a : A) (ha : ¬ IsSquare (r a).val) :
      ∃ p : PrimeIdeal K, p ∉ S ∧ nonsplit (r a) (.inl p) :=
    exists_nonsplit_outside _ ha S
  by_cases hn : Nonempty (PrimeIdeal K)
  case neg =>
    refine ⟨S, Subset.refl _, fun x _ _ => Classical.byContradiction fun hx => ?_⟩
    exact hn ⟨(exists_nonsplit_outside x hx S).choose⟩
  choose! p hp using he
  refine ⟨S ∪ univ.image p, subset_union_left, ?_⟩
  intro x hx hn
  have hm : squareProjection K x ∈ A :=
    (mem_outsideParity_ker S x).mpr fun q hq => by
      rw [Nat.cast_ofNat, ← even_iff_two_dvd]
      exact hx q hq
  let a : A := ⟨_, hm⟩
  have h : squareProjection K (r a) = squareProjection K x := hr a
  by_contra ho
  have ha : ¬ IsSquare (r a).val := by
    rw [← mem_squareProjection_ker, MonoidHom.mem_ker, h, ← MonoidHom.mem_ker,
      mem_squareProjection_ker]
    exact ho
  obtain ⟨hq, hu⟩ := hp a ha
  exact hn (p a) (mem_union_right _ (mem_image_of_mem p (mem_univ _))) hq
    ((nonsplit_of_squareProjection_eq _ _ h _).mp hu)

theorem exists_unit_injection (S : Finset (PrimeIdeal K)) :
    ∃ T : Finset (PrimeIdeal K), S ⊆ T ∧ ∀ W : Finset (PrimeIdeal K), T ⊆ W →
      ∀ v ∈ allPlaces S, localSquaresOn ((allPlaces W).erase v) ⊓ sUnits W ≤
        (squareProjection K).ker := by
  obtain ⟨T, ht, he⟩ := exists_separating_primes S
  refine ⟨T, ht, fun W hw v hv x hx => (mem_squareProjection_ker x).mpr ?_⟩
  have hn (p : PrimeIdeal K) (hp : p ∈ W) (hq : p ∉ S) : ¬ nonsplit x (.inl p) := by
    apply (mem_localSquaresOn _ _).mp hx.1
    exact mem_erase.mpr ⟨fun e => hq (inl_mem_disjSum.mp (e.symm ▸ hv)), inl_mem_disjSum.mpr hp⟩
  apply he x _ (fun p hp => hn p (hw hp))
  intro p hp
  by_cases h : p ∈ W
  · obtain ⟨z, hz⟩ := not_not.mp (hn p h hp)
    apply (even_ord_iff p x).mpr
    exact ⟨z, congrArg Valued.v (hz.trans (sq z).symm)⟩
  · rw [(mem_sUnits W x).mp hx.2 p h]
    exact Even.zero

end B0198.Arithmetic
