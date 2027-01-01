module

public import B0198.Arithmetic.Defs

public section

namespace B0198.Arithmetic

open NumberField Set

variable {K : Type*} [Field K] [NumberField K]

@[expose] noncomputable def placeValue (S : Finset (PrimeIdeal K)) :
    S ⊕ InfinitePlace K → AbsoluteValue K ℝ
  | .inl p => (FinitePlace.mk p.val).val
  | .inr v => v.val

theorem finitePlace_nontrivial (p : PrimeIdeal K) :
    (FinitePlace.mk p).val.IsNontrivial := by
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot p.ne_bot
  refine ⟨algebraMap (𝓞 K) K x, by simpa using hx0, ?_⟩
  exact ((FinitePlace.norm_lt_one_iff_mem K p x).mpr hx).ne

theorem finitePlace_ne_infinitePlace (p : PrimeIdeal K) (v : InfinitePlace K) :
    ¬ (FinitePlace.mk p).val.IsEquiv v.val := by
  intro h
  have he : 1 < v.val (algebraMap (𝓞 K) K 2) := by
    change 1 < v _
    rw [map_ofNat, ← v.norm_embedding_eq, map_ofNat]
    norm_num
  exact (FinitePlace.norm_le_one K p 2).not_gt (h.one_lt_iff.mpr he)

theorem prime_eq_of_equivalent (p q : PrimeIdeal K)
    (h : (FinitePlace.mk p).val.IsEquiv (FinitePlace.mk q).val) : p = q := by
  apply IsDedekindDomain.HeightOneSpectrum.ext
  ext x
  rw [← FinitePlace.norm_lt_one_iff_mem K, ← FinitePlace.norm_lt_one_iff_mem K]
  exact h.lt_one_iff (x := algebraMap (𝓞 K) K x)

theorem denseRange_places (S : Finset (PrimeIdeal K)) :
    DenseRange (algebraMap K ((i : S ⊕ InfinitePlace K) → WithAbs (placeValue S i))) := by
  apply AbsoluteValue.denseRange_algebraMap_pi
  · rintro (p | v)
    · exact finitePlace_nontrivial p.val
    · exact v.isNontrivial
  · rintro (p | v) (q | w) hne h
    · exact hne (congrArg Sum.inl (Subtype.ext (prime_eq_of_equivalent _ _ h)))
    · exact finitePlace_ne_infinitePlace p.val w h
    · exact finitePlace_ne_infinitePlace q.val v h.symm
    · exact hne (congrArg Sum.inr (InfinitePlace.eq_iff_isEquiv.mpr h))

theorem weakApproximation (S : Finset (PrimeIdeal K))
    (P : S ⊕ InfinitePlace K → K → Prop)
    (hP : ∀ i, ∃ U : Set (WithAbs (placeValue S i)), IsOpen U ∧ U.Nonempty ∧
      ∀ x : K, (WithAbs.equiv _).symm x ∈ U → P i x) :
    ∃ x : K, ∀ i, P i x := by
  choose U ho hn h using hP
  obtain ⟨x, hx⟩ := (denseRange_places S).exists_mem_open
    (isOpen_set_pi (finite_univ) (fun i _ => ho i))
    ⟨fun i => (hn i).choose, fun i _ => (hn i).choose_spec⟩
  exact ⟨x, fun i => h i x (hx i (mem_univ _))⟩

end B0198.Arithmetic
