module

public import B0194.Rank.IntegralExtension

@[expose] public noncomputable section

namespace B0194

open SemidirectProduct

universe u

variable {F G Q : Type u} [Group F] [Group G] [Group Q] {K : Subgroup G}
  {p : G →* Q} {i : F →* G}

namespace GroupDouble

theorem integralExtension (hk : K ≤ i.range) (h : IntegralExtension p K) :
    IntegralExtension (p.comp (fold i)) (K.map (doubleMap i false)) := by
  apply h.lift (fold i) (relativeExtension hk h.toRelativeExtension)
  · let J := K.map (doubleMap i false)
    have hl : J ≤ K.comap (fold i) := by
      rintro _ ⟨x, hx, rfl⟩
      change fold i (doubleMap i false x) ∈ K
      rwa [fold_false]
    let j := (comapInclusion (fold i) K).comp (Subgroup.inclusion hl)
    have he (y : J) : doubleMap i false (j y).val = y.val := by
      change doubleMap i false (fold i y.val) = y.val
      obtain ⟨x, _, hx⟩ := y.property
      rw [← hx, fold_false]
    apply h.integral.of_injective (i := j)
    intro x y heq
    exact Subtype.ext ((he x).symm.trans
      ((congrArg (fun z : K => doubleMap i false z.val) heq).trans (he y)))
  intro L _ s hs hi
  let q : L →* FreeGroup (G ⧸ i.range) :=
    { toFun := fun x => (inclusion i (s x)).left
      map_one' := by simp
      map_mul' := fun x y => by
        rw [map_mul, map_mul, SemidirectProduct.mul_left]
        change _ * action i (fold i (s x)) _ = _
        rw [action_trivial hk _ (hs x) h.normal]
        rfl }
  have he : (K.map (doubleMap i false)).comap s = q.ker := by
    ext x
    constructor
    · intro hx
      obtain ⟨z, _, hz⟩ := hx
      change (inclusion i (s x)).left = 1
      rw [← hz, inclusion_apply]
      rfl
    · exact fun hx => ⟨_, hs x, eq_false (s x) hx⟩
  apply (locallyIndicable_free _).integralRanks_of_kernel q
  rwa [← he]

end GroupDouble

theorem locallyIndicable_int_functions (X : Type u) :
    LocallyIndicable (X → Multiplicative ℤ) := by
  intro H hn hg
  have : Group.FG H := (Group.fg_iff_subgroup_fg H).mpr hg
  have he : ∃ t : H, t.val ≠ 1 := by
    by_contra! h
    exact hn (eq_bot_iff.mpr fun x hx => h ⟨x, hx⟩)
  obtain ⟨t, ht⟩ := he
  obtain ⟨k, hk⟩ := Function.ne_iff.mp ht
  let f : H →* Multiplicative ℤ :=
    { toFun := fun x => x.val k
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  exact exists_surjective_int_of_nontrivial f ⟨t, hk⟩

namespace WreathProduct

theorem integralExtension (h : IntegralExtension p K) [K.Normal] :
    IntegralExtension (p.comp (projection K)) (quotient K).ker := by
  apply h.lift (projection K) (relativeExtension h.toRelativeExtension)
  · let j := ((projection K).comp (quotient K).ker.subtype).codRestrict K
      fun x => ((mem_kernel K x.val).mp x.property).2
    apply h.integral.of_injective (i := j)
    intro x y he
    exact Subtype.ext (SemidirectProduct.ext
      (((mem_kernel K x.val).mp x.property).1.trans
        ((mem_kernel K y.val).mp y.property).1.symm) (congrArg Subtype.val he))
  intro L _ s hs hi
  let q : L →* ((G ⧸ K) → Multiplicative ℤ) :=
    { toFun := fun x => (s x).left
      map_one' := by simp
      map_mul' := fun x y => by
        rw [map_mul, SemidirectProduct.mul_left, MonoidHom.comp_apply,
          show QuotientGroup.mk' K (s x).right = 1 from
            (QuotientGroup.eq_one_iff _).mpr (hs x), map_one]
        rfl }
  have he : (quotient K).ker.comap s = q.ker := by
    ext x
    exact (mem_kernel K (s x)).trans (and_iff_left (hs x))
  apply (locallyIndicable_int_functions _).integralRanks_of_kernel q
  rwa [← he]

end WreathProduct

end B0194
