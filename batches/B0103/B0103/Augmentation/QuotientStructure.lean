module

public import B0103.Augmentation.Duality
public import B0103.Main.Structure

@[expose] public section

namespace B0103

open Finset

variable {n p : ℕ} {e : Fin n → ℕ} {k : ℕ}

noncomputable def coordinateMap [NeZero p] (hp : p.Prime) (e : Fin n → ℕ) (k : ℕ) :
    augmentationQuotient (CyclicProduct p e) 1 (k + 1) →+
      (binomialIndices p e → UnitAddCircle) :=
  AddMonoidHom.mk'
    (fun z r => quotientFunctional 1 (hasDegreeAtMost_structureMap (k := k) hp r.2) z)
    fun a b => funext fun r =>
      map_add (quotientFunctional 1 (hasDegreeAtMost_structureMap (k := k) hp r.2)) a b

theorem coordinateMap_apply [NeZero p] (hp : p.Prime)
    (z : augmentationQuotient (CyclicProduct p e) 1 (k + 1)) (r : binomialIndices p e) :
    coordinateMap hp e k z r =
      quotientFunctional 1 (hasDegreeAtMost_structureMap (k := k) hp r.2) z :=
  rfl

noncomputable def circleEmbedding (p : ℕ) [NeZero p] (e : Fin n → ℕ) (k : ℕ) :
    ((r : binomialIndices p e) → ZMod (p ^ orderExponent p e r k)) →+
      (binomialIndices p e → UnitAddCircle) :=
  AddMonoidHom.mk' (fun m r => ZMod.toAddCircle (m r)) fun a b => funext fun r =>
    map_add ZMod.toAddCircle (a r) (b r)

theorem circleEmbedding_apply [NeZero p]
    (m : (r : binomialIndices p e) → ZMod (p ^ orderExponent p e r k)) (r : binomialIndices p e) :
    circleEmbedding p e k m r = ZMod.toAddCircle (m r) :=
  rfl

theorem circleEmbedding_injective [NeZero p] : Function.Injective (circleEmbedding p e k) := by
  refine (injective_iff_map_eq_zero _).2 fun m hm => funext fun r => ?_
  have h := congr_fun hm r
  rw [circleEmbedding_apply, Pi.zero_apply, ZMod.toAddCircle_eq_zero] at h
  exact h

theorem nsmul_coordinateMap [NeZero p] (hp : p.Prime)
    (z : augmentationQuotient (CyclicProduct p e) 1 (k + 1)) (r : binomialIndices p e) :
    p ^ orderExponent p e r k • coordinateMap hp e k z r = 0 := by
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective z
  rw [coordinateMap_apply, quotientFunctional_mk, ← ringFunctional_nsmul_fun,
    nsmul_structureMap r.2, ringFunctional_zero_fun]

theorem coordinateMap_augmentationClass [NeZero p] (hp : p.Prime) (x : CyclicProduct p e)
    (r : binomialIndices p e) :
    coordinateMap hp e k (augmentationClass k (AddMonoidAlgebra.single x 1)) r =
      structureMap p e k r x := by
  rw [coordinateMap_apply, quotientFunctional_augmentationClass, structureMap_zero hp r.2,
    sub_zero]

theorem exists_coordinate [NeZero p] (hp : p.Prime)
    (z : augmentationQuotient (CyclicProduct p e) 1 (k + 1)) :
    ∃ m, circleEmbedding p e k m = coordinateMap hp e k z := by
  have h : ∀ r : binomialIndices p e, ∃ μ : ZMod (p ^ orderExponent p e r k),
      ZMod.toAddCircle μ = coordinateMap hp e k z r :=
    fun r => exists_eq_toAddCircle (nsmul_coordinateMap hp z r)
  choose m hm using h
  exact ⟨m, funext hm⟩

theorem coordinateMap_injective [NeZero p] (hp : p.Prime) (he : Monotone e) :
    Function.Injective (coordinateMap hp e k) := by
  refine (injective_iff_map_eq_zero _).2 fun z hz => eq_zero_of_forall_quotientFunctional ?_
  intro P hP hP0
  obtain ⟨c, -, -, hc⟩ := (exists_unique_coefficients hp he hP hP0).exists
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective z
  rw [quotientFunctional_mk]
  have h1 : ∀ r ∈ binomialIndices p e, ringFunctional (structureMap p e k r) y = 0 := by
    intro r hr
    have h2 := congr_fun hz ⟨r, hr⟩
    rw [coordinateMap_apply, quotientFunctional_mk, Pi.zero_apply] at h2
    exact h2
  rw [hc, ringFunctional_sum_fun]
  exact Finset.sum_eq_zero fun r hr => by rw [ringFunctional_nsmul_fun, h1 r hr, smul_zero]

theorem val_nsmul_toAddCircle_comm {N : ℕ} [NeZero N] (μ ν : ZMod N) :
    μ.val • ZMod.toAddCircle ν = ν.val • ZMod.toAddCircle μ := by
  rw [← map_nsmul, ← map_nsmul, nsmul_eq_mul, nsmul_eq_mul, ZMod.natCast_zmod_val,
    ZMod.natCast_zmod_val, mul_comm]

theorem single_eq_val_nsmul [NeZero p]
    (m : (r : binomialIndices p e) → ZMod (p ^ orderExponent p e r k)) (r : binomialIndices p e) :
    (Pi.single r (m r) : (s : binomialIndices p e) → ZMod (p ^ orderExponent p e s k)) =
      (m r).val • Pi.single r 1 := by
  rw [← AddMonoidHom.single_apply, ← AddMonoidHom.single_apply, ← map_nsmul, nsmul_eq_mul,
    mul_one, ZMod.natCast_zmod_val]

theorem pow_nsmul_single [NeZero p] (r : binomialIndices p e) :
    p ^ orderExponent p e r k •
      (Pi.single r 1 : (s : binomialIndices p e) → ZMod (p ^ orderExponent p e s k)) = 0 := by
  have h0 : p ^ orderExponent p e r k • (1 : ZMod (p ^ orderExponent p e r k)) = 0 := by
    rw [nsmul_eq_mul, mul_one, ZMod.natCast_self]
  rw [← AddMonoidHom.single_apply, ← map_nsmul, h0, map_zero]

theorem exists_coordinateMap_eq [NeZero p] (hp : p.Prime) (_he : Monotone e)
    (m : (r : binomialIndices p e) → ZMod (p ^ orderExponent p e r k)) :
    ∃ z, coordinateMap hp e k z = circleEmbedding p e k m := by
  by_contra hne
  push Not at hne
  set H := (coordinateMap hp e k).range.comap (circleEmbedding p e k) with hH
  have hm : (QuotientAddGroup.mk m : _ ⧸ H) ≠ 0 := by
    intro h0
    rw [QuotientAddGroup.eq_zero_iff, hH, AddSubgroup.mem_comap, AddMonoidHom.mem_range] at h0
    obtain ⟨z, hz⟩ := h0
    exact hne z hz
  obtain ⟨c, hc⟩ := CharacterModule.exists_character_apply_ne_zero_of_ne_zero hm
  set ψ := (realCharacter c).comp (QuotientAddGroup.mk' H) with hψ
  have hψH : ∀ z m', circleEmbedding p e k m' = coordinateMap hp e k z → ψ m' = 0 := by
    intro z m' hm'
    have hmem : m' ∈ H := by
      rw [hH, AddSubgroup.mem_comap, AddMonoidHom.mem_range]
      exact ⟨z, hm'.symm⟩
    rw [hψ, AddMonoidHom.comp_apply, QuotientAddGroup.mk'_apply,
      (QuotientAddGroup.eq_zero_iff m').2 hmem, map_zero]
  have hμ : ∀ r : binomialIndices p e, ∃ μ : ZMod (p ^ orderExponent p e r k),
      ZMod.toAddCircle μ = ψ (Pi.single r 1) := fun r =>
    exists_eq_toAddCircle (by rw [← map_nsmul, pow_nsmul_single, map_zero])
  choose μ hμ using hμ
  have hψsum : ∀ m' : (r : binomialIndices p e) → ZMod (p ^ orderExponent p e r k),
      ψ m' = ∑ r, (m' r).val • ψ (Pi.single r 1) := by
    intro m'
    conv_lhs => rw [← Finset.univ_sum_single m']
    rw [map_sum]
    exact Finset.sum_congr rfl fun r _ => by rw [single_eq_val_nsmul m' r, map_nsmul]
  have hzero : ∀ x : CyclicProduct p e,
      ∑ r : binomialIndices p e, (μ r).val • structureMap p e k r x = 0 := by
    intro x
    obtain ⟨m', hm'⟩ := exists_coordinate hp (k := k)
      (augmentationClass k (AddMonoidAlgebra.single x 1))
    have h1 := hψH _ m' hm'
    rw [hψsum] at h1
    refine (Finset.sum_congr rfl fun r _ => ?_).trans h1
    have hx := congr_fun hm' r
    rw [circleEmbedding_apply, coordinateMap_augmentationClass hp x r] at hx
    rw [← hx, ← hμ r]
    exact val_nsmul_toAddCircle_comm _ _
  have hF : ∑ r ∈ binomialIndices p e,
      (if h : r ∈ binomialIndices p e then ((μ ⟨r, h⟩).val : ℤ) else 0) •
        structureMap p e k r = 0 := by
    funext x
    rw [Finset.sum_apply, Pi.zero_apply, ← Finset.sum_coe_sort]
    refine (Finset.sum_congr rfl fun r _ => ?_).trans (hzero x)
    rw [Pi.smul_apply, dite_eq_left r.2, natCast_zsmul]
  have hμ0 : ∀ r : binomialIndices p e, μ r = 0 := by
    intro r
    have hd := dvd_of_sum_zsmul_eq_zero hp _ hF r r.2
    rw [dite_eq_left r.2] at hd
    have hv : (μ r).val = 0 :=
      Nat.eq_zero_of_dvd_of_lt (Int.natCast_dvd_natCast.1 hd) (ZMod.val_lt (μ r))
    exact (ZMod.val_eq_zero _).1 hv
  have hψm : ψ m = 0 := by
    rw [hψsum m]
    exact Finset.sum_eq_zero fun r _ => by rw [← hμ r, hμ0 r, map_zero, smul_zero]
  have h2 : ratCircleHom (c (QuotientAddGroup.mk m)) = ratCircleHom 0 := by
    rw [map_zero]
    exact hψm
  exact hc (ratCircleHom_injective h2)

theorem augmentationQuotientStructure :
    ∀ p : ℕ, p.Prime → ∀ (n : ℕ) (e : Fin n → ℕ), (∀ i, 1 ≤ e i) → Monotone e → ∀ k : ℕ,
      Nonempty (augmentationQuotient (CyclicProduct p e) 1 (k + 1) ≃+
        ((r : binomialIndices p e) → ZMod (p ^ orderExponent p e r k))) := by
  intro p hp n e _ he k
  have : NeZero p := ⟨hp.ne_zero⟩
  have hrange : (coordinateMap hp e k).range = (circleEmbedding p e k).range := by
    ext w
    rw [AddMonoidHom.mem_range, AddMonoidHom.mem_range]
    constructor
    · rintro ⟨z, rfl⟩
      exact exists_coordinate hp z
    · rintro ⟨m, rfl⟩
      exact exists_coordinateMap_eq hp he m
  exact ⟨(AddMonoidHom.ofInjective (coordinateMap_injective hp he)).trans
    ((AddEquiv.addSubgroupCongr hrange).trans
      (AddMonoidHom.ofInjective circleEmbedding_injective).symm)⟩

theorem structureOfPolynomialMaps : StructureOfPolynomialMaps :=
  fun p hp n e he hm k =>
    ⟨polynomialMapStructure p hp n e he hm k, augmentationQuotientStructure p hp n e he hm k⟩

end B0103
