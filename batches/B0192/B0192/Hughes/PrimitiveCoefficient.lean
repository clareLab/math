module

public import B0192.Hughes.TwistCoefficient

public section

namespace B0192

open SkewLaurentSeries

variable {U G D : Type*} [Group U] [Group G] [DivisionRing D]
  {deg : U →* G} {φ : U →* Dˣ} {ε : U} {H : Subgroup G}

theorem exists_smaller_of_monomial_twist (hε : deg ε = 1) (hφε : (φ ε : D) = -1)
    (hd : Function.Surjective deg) (p : RationalTerm U) (hp : p.IsPrimitive)
    (hH : H = Subgroup.closure (deg '' p.unitSet))
    (x : unitClosure deg φ H) (hv : p.value φ = some x.val) (hn : x ≠ 0)
    (α : H →* Multiplicative ℤ) (ha : ∃ y, α y ≠ 1)
    (hi : ∀ β : H →* Multiplicative ℤ, Function.Surjective β → IsPowerIndependent deg φ β)
    (k : unitClosure deg φ H →+* CentralLaurentSeries D)
    (hk : ∀ u (hu : deg u ∈ H), k ⟨φ u, unit_mem_unitClosure deg φ hu⟩ =
      single (φ u : D) (characterExponent α (deg u)))
    (d : ℤ) (hx : k x = single x.val d) :
    ∃ b : RationalTerm U, b.tree < p.tree ∧ b.unitSet ⊆ H.comap deg ∧
      ∃ (y : D) (u : U), b.value φ = some y ∧ deg u ∈ H ∧ x.val = y * (φ u : D) := by
  obtain ⟨z, hz⟩ := ha
  obtain ⟨m, t₀, ht, β, hm, hb, he⟩ := exists_divisor_hom (le_refl H) α ⟨z, z.2, hz⟩
  obtain ⟨t, rfl⟩ := hd t₀
  have hs : Function.Surjective β := fun a => ⟨(⟨deg t, ht⟩ : H) ^ a.toAdd, by
    rw [map_zpow, hb, ← ofAdd_zsmul, smul_eq_mul, mul_one, ofAdd_toAdd]⟩
  obtain ⟨j, hj, hjt⟩ := exists_laurentExpansion deg φ (mem_kernelSubgroup_iff_conj β ht)
    (kernelSubgroup_le β) ht (exists_mul_zpow_mem_kernelSubgroup β ht hb) (hi β hs t ht hb)
  obtain ⟨n, hn', hval⟩ := exists_twist_coefficient ht hb hm (fun a => he a a.2)
    j hj hjt k hk x hx hn
  have hpH : p.unitSet ⊆ H.comap deg := fun u hu => by
    change deg u ∈ H
    rw [hH]
    exact Subgroup.subset_closure ⟨u, hu, rfl⟩
  let Q := p.restrict (H.comap deg) hpH
  have hQ : Q.mapUnits (H.comap deg).subtype = p := RationalTerm.mapUnits_restrict _ _ _
  have hq : Q.value (unitClosureHom deg φ H) = some x :=
    value_subfield_eq deg φ Q (by rw [hQ, hv])
  obtain ⟨S, hS, hSv⟩ := exists_eq_some_of_optionSeriesValue
    ((expansion_value_eq deg φ hε hφε β ht hb j hj hjt Q).trans
      (show (Q.value (unitClosureHom deg φ H)).map j = some (j x) by rw [hq]; rfl))
  have hc := seriesValue_coeff _ _ hSv n
  cases h : S.coeff n with
  | none =>
    rw [h] at hc
    exact (hn' (Option.some.inj hc).symm).elim
  | some b =>
    rw [h] at hc
    have hbc : b.value (unitClosureHom deg φ (kernelSubgroup β)) = some ((j x).coeff n) := hc
    refine ⟨b.mapUnits ((kernelSubgroup β).comap deg).subtype, ?_, ?_,
      ((j x).coeff n : D), t ^ n, ?_, ?_, hval⟩
    · rw [RationalTerm.tree_mapUnits]
      have htree : (Q.mapUnits (semidirectEmbedding deg β ht hb)).tree = p.tree := by
        rw [RationalTerm.tree_mapUnits, ← hQ, RationalTerm.tree_mapUnits]
      have hbound := RationalTerm.expansionBounded _ _ _ _ S hS n
      rw [h, htree] at hbound
      refine lt_of_le_of_ne hbound.1 fun heq => ?_
      have heq' : coeffTree (S.coeff n) =
          (Q.mapUnits (semidirectEmbedding deg β ht hb)).tree := by rw [h, htree]; exact heq
      have hprim : Q.IsPrimitive := RationalTerm.isPrimitive_of_mapUnits _
        (Subgroup.subtype_injective _) (by rw [hQ]; exact hp)
      obtain ⟨-, hu⟩ := eq_zero_of_coeffTree_eq deg β ht hb _ _ hprim hS heq'
      apply not_le_kernelSubgroup hs
      have hle : Subgroup.closure (deg '' p.unitSet) ≤ kernelSubgroup β := by
        refine (Subgroup.closure_le _).mpr ?_
        rintro _ ⟨u, hmem, rfl⟩
        rw [← hQ, RationalTerm.unitSet_mapUnits] at hmem
        obtain ⟨v, hmem, rfl⟩ := hmem
        exact hu v hmem
      exact hH.trans_le hle
    · rw [RationalTerm.unitSet_mapUnits]
      rintro _ ⟨u, _, rfl⟩
      exact kernelSubgroup_le β u.2
    · rw [value_mapUnits_subtype, hbc]
      rfl
    · rw [map_zpow]
      exact H.zpow_mem ht _

end B0192
