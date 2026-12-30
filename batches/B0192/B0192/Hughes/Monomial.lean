module

public import B0192.Hughes.PrimitiveCoefficient

public section

namespace B0192

open SkewLaurentSeries NatOrdinal

variable {U G D : Type*} [Group U] [Group G] [DivisionRing D]
  {deg : U →* G} {φ : U →* Dˣ} {ε : U} {L : Subgroup G}

theorem eq_zero_of_trivial_twist (k : unitClosure deg φ L →+* CentralLaurentSeries D)
    (hk : ∀ u (hu : deg u ∈ L), k ⟨φ u, unit_mem_unitClosure deg φ hu⟩ =
      single (φ u : D) (characterExponent (1 : L →* Multiplicative ℤ) (deg u)))
    (x : unitClosure deg φ L) (hx : x ≠ 0) {n : ℤ} (he : k x = single x.val n) : n = 0 := by
  let S : Set (unitClosure deg φ L) := Set.range fun u : L.comap deg =>
    (⟨φ u, unit_mem_unitClosure deg φ u.2⟩ : unitClosure deg φ L)
  have hl : unitClosure deg φ L ≤ (Subfield.closure S).map (unitClosure deg φ L).subtype := by
    refine Subfield.closure_le.mpr ?_
    rintro _ ⟨u, hu, rfl⟩
    exact Subfield.mem_map.mpr ⟨_, Subfield.subset_closure ⟨⟨u, hu⟩, rfl⟩, rfl⟩
  have h : Set.EqOn k ((C 1).comp (unitClosure deg φ L).subtype) S := by
    rintro _ ⟨u, rfl⟩
    have hu : deg u ∈ L := u.2
    rw [hk u hu, characterExponent_eq _ hu, MonoidHom.one_apply, toAdd_one]
    rfl
  obtain ⟨y, hy, hy'⟩ := Subfield.mem_map.mp (hl x.2)
  have hxy : y = x := Subtype.ext hy'
  have hc : k x = C 1 x.val := RingHom.eqOn_field_closure h (hxy ▸ hy)
  rw [hc, C_apply] at he
  by_contra hn
  have hz := congrArg (fun p : CentralLaurentSeries D => p.coeff n) he
  change (single x.val 0 : CentralLaurentSeries D).coeff n =
    (single x.val n : CentralLaurentSeries D).coeff n at hz
  rw [coeff_single, coeff_single, ite_eq_right hn, ite_eq_left rfl] at hz
  exact hx (Subtype.ext hz.symm)

theorem exists_factorization_of_unitClosure (hε : deg ε = 1) (hφε : (φ ε : D) = -1)
    (hd : Function.Surjective deg)
    (hi : ∀ P : Subgroup G, P ≤ L → P.FG → ∀ β : P →* Multiplicative ℤ,
      Function.Surjective β → IsPowerIndependent deg φ β)
    {x : D} (hx : x ∈ unitClosure deg φ L) (hn : x ≠ 0) :
    ∃ (P : Subgroup G) (a : unitClosure deg φ P) (u : U),
      P ≤ L ∧ P.FG ∧ deg u ∈ L ∧ x = a.val * (φ u : D) ∧ a ≠ 0 ∧
        ∀ (α : P →* Multiplicative ℤ) (k : unitClosure deg φ P →+* CentralLaurentSeries D),
          (∀ v (hv : deg v ∈ P), k ⟨φ v, unit_mem_unitClosure deg φ hv⟩ =
            single (φ v : D) (characterExponent α (deg v))) →
          ∀ n : ℤ, k a = single a.val n → α = 1 ∧ n = 0 := by
  obtain ⟨s, hs, hs'⟩ := exists_value_eq hε hφε L hx
  let S : Set NatOrdinal := {N | ∃ b : RationalTerm U,
    b.unitSet ⊆ L.comap deg ∧ b.value φ = some x ∧ b.tree = N}
  obtain ⟨T, ⟨t, ht, hv, he⟩, hmin⟩ := wellFounded_lt.has_min S ⟨s.tree, s, hs, hs', rfl⟩
  obtain ⟨p, u, hp, heq, hsub, hu⟩ := t.exists_isPrimitive
  have hle : Subgroup.closure t.unitSet ≤ L.comap deg := (Subgroup.closure_le _).mpr ht
  have hdu : deg u ∈ L := hle hu
  have hpt : p.tree = T := by
    rw [← he, RationalTerm.tree_eq_of_equiv heq, RationalTerm.tree_mulRight]
  rw [RationalTerm.value_eq_of_equiv φ heq, RationalTerm.value_mulRight] at hv
  obtain ⟨a, b, ha, hb, hab⟩ := extendedMul_eq_some hv
  rw [← Option.some.inj hb] at hab
  let P := Subgroup.closure (deg '' p.unitSet)
  have hP : P ≤ L := by
    refine (Subgroup.closure_le _).mpr ?_
    rintro _ ⟨v, h, rfl⟩
    exact hle (hsub h)
  have hf : P.FG := (Subgroup.fg_iff _).mpr ⟨_, rfl, p.unitSet_finite.image _⟩
  have hm : p.unitSet ⊆ P.comap deg := fun v h => Subgroup.subset_closure ⟨v, h, rfl⟩
  let z : unitClosure deg φ P := ⟨a, value_mem_unitClosure deg φ p hm ha⟩
  have hz : z ≠ 0 := fun h => hn (by rw [hab, show a = 0 from congrArg Subtype.val h, zero_mul])
  refine ⟨P, z, u, hP, hf, hdu, hab, hz, fun α k hk n hkz => ?_⟩
  by_cases h : α = 1
  · subst α
    exact ⟨rfl, eq_zero_of_trivial_twist k hk z hz hkz⟩
  have hne : ∃ y, α y ≠ 1 := by
    by_contra! h'
    exact h (MonoidHom.ext h')
  obtain ⟨b, hb, hbp, y, v, hy, hv, hzy⟩ := exists_smaller_of_monomial_twist hε hφε hd p hp
    rfl z ha hz α hne (hi P hP hf) k hk n hkz
  have hm' : b.unitSet ⊆ L.comap deg := fun _ h' => hP (hbp h')
  have hv' : v * u ∈ L.comap deg := (L.comap deg).mul_mem (hP hv) hdu
  exfalso
  have ht' : (b.mulRight (v * u)).tree < T := by
    rw [RationalTerm.tree_mulRight, ← hpt]
    exact hb
  have hv'' : (b.mulRight (v * u)).value φ = some x := by
    rw [RationalTerm.value_mulRight, hy, extendedMul_some, hab,
      show a = y * (φ v : D) from hzy, mul_assoc, map_mul, Units.val_mul]
  exact hmin _ ⟨_, RationalTerm.unitSet_mulRight_subset hv' b hm', hv'', rfl⟩ ht'

end B0192
