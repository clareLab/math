module

public import B0192.Hughes.Zeros
public import B0192.Hughes.CosetIndependence

@[expose] public section

namespace B0192

noncomputable section

open NatOrdinal

variable {U G : Type*} [Group U] [Group G] (deg : U →* G)

theorem hasSameZeros_of_mapUnits_subtype {D₁ D₂ : Type*} [DivisionRing D₁] [DivisionRing D₂]
    (φ₁ : U →* D₁ˣ) (φ₂ : U →* D₂ˣ) {N : Subgroup G} (b : RationalTerm (N.comap deg))
    (h : HasSameZeros φ₁ φ₂ (b.mapUnits (N.comap deg).subtype)) :
    HasSameZeros (unitClosureHom deg φ₁ N) (unitClosureHom deg φ₂ N) b := by
  rw [HasSameZeros, value_mapUnits_subtype, value_mapUnits_subtype, Option.map_eq_none_iff,
    Option.map_eq_none_iff, map_subtype_eq_some_zero, map_subtype_eq_some_zero] at h
  exact h

variable {ε : U} (hε : deg ε = 1)

include hε in
theorem exists_expansion_of_ne_none {D : Type*} [DivisionRing D] (φ : U →* Dˣ)
    (hφε : (φ ε : D) = -1) {W : Subgroup G} (α : W →* Multiplicative ℤ) {x : U}
    (hxW : deg x ∈ W) (hx : α ⟨deg x, hxW⟩ = Multiplicative.ofAdd 1)
    (hαI : IsPowerIndependent deg φ α) (Q : RationalTerm (W.comap deg))
    (hQ : (Q.mapUnits (W.comap deg).subtype).value φ ≠ none) :
    ∃ S, (Q.mapUnits (semidirectEmbedding deg α hxW hx)).expansion
        (unitClosureHom deg φ (kernelSubgroup α))
        (unitConj deg (mem_kernelSubgroup_iff_conj α hxW))
        ⟨ε, mem_comap_of_eq_one deg hε _⟩ = some S ∧
      ((Q.mapUnits (W.comap deg).subtype).value φ = some 0 ↔
        ∀ n, coeffValue (unitClosureHom deg φ (kernelSubgroup α)) (S.coeff n) = some 0) := by
  obtain ⟨j, hjC, hjs⟩ := exists_laurentExpansion deg φ (mem_kernelSubgroup_iff_conj α hxW)
    (kernelSubgroup_le α) hxW (exists_mul_zpow_mem_kernelSubgroup α hxW hx) (hαI x hxW hx)
  rw [value_mapUnits_subtype] at hQ ⊢
  obtain ⟨Y, hY⟩ : ∃ Y, Q.value (unitClosureHom deg φ W) = some Y :=
    Option.ne_none_iff_exists'.1 fun h => hQ (by rw [h]; rfl)
  have hexp := expansion_value_eq deg φ hε hφε α hxW hx j hjC hjs Q
  rw [hY, Option.map_some] at hexp
  obtain ⟨S, hS, hSv⟩ := exists_eq_some_of_optionSeriesValue hexp
  refine ⟨S, hS, ?_⟩
  rw [hY, Option.map_some, Option.some.injEq]
  constructor
  · intro h0 n
    have hY0 : Y = 0 := Subtype.ext h0
    rw [seriesValue_coeff _ _ hSv n, hY0, map_zero, SkewLaurentSeries.coeff_zero]
  · intro h0
    have hj : j Y = 0 := SkewLaurentSeries.ext fun n => by
      have h1 := seriesValue_coeff _ _ hSv n
      rw [h0 n] at h1
      rw [SkewLaurentSeries.coeff_zero]
      exact (Option.some.inj h1).symm
    have hY0 : Y = 0 := (map_eq_zero_iff j j.injective).1 hj
    rw [hY0]
    rfl

variable {D₁ D₂ : Type*} [DivisionRing D₁] [DivisionRing D₂] (φ₁ : U →* D₁ˣ) (φ₂ : U →* D₂ˣ)
  (hφ₁ : (φ₁ ε : D₁) = -1) (hφ₂ : (φ₂ ε : D₂) = -1) (hdeg : Function.Surjective deg)
  (hG : IsLocallyIndicable G) (h₁ : IsFinitelyPowerIndependent deg φ₁)
  (h₂ : IsFinitelyPowerIndependent deg φ₂) {K₀ : Type*} [DivisionRing K₀]
  (ψ : (⊥ : Subgroup G).comap deg →* K₀ˣ) (ρ₁ : K₀ →+* D₁) (ρ₂ : K₀ →+* D₂)
  (hρ₁ : ∀ u : (⊥ : Subgroup G).comap deg, (φ₁ u : D₁) = ρ₁ (ψ u))
  (hρ₂ : ∀ u : (⊥ : Subgroup G).comap deg, (φ₂ u : D₂) = ρ₂ (ψ u))

theorem value_eq_map_of_degree_eq_one {D : Type*} [DivisionRing D] (φ : U →* Dˣ)
    (ρ : K₀ →+* D) (hρ : ∀ u : (⊥ : Subgroup G).comap deg, (φ u : D) = ρ (ψ u))
    (p : RationalTerm ((⊥ : Subgroup G).comap deg)) :
    (p.mapUnits ((⊥ : Subgroup G).comap deg).subtype).value φ = (p.value ψ).map ρ := by
  rw [← RationalTerm.value_map_ringHom ρ ψ ρ.injective, RationalTerm.value_mapUnits]
  congr 1
  exact MonoidHom.ext fun w => Units.ext (hρ w)

theorem map_eq_some_zero_iff {D : Type*} [DivisionRing D] (ρ : K₀ →+* D) (x : Option K₀) :
    x.map ρ = some 0 ↔ x = some 0 := by
  cases x with
  | none => simp
  | some a =>
    simp only [Option.map_some, Option.some.injEq]
    exact ⟨fun h => ρ.injective (h.trans (map_zero ρ).symm), fun h => by rw [h, map_zero]⟩

include hε hφ₁ hφ₂ hdeg hG h₁ h₂ hρ₁ hρ₂ in
theorem eq_some_zero_iff_of_lt {T : NatOrdinal}
    (hC : ∀ f : RationalTerm U, f.tree < T → HasSameZeros φ₁ φ₂ f)
    (t : RationalTerm U) (ht : t.tree = T)
    (hn₁ : t.value φ₁ ≠ none) (hn₂ : t.value φ₂ ≠ none) :
    t.value φ₁ = some 0 ↔ t.value φ₂ = some 0 := by
  classical
  obtain ⟨p, u, hp, heq, -, -⟩ := RationalTerm.exists_isPrimitive t
  have hv₁ : t.value φ₁ = extendedMul (p.value φ₁) (some (φ₁ u : D₁)) := by
    rw [RationalTerm.value_eq_of_equiv _ heq, RationalTerm.value_mulRight]
  have hv₂ : t.value φ₂ = extendedMul (p.value φ₂) (some (φ₂ u : D₂)) := by
    rw [RationalTerm.value_eq_of_equiv _ heq, RationalTerm.value_mulRight]
  rw [hv₁, extendedMul_some_eq_zero (Units.ne_zero _), hv₂,
    extendedMul_some_eq_zero (Units.ne_zero _)]
  have hpn₁ : p.value φ₁ ≠ none := fun h0 => hn₁ (by rw [hv₁, h0]; rfl)
  have hpn₂ : p.value φ₂ ≠ none := fun h0 => hn₂ (by rw [hv₂, h0]; rfl)
  have hpT : p.tree = T := by
    rw [← ht, RationalTerm.tree_eq_of_equiv heq, RationalTerm.tree_mulRight]
  obtain ⟨W, hW⟩ : ∃ W : Subgroup G, W = Subgroup.closure (deg '' p.unitSet) := ⟨_, rfl⟩
  have hpW : p.unitSet ⊆ W.comap deg := fun v hv => by
    show deg v ∈ W
    rw [hW]
    exact Subgroup.subset_closure ⟨v, hv, rfl⟩
  by_cases hWb : W = ⊥
  · have hp0 : p.unitSet ⊆ (⊥ : Subgroup G).comap deg := by
      rw [← hWb]
      exact hpW
    have hQp : (p.restrict _ hp0).mapUnits ((⊥ : Subgroup G).comap deg).subtype = p :=
      RationalTerm.mapUnits_restrict _ _ _
    rw [← hQp, value_eq_map_of_degree_eq_one deg ψ φ₁ ρ₁ hρ₁,
      value_eq_map_of_degree_eq_one deg ψ φ₂ ρ₂ hρ₂, map_eq_some_zero_iff,
      map_eq_some_zero_iff]
  · set Q := p.restrict (W.comap deg) hpW with hQ
    have hQp : Q.mapUnits (W.comap deg).subtype = p := RationalTerm.mapUnits_restrict _ _ _
    have hWfg : W.FG := by
      rw [hW]
      exact (Subgroup.fg_iff _).2 ⟨_, rfl, (RationalTerm.unitSet_finite p).image _⟩
    obtain ⟨α, hα⟩ := hG W hWb hWfg
    obtain ⟨y, hy⟩ := hα (Multiplicative.ofAdd 1)
    obtain ⟨x, hxy⟩ := hdeg (y : G)
    have hxW : deg x ∈ W := hxy ▸ y.2
    have hx : α ⟨deg x, hxW⟩ = Multiplicative.ofAdd 1 := by
      have e : (⟨deg x, hxW⟩ : W) = y := Subtype.ext hxy
      rw [e, hy]
    rw [← hQp] at hpn₁ hpn₂ ⊢
    obtain ⟨S₁, hS₁, hz₁⟩ := exists_expansion_of_ne_none deg hε φ₁ hφ₁ α hxW hx
      (isPowerIndependent_of_finitely hε hφ₁ h₁ α) Q hpn₁
    obtain ⟨S₂, hS₂, hz₂⟩ := exists_expansion_of_ne_none deg hε φ₂ hφ₂ α hxW hx
      (isPowerIndependent_of_finitely hε hφ₂ h₂ α) Q hpn₂
    have hQT : (Q.mapUnits (semidirectEmbedding deg α hxW hx)).tree = T := by
      rw [RationalTerm.tree_mapUnits, ← hpT, ← hQp, RationalTerm.tree_mapUnits]
    have hC' : ∀ d : RationalTerm ((kernelSubgroup α).comap deg), d.tree < T →
        HasSameZeros (unitClosureHom deg φ₁ (kernelSubgroup α))
          (unitClosureHom deg φ₂ (kernelSubgroup α)) d := fun d hd =>
      hasSameZeros_of_mapUnits_subtype deg φ₁ φ₂ d
        (hC _ (by rwa [RationalTerm.tree_mapUnits]))
    have hE := RationalTerm.expansion_congr (φ₁ := unitClosureHom deg φ₁ (kernelSubgroup α))
      (φ₂ := unitClosureHom deg φ₂ (kernelSubgroup α))
      (unitConj deg (mem_kernelSubgroup_iff_conj α hxW))
      ⟨ε, mem_comap_of_eq_one deg hε _⟩ hC' _ hQT.le
    rw [hS₁, hS₂, Option.some.injEq] at hE
    subst hE
    rw [hz₁, hz₂]
    refine forall_congr' fun n => ?_
    cases hn : S₁.coeff n with
    | none => simp [coeffValue]
    | some b =>
      have hb := RationalTerm.expansionBounded _ _ _ _ S₁ hS₁ n
      rw [hn, hQT] at hb
      have hlt : b.tree < T := by
        refine lt_of_le_of_ne hb.1 fun heqT => ?_
        have hT' : coeffTree (S₁.coeff n) =
            (Q.mapUnits (semidirectEmbedding deg α hxW hx)).tree := by
          rw [hQT, hn]
          exact heqT
        have hQprim : Q.IsPrimitive := RationalTerm.isPrimitive_of_mapUnits _
          (Subgroup.subtype_injective _) (by rw [hQp]; exact hp)
        obtain ⟨-, hunits⟩ := eq_zero_of_coeffTree_eq deg α hxW hx
          (unitClosureHom deg φ₁ (kernelSubgroup α)) ⟨ε, mem_comap_of_eq_one deg hε _⟩
          hQprim hS₁ hT'
        have hle : Subgroup.closure (deg '' p.unitSet) ≤ kernelSubgroup α := by
          refine (Subgroup.closure_le _).2 ?_
          rintro _ ⟨v, hv, rfl⟩
          rw [← hQp, RationalTerm.unitSet_mapUnits] at hv
          obtain ⟨w, hw, rfl⟩ := hv
          exact hunits w hw
        exact not_le_kernelSubgroup hα fun y hy => hle (by rw [← hW]; exact hy)
      exact (hasSameZeros_of_mapUnits_subtype deg φ₁ φ₂ b
        (hC _ (by rwa [RationalTerm.tree_mapUnits]))).2

include hε hφ₁ hφ₂ hdeg hG h₁ h₂ hρ₁ hρ₂ in
theorem hasSameZeros_of_isFinitelyPowerIndependent (t : RationalTerm U) :
    HasSameZeros φ₁ φ₂ t := by
  suffices H : ∀ T : NatOrdinal, ∀ t : RationalTerm U, t.tree = T → HasSameZeros φ₁ φ₂ t from
    H _ t rfl
  intro T
  induction T using WellFoundedLT.induction with
  | _ T ih =>
  intro t ht
  have hC : ∀ f : RationalTerm U, f.tree < T → HasSameZeros φ₁ φ₂ f := fun f hf => ih _ hf f rfl
  have hinf := RationalTerm.value_eq_none_iff_of_hasSameZeros hC t ht.le
  refine ⟨hinf, ?_⟩
  by_cases hn₁ : t.value φ₁ = none
  · rw [hn₁, hinf.1 hn₁]
    simp
  · exact eq_some_zero_iff_of_lt deg hε φ₁ φ₂ hφ₁ hφ₂ hdeg hG h₁ h₂ ψ ρ₁ ρ₂ hρ₁ hρ₂ hC t ht hn₁
      fun h => hn₁ (hinf.2 h)

include hε hφ₁ hφ₂ hdeg hG h₁ h₂ hρ₁ hρ₂ in
theorem exists_ringHom_of_isFinitelyPowerIndependent (hepic : unitClosure deg φ₁ ⊤ = ⊤) :
    ∃ θ : D₁ →+* D₂, ∀ u, θ (φ₁ u) = φ₂ u := by
  classical
  have hZ := hasSameZeros_of_isFinitelyPowerIndependent deg hε φ₁ φ₂ hφ₁ hφ₂ hdeg hG h₁ h₂ ψ ρ₁
    ρ₂ hρ₁ hρ₂
  have hall : ∀ d : D₁, d ∈ unitClosure deg φ₁ ⊤ := fun d => by
    rw [hepic]
    exact Subfield.mem_top d
  choose rep hrep using fun d => exists_value_eq hε hφ₁ ⊤ (hall d)
  have key : ∀ (t t' : RationalTerm U) (d : D₁), t.value φ₁ = some d →
      t'.value φ₁ = some d → t.value φ₂ = t'.value φ₂ := by
    intro t t' d ht ht'
    have h0 := (hZ (t.append (t'.mulLeft ε))).2.1 (by
      rw [RationalTerm.value_append, RationalTerm.value_mulLeft, ht, ht', hφ₁,
        extendedMul_some, extendedAdd_some, neg_one_mul, add_neg_cancel])
    rw [RationalTerm.value_append, RationalTerm.value_mulLeft, hφ₂] at h0
    obtain ⟨a, b, ha, hb, hab⟩ := extendedAdd_eq_some h0
    obtain ⟨c, e, hc, he, hce⟩ := extendedMul_eq_some hb
    have hc' : c = -1 := (Option.some.inj hc).symm
    rw [ha, he]
    rw [hce, hc', neg_one_mul] at hab
    exact congrArg some (add_neg_eq_zero.1 hab.symm)
  let θf : D₁ → D₂ := fun d => ((rep d).value φ₂).getD 0
  have hθ' : ∀ (t : RationalTerm U) (d : D₁), t.value φ₁ = some d →
      t.value φ₂ = some (θf d) := by
    intro t d ht
    rw [key t (rep d) d ht (hrep d).2]
    refine eq_some_getD_of_ne_none fun h0 => ?_
    have := (hZ (rep d)).1.2 h0
    rw [(hrep d).2] at this
    exact Option.some_ne_none _ this
  have hθ1 : θf 1 = 1 := by
    have h1 := hθ' (RationalTerm.ofUnit 1) 1 (by rw [RationalTerm.value_ofUnit, map_one]; rfl)
    rw [RationalTerm.value_ofUnit, map_one] at h1
    exact (Option.some.inj h1).symm
  have hθmul : ∀ d d', θf (d * d') = θf d * θf d' := fun d d' => by
    have h1 := hθ' ((rep d).mul (rep d')) (d * d') (by
      rw [RationalTerm.value_mul, (hrep d).2, (hrep d').2, extendedMul_some])
    rw [RationalTerm.value_mul, hθ' _ _ (hrep d).2, hθ' _ _ (hrep d').2, extendedMul_some] at h1
    exact (Option.some.inj h1).symm
  have hθ0 : θf 0 = 0 := by
    obtain ⟨t₀, -, ht₀⟩ := exists_value_eq_zero hε hφ₁ (⊤ : Subgroup G)
    have h1 := hθ' t₀ 0 ht₀
    rw [(hZ t₀).2.1 ht₀] at h1
    exact (Option.some.inj h1).symm
  have hθadd : ∀ d d', θf (d + d') = θf d + θf d' := fun d d' => by
    have h1 := hθ' ((rep d).append (rep d')) (d + d') (by
      rw [RationalTerm.value_append, (hrep d).2, (hrep d').2, extendedAdd_some])
    rw [RationalTerm.value_append, hθ' _ _ (hrep d).2, hθ' _ _ (hrep d').2,
      extendedAdd_some] at h1
    exact (Option.some.inj h1).symm
  let θ : D₁ →+* D₂ :=
    { toFun := θf
      map_one' := hθ1
      map_mul' := hθmul
      map_zero' := hθ0
      map_add' := hθadd }
  refine ⟨θ, fun u => ?_⟩
  have h1 := hθ' (RationalTerm.ofUnit u) (φ₁ u) (by rw [RationalTerm.value_ofUnit])
  rw [RationalTerm.value_ofUnit] at h1
  exact (Option.some.inj h1).symm

end

end B0192
