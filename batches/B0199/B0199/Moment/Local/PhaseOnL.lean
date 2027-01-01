module

public import B0199.Moment.Local.PhaseCharacter

public section

namespace B0199.Moment.Local

open B0198.Arithmetic B0198.Twists B0198.Cohomology B0199.Cyclic NumberField B0199.Moment

theorem d₁_add (X : DiscreteModule) (b b' : X.One) : X.d₁ (b + b') = X.d₁ b + X.d₁ b' := by
  funext g h
  simp only [DiscreteModule.d₁, Pi.add_apply, smul_add]
  abel

theorem exists_unit_root {L : Type} [Field L] [IsAlgClosed L] {n : ℕ} (hn : 0 < n) (u : Lˣ) :
    ∃ w : Lˣ, w ^ n = u := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (u : L) hn
  have hz0 : z ≠ 0 := by
    rintro rfl
    rw [zero_pow hn.ne'] at hz
    exact u.ne_zero hz.symm
  exact ⟨Units.mk0 z hz0, Units.ext (by rw [Units.val_pow_eq_pow_val, Units.val_mk0, hz])⟩

variable {p : ℕ} [Fact p.Prime] {F L : Type} [Field F] [NumberField F] [Field L] [Algebra F L]
  [IsAlgClosure F L]

theorem kummerCharacter_apply
    (inv : ∀ v : B0198.Arithmetic.Place F,
      ((muModule p F L).restrict (decomposition L v)).Two →+ ZMod p)
    (hinv : ∀ v (b : ((muModule p F L).restrict (decomposition L v)).One),
      IsLocallyConstant b → inv v (((muModule p F L).restrict (decomposition L v)).d₁ b) = 0)
    [NeZero p] (z : kummerCycles p F L) :
    kummerCharacter p F L inv hinv z =
      circleChar p (∑ᶠ v, kummerValue p F L inv v (z.val.val.2 v)) :=
  rfl

theorem kummerValue_sum_boundary (hB : BrauerInjectivityP)
    (inv : ∀ v : B0198.Arithmetic.Place F,
      ((muModule p F L).restrict (decomposition L v)).Two →+ ZMod p)
    (hinv : ∀ v (b : ((muModule p F L).restrict (decomposition L v)).One),
      IsLocallyConstant b → inv v (((muModule p F L).restrict (decomposition L v)).d₁ b) = 0)
    (hrec : ∀ ω : (muModule p F L).Two, (muModule p F L).Continuous₂ ω →
      (muModule p F L).d₂ ω = 0 → ∑ᶠ v : B0198.Arithmetic.Place F,
        inv v (fun g h => ω g.1 h.1) = 0)
    (z : kummerCycles p F L) (hz : z.val ∈ relativeBoundaries (localL F L)) :
    ∑ᶠ v, kummerValue p F L inv v (z.val.val.2 v) = 0 := by
  classical
  have hp : p.Prime := Fact.out
  have : IsAlgClosed L := IsAlgClosure.isAlgClosed F
  obtain ⟨H, hHc, hdH, hl⟩ := hz
  have hz1 : z.val.val.1 = 0 := z.2.1
  have hdH0 : (unitsModule F L).d₂ H = 0 := hdH.trans hz1
  have hloc : ∀ v : B0198.Arithmetic.Place F,
      ∃ b : ((unitsModule F L).restrict (decomposition L v)).One, IsLocallyConstant b ∧
        ((unitsModule F L).restrict (decomposition L v)).d₁ b = fun g h => (p • H) g.1 h.1 := by
    intro v
    set Xv := (unitsModule F L).restrict (decomposition L v)
    obtain ⟨l, hlc, hle⟩ := hl v
    obtain ⟨ω, hω⟩ := z.2.2.1 v
    have hpb : IsBoundary (p • z.val.val.2 v) := by
      have h0 : p • rootInclTwo p F L v ω = 0 := by
        funext g h
        exact rootIncl_nsmul_eq_zero (ω g h)
      have e : p • z.val.val.2 v = p • (z.val.val.2 v - rootInclTwo p F L v ω) := by
        rw [nsmul_sub, h0, sub_zero]
      rw [e]
      exact isBoundary_nsmul hω.2.2 p
    obtain ⟨b, hb, hbe⟩ := hpb
    refine ⟨b - p • l, hb.sub (hlc.comp fun a => p • a), ?_⟩
    funext g h
    let H' : Xv.Two := fun g h => H g.1 h.1
    have e1 : Xv.d₁ b g h = p • z.val.val.2 v g h := hbe g h
    have e2 : H' g h + Xv.d₁ l g h = z.val.val.2 v g h := hle g h
    change Xv.d₁ (b - p • l) g h = p • H' g h
    rw [d₁_sub, d₁_nsmul, Pi.sub_apply, Pi.sub_apply, Pi.smul_apply, Pi.smul_apply, e1, ← e2,
      nsmul_add, add_sub_cancel_right]
  have hpc : (unitsModule F L).Continuous₂ (p • H) := hHc.comp fun a => p • a
  have hpd : (unitsModule F L).d₂ (p • H) = 0 := by rw [d₂_nsmul, hdH0, smul_zero]
  obtain ⟨k, hk, hdk⟩ := hB F L (p • H) hpc hpd hloc
  let rt : Lˣ → Lˣ := fun u => Classical.choose (exists_unit_root hp.pos u)
  have hrt : ∀ u, rt u ^ p = u := fun u => Classical.choose_spec (exists_unit_root hp.pos u)
  let r : (unitsModule F L).One := fun g => Additive.ofMul (rt (Additive.toMul (k g)))
  have hr : IsLocallyConstant r :=
    hk.comp fun u : (unitsModule F L).A => Additive.ofMul (rt (Additive.toMul u))
  have hpr : p • r = k := by
    funext g
    apply Additive.toMul.injective
    change Additive.toMul (p • Additive.ofMul (rt (Additive.toMul (k g)))) = Additive.toMul (k g)
    rw [toMul_nsmul, toMul_ofMul]
    exact hrt _
  let w : (unitsModule F L).Two := H - (unitsModule F L).d₁ r
  have hpw : p • w = 0 := by
    change p • (H - (unitsModule F L).d₁ r) = 0
    rw [nsmul_sub, ← d₁_nsmul, hpr, hdk, sub_self]
  have hwμ : ∀ g h, (Additive.toMul (w g h) : Lˣ) ^ p = 1 := by
    intro g h
    have e : p • w g h = 0 := congrFun (congrFun hpw g) h
    exact (toMul_nsmul p (show Additive Lˣ from w g h)).symm.trans
      ((congrArg Additive.toMul e).trans (toMul_zero : Additive.toMul (0 : Additive Lˣ) = 1))
  let ω₀ : (muModule p F L).Two := fun g h =>
    Additive.ofMul ⟨(Additive.toMul (w g h) : Lˣ), (mem_rootsOfUnity _ _).mpr (hwμ g h)⟩
  have hω₀ : ∀ g h, rootIncl p L (ω₀ g h) = w g h := fun g h => rfl
  have hwc : (unitsModule F L).Continuous₂ w := hHc.sub (d₁_continuous _ r hr)
  have hω₀c : (muModule p F L).Continuous₂ ω₀ :=
    root_locallyConstant (Function.uncurry ω₀) (Function.uncurry w) (fun a => rfl) hwc
  have hω₀d : (muModule p F L).d₂ ω₀ = 0 := by
    refine root_cocycle_global ω₀ w hω₀ ?_
    change (unitsModule F L).d₂ (H - (unitsModule F L).d₁ r) = 0
    rw [d₂_sub, hdH0, d₂_d₁, sub_self]
  have hrep : ∀ v, HasKummerRepresentative p F L v (z.val.val.2 v) (fun g h => ω₀ g.1 h.1) := by
    intro v
    set Xv := (unitsModule F L).restrict (decomposition L v)
    obtain ⟨l, hlc, hle⟩ := hl v
    refine ⟨hω₀c.comp_continuous (continuous_subtype_val.prodMap continuous_subtype_val), ?_, ?_⟩
    · funext g h k
      exact congrFun (congrFun (congrFun hω₀d g.1) h.1) k.1
    · let r' : Xv.One := fun g => r g.1
      refine ⟨l + r', hlc.add (hr.comp_continuous continuous_subtype_val), fun g h => ?_⟩
      let H' : Xv.Two := fun g h => H g.1 h.1
      have e2 : H' g h + Xv.d₁ l g h = z.val.val.2 v g h := hle g h
      have e4 : rootInclTwo p F L v (fun g h => ω₀ g.1 h.1) g h = H' g h - Xv.d₁ r' g h := rfl
      have e5 : Xv.d₁ (l + r') g h =
          z.val.val.2 v g h - rootInclTwo p F L v (fun g h => ω₀ g.1 h.1) g h := by
        rw [d₁_add, Pi.add_apply, Pi.add_apply, e4, ← e2]
        abel
      exact e5
  have hval : ∀ v, kummerValue p F L inv v (z.val.val.2 v) = inv v (fun g h => ω₀ g.1 h.1) :=
    fun v => kummerValue_eq inv hinv (hrep v)
  rw [finsum_congr hval]
  exact hrec ω₀ hω₀c hω₀d

omit [Fact p.Prime] in
theorem trivial_cocycle {q : PrimeIdeal F} [Fact p.Prime] (hq : (p : 𝓞 F) ∉ q.asIdeal)
    (hN : Ideal.absNorm q.asIdeal ≡ 1 [MOD p])
    (ω : ((muModule p F L).restrict (decomposition L (.inl q))).Two)
    (hd : ((muModule p F L).restrict (decomposition L (.inl q))).d₂ ω = 0) :
    ∀ g h k, ω g h + ω (g * h) k = ω h k + ω g (h * k) := by
  intro g h k
  have e : ((muModule p F L).restrict (decomposition L (.inl q))).d₂ ω g h k = 0 := by
    rw [hd]
    rfl
  have ht : g • ω h k = ω h k := decomposition_smul_root hq hN g.2 (ω h k)
  unfold DiscreteModule.d₂ at e
  rw [ht] at e
  calc ω g h + ω (g * h) k =
      ω g h + ω (g * h) k + (ω h k - ω (g * h) k + ω g (h * k) - ω g h) := by rw [e, add_zero]
    _ = ω h k + ω g (h * k) := by abel

theorem phaseOnLPConditional : PhaseOnLPConditional := by
  intro hB hR D
  classical
  have hp : D.p.Prime := Fact.out
  have : NeZero D.p := ⟨hp.ne_zero⟩
  obtain ⟨inv, hinv0, hrec, ⟨c, hnorm⟩, -⟩ := D.inputs D.F D.L
  obtain ⟨F₀, hF₀⟩ := (relativeExtension _ _ _ (localL D.F D.L) (kummerCycles D.p D.F D.L)
    (kummerCharacter D.p D.F D.L inv hinv0)).mpr fun z hz => by
      rw [kummerCharacter_apply, kummerValue_sum_boundary hB inv hinv0
        (fun ω hω hc => (hrec ω hω hc).2) z hz, map_zero]
  refine ⟨c, F₀, ?_⟩
  intro z Zs e hz1 hZs hout hmu he
  have hmem : ∀ q ∈ Zs, ∀ g h,
      (Additive.toMul (z.val.2 (.inl q) g h) : D.Lˣ) ∈ rootsOfUnity D.p D.L := by
    intro q hq g h
    rw [mem_rootsOfUnity]
    exact Units.ext (by rw [Units.val_pow_eq_pow_val, Units.val_one]; exact (hmu q hq).1 g h)
  have hω : ∀ q ∈ Zs, ∃ ω : ((muModule D.p D.F D.L).restrict (decomposition D.L (.inl q))).Two,
      ∀ g h, rootIncl D.p D.L (ω g h) = z.val.2 (.inl q) g h :=
    fun q hq => ⟨fun g h => Additive.ofMul ⟨_, hmem q hq g h⟩, fun g h => rfl⟩
  choose! ω hωe using hω
  have hzd : ∀ v, ((unitsModule D.F D.L).restrict (decomposition D.L v)).d₂ (z.val.2 v) = 0 := by
    intro v
    funext g h k
    rw [(z.2.2.2 v).2 g h k, hz1]
    rfl
  have hrep : ∀ q ∈ Zs, HasKummerRepresentative D.p D.F D.L (.inl q) (z.val.2 (.inl q)) (ω q) := by
    intro q hq
    refine ⟨root_locallyConstant (Function.uncurry (ω q)) (Function.uncurry (z.val.2 (.inl q)))
      (fun a => hωe q hq a.1 a.2) (z.2.2.2 (.inl q)).1,
      root_cocycle _ (ω q) _ (hωe q hq) (hzd _), ?_⟩
    have e0 : rootInclTwo D.p D.F D.L (.inl q) (ω q) = z.val.2 (.inl q) :=
      funext fun g => funext fun h => hωe q hq g h
    rw [e0, sub_self]
    exact isBoundary_zero
  have hzK : z ∈ kummerCycles D.p D.F D.L := by
    refine ⟨hz1, fun v => ?_, ?_⟩
    · by_cases hv : ∃ q ∈ Zs, v = .inl q
      · obtain ⟨q, hq, rfl⟩ := hv
        exact ⟨ω q, hrep q hq⟩
      · simp only [not_exists, not_and] at hv
        exact ⟨0, hasKummerRepresentative_zero (hout v hv)⟩
    · refine (Zs.image Sum.inl).finite_toSet.subset fun v hv => ?_
      by_contra hni
      apply hv
      apply hout v
      intro q hq e'
      apply hni
      rw [e']
      exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hq)
  refine (hF₀ ⟨z, hzK⟩).trans ?_
  rw [kummerCharacter_apply]
  change circleChar D.p (∑ᶠ v, kummerValue D.p D.F D.L inv v (z.val.2 v)) = _
  have hsupp : ∑ᶠ v, kummerValue D.p D.F D.L inv v (z.val.2 v) =
      ∑ q ∈ Zs, kummerValue D.p D.F D.L inv (.inl q) (z.val.2 (.inl q)) := by
    rw [finsum_eq_sum_of_support_subset (s := Zs.image Sum.inl)]
    · exact Finset.sum_image (fun a _ b _ h => Sum.inl_injective h)
    · intro v hv
      by_contra hni
      apply hv
      apply kummerValue_of_boundary inv hinv0
      apply hout v
      intro q hq e'
      apply hni
      rw [e']
      exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hq)
  have hloc : ∀ q ∈ Zs, kummerValue D.p D.F D.L inv (.inl q) (z.val.2 (.inl q)) =
      (c : ZMod D.p) * e q := by
    intro q hq
    obtain ⟨-, hpq, hN⟩ := hZs q hq
    rw [kummerValue_eq inv hinv0 (hrep q hq)]
    have hτ := selTau_spec D q hpq
    have hφ := selPhi_spec D q
    have hτD : selTau D q ∈ decomposition D.L (.inl q) := Ideal.inertia_le_stabilizer _ hτ.1
    have hinf : IsTameInflated D.p D.F D.L q (ω q) := fun g h k k' hk hk' =>
      rootIncl_injective ((hωe q hq _ _).trans (((hmu q hq).2 g h k k' hk hk').trans
        (hωe q hq g h).symm))
    rw [local_invariant_of_local hR D.odd (inv (.inl q)) (hinv0 (.inl q)) c
      (fun x π φ' hx hxI hπ hφ' => hnorm q x π φ' hpq hN hx hxI hπ hφ') (zetaL_spec D) hpq hN
      (selTau D q) (selPhi D q) hτ hφ.2 hφ.1 (ω q) (hrep q hq).1
      (trivial_cocycle hpq hN (ω q) (hrep q hq).2.1) hinf]
    congr 1
    have hz' : z.val.2 (.inl q) = fun g h => rootIncl D.p D.L (ω q g h) :=
      funext fun g => funext fun h => (hωe q hq g h).symm
    have hr : relationError (⟨selPhi D q, hφ.2⟩ : decomposition D.L (.inl q)) ⟨selTau D q, hτD⟩
        (Ideal.absNorm q.asIdeal) (z.val.2 (.inl q)) = rootIncl D.p D.L (relationError
          (⟨selPhi D q, hφ.2⟩ : decomposition D.L (.inl q)) ⟨selTau D q, hτD⟩
          (Ideal.absNorm q.asIdeal) (ω q)) := by
      rw [hz']
      exact relationError_map (rootIncl D.p D.L) _ _ _ (ω q)
    rw [rootLog_eq_iff]
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, he q hq hφ.2 hτD]
    exact (congrArg (fun a : Additive D.Lˣ => ((Additive.toMul a : D.Lˣ) : D.L)) hr).symm
  rw [hsupp, Finset.sum_congr rfl hloc, map_sum]
  simp only [circleChar_apply]
  exact (map_sum (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℚ))) _ Zs).symm

end B0199.Moment.Local
