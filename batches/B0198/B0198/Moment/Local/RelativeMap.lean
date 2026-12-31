module

public import B0198.Cohomology.Defs

@[expose] public section

namespace B0198.Moment.Local

open B0198.Cohomology

variable {V : Type} {X X' : DiscreteModule} {Y Y' : V → DiscreteModule}

structure LocalizationMorphism (r : ∀ v, Localization X (Y v))
    (r' : ∀ v, Localization X' (Y' v)) where
  group : X'.G →* X.G
  continuous : Continuous group
  coeff : X.A →+ X'.A
  equivariant : ∀ g a, coeff (group g • a) = g • coeff a
  localGroup : ∀ v, (Y' v).G →* (Y v).G
  localContinuous : ∀ v, Continuous (localGroup v)
  localCoeff : ∀ v, (Y v).A →+ (Y' v).A
  localEquivariant : ∀ v g a, localCoeff v (localGroup v g • a) = g • localCoeff v a
  res_comm : ∀ v g, (r v).res (localGroup v g) = group ((r' v).res g)
  incl_comm : ∀ v a, localCoeff v ((r v).incl a) = (r' v).incl (coeff a)

namespace LocalizationMorphism

variable {r : ∀ v, Localization X (Y v)} {r' : ∀ v, Localization X' (Y' v)}
  (φ : LocalizationMorphism r r')

def localPull (v : V) (x : (Y v).Two) : (Y' v).Two :=
  fun g h => φ.localCoeff v (x (φ.localGroup v g) (φ.localGroup v h))

def cochainMap (z : RelativeCochain X Y) : RelativeCochain X' Y' :=
  (fun g h k => φ.coeff (z.1 (φ.group g) (φ.group h) (φ.group k)),
   fun v => φ.localPull v (z.2 v))

theorem localPull_add (v : V) (x y : (Y v).Two) :
    φ.localPull v (x + y) = φ.localPull v x + φ.localPull v y := by
  funext g h
  exact map_add _ _ _

theorem continuous₂_localPull (v : V) {x : (Y v).Two} (hx : (Y v).Continuous₂ x) :
    (Y' v).Continuous₂ (φ.localPull v x) :=
  (hx.comp_continuous ((φ.localContinuous v).prodMap (φ.localContinuous v))).comp _

theorem isBoundary_localPull (v : V) {x : (Y v).Two} (hx : IsBoundary x) :
    IsBoundary (φ.localPull v x) := by
  obtain ⟨b, hb, e⟩ := hx
  refine ⟨fun g => φ.localCoeff v (b (φ.localGroup v g)),
    (hb.comp_continuous (φ.localContinuous v)).comp _, fun g h => ?_⟩
  dsimp only
  change _ = φ.localCoeff v (x (φ.localGroup v g) (φ.localGroup v h))
  rw [← e, map_sub, map_add, map_mul, φ.localEquivariant]

theorem cochainMap_mem {z : RelativeCochain X Y} (hz : z ∈ relativeCycles r) :
    φ.cochainMap z ∈ relativeCycles r' := by
  obtain ⟨c3, d3, loc⟩ := hz
  refine ⟨(c3.comp_continuous (φ.continuous.prodMap
    (φ.continuous.prodMap φ.continuous))).comp _, ?_, fun v => ⟨φ.continuous₂_localPull v
    (loc v).1, fun g h k => ?_⟩⟩
  · funext g h k l
    have e := congrFun (congrFun (congrFun (congrFun d3 (φ.group g)) (φ.group h))
      (φ.group k)) (φ.group l)
    change X'.d₃ (fun g h k => φ.coeff (z.1 (φ.group g) (φ.group h) (φ.group k))) g h k l = 0
    have m : X'.d₃ (fun g h k => φ.coeff (z.1 (φ.group g) (φ.group h) (φ.group k))) g h k l =
        φ.coeff (X.d₃ z.1 (φ.group g) (φ.group h) (φ.group k) (φ.group l)) := by
      simp only [DiscreteModule.d₃, map_add, map_sub, map_mul, φ.equivariant]
    rw [m, e]
    exact map_zero _
  · change (Y' v).d₂ (φ.localPull v (z.2 v)) g h k =
      (r' v).incl (φ.coeff (z.1 (φ.group ((r' v).res g)) (φ.group ((r' v).res h))
        (φ.group ((r' v).res k))))
    have m : (Y' v).d₂ (φ.localPull v (z.2 v)) g h k = φ.localCoeff v ((Y v).d₂ (z.2 v)
        (φ.localGroup v g) (φ.localGroup v h) (φ.localGroup v k)) := by
      simp only [localPull, DiscreteModule.d₂, map_add, map_sub, map_mul, φ.localEquivariant]
    rw [m, (loc v).2, φ.incl_comm, φ.res_comm, φ.res_comm, φ.res_comm]

def cycleMap : relativeCycles r →+ relativeCycles r' where
  toFun z := ⟨φ.cochainMap z.val, φ.cochainMap_mem z.property⟩
  map_zero' := by
    apply Subtype.ext
    refine Prod.ext ?_ ?_
    · funext g h k
      exact map_zero _
    · funext v g h
      exact map_zero _
  map_add' z w := by
    apply Subtype.ext
    refine Prod.ext ?_ ?_
    · funext g h k
      exact map_add _ _ _
    · funext v g h
      exact map_add _ _ _

theorem cycleMap_val (z : relativeCycles r) :
    (φ.cycleMap z).val = φ.cochainMap z.val := rfl

theorem cycleMap_mem_boundaries {z : relativeCycles r} (hz : z ∈ relativeBoundaries r) :
    φ.cycleMap z ∈ relativeBoundaries r' := by
  obtain ⟨H, cH, dH, loc⟩ := hz
  refine ⟨fun g h => φ.coeff (H (φ.group g) (φ.group h)),
    (cH.comp_continuous (φ.continuous.prodMap φ.continuous)).comp _, ?_, fun v => ?_⟩
  · funext g h k
    change _ = φ.coeff (z.val.1 (φ.group g) (φ.group h) (φ.group k))
    rw [← dH]
    simp only [DiscreteModule.d₂, map_add, map_sub, map_mul, φ.equivariant]
  · obtain ⟨l, cl, el⟩ := loc v
    refine ⟨fun g => φ.localCoeff v (l (φ.localGroup v g)),
      (cl.comp_continuous (φ.localContinuous v)).comp _, fun g h => ?_⟩
    change _ = φ.localCoeff v (z.val.2 v (φ.localGroup v g) (φ.localGroup v h))
    rw [← el, map_add, φ.incl_comm, φ.res_comm, φ.res_comm]
    simp only [DiscreteModule.d₁, map_add, map_sub, map_mul, φ.localEquivariant]

def relativeMap : RelativeGroup r →+ RelativeGroup r' :=
  QuotientAddGroup.map _ _ φ.cycleMap fun _ hz => φ.cycleMap_mem_boundaries hz

theorem relativeMap_mk (z : relativeCycles r) :
    φ.relativeMap (QuotientAddGroup.mk z) = QuotientAddGroup.mk (φ.cycleMap z) := rfl

theorem localSupport_cycleMap (z : relativeCycles r) :
    localSupport (φ.cycleMap z) ⊆ localSupport z :=
  fun v hv hz => hv (φ.isBoundary_localPull v hz)

theorem localSupport_cycleMap_eq {S : Set V}
    (inj : ∀ v ∈ S, ∀ x : (Y v).Two, (Y v).Continuous₂ x → (Y v).d₂ x = 0 →
      IsBoundary (x + x) → IsBoundary (φ.localPull v x) → IsBoundary x)
    {z : relativeCycles r} (hz : Supported S z) :
    localSupport (φ.cycleMap z) = localSupport z := by
  refine (φ.localSupport_cycleMap z).antisymm fun v hv hb => hv ?_
  obtain ⟨c3, d3, loc⟩ := z.property
  refine inj v (hz.2.2.1 hv) (z.val.2 v) (loc v).1 ?_ (hz.2.2.2 v) hb
  funext g h k
  rw [(loc v).2, hz.1]
  exact map_zero _

theorem supported_cycleMap {S : Set V} {z : relativeCycles r} (hz : Supported S z) :
    Supported S (φ.cycleMap z) := by
  refine ⟨?_, hz.2.1.subset (φ.localSupport_cycleMap z),
    (φ.localSupport_cycleMap z).trans hz.2.2.1, fun v => ?_⟩
  · change (fun g h k => φ.coeff (z.val.1 (φ.group g) (φ.group h) (φ.group k))) = 0
    rw [hz.1]
    funext g h k
    exact map_zero _
  · change IsBoundary (φ.localPull v (z.val.2 v) + φ.localPull v (z.val.2 v))
    rw [← localPull_add]
    exact φ.isBoundary_localPull v (hz.2.2.2 v)

theorem halfCount_cycleMap {S : Set V}
    (inj : ∀ v ∈ S, ∀ x : (Y v).Two, (Y v).Continuous₂ x → (Y v).d₂ x = 0 →
      IsBoundary (x + x) → IsBoundary (φ.localPull v x) → IsBoundary x)
    {z : relativeCycles r} (hz : Supported S z) :
    halfCount (φ.cycleMap z) = halfCount z := by
  unfold halfCount
  rw [φ.localSupport_cycleMap_eq inj hz]

end LocalizationMorphism

end B0198.Moment.Local
