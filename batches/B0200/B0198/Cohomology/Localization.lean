module

public import B0198.Cohomology.Support
import Mathlib.Tactic.Abel

public section

namespace B0198.Cohomology

variable {V : Type} {X Y : DiscreteModule} {Z : V → DiscreteModule}
  {r : ∀ v, Localization X (Z v)} {S : Set V} {z : relativeCycles r}

theorem DiscreteModule.closed_iff {c : X.Two} :
    IsTwoCocycle c ↔ X.Continuous₂ c ∧ X.d₂ c = 0 := by
  constructor
  · intro h
    refine ⟨h.1, ?_⟩
    funext g i j
    have := h.2 g i j
    simp only [d₂, Pi.zero_apply]
    grind
  · rintro ⟨h, e⟩
    refine ⟨h, fun g i j => ?_⟩
    have := congrFun (congrFun (congrFun e g) i) j
    simp only [d₂, Pi.zero_apply] at this
    grind

theorem Localization.pull_cocycle (l : Localization X Y) {c : X.Two} (h : IsTwoCocycle c) :
    IsTwoCocycle (l.pull c) := by
  constructor
  · exact (h.1.comp_continuous ((l.continuous.comp continuous_fst).prodMk
      (l.continuous.comp continuous_snd))).comp l.incl
  · intro g i j
    simp only [pull, AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_mul, ← l.equivariant,
      ← map_add, h.2]

theorem Localization.pull_boundary (l : Localization X Y) {c : X.Two} (h : IsBoundary c) :
    IsBoundary (l.pull c) := by
  obtain ⟨b, hb, db⟩ := h
  refine ⟨l.incl ∘ b ∘ l.res, (hb.comp_continuous l.continuous).comp l.incl, ?_⟩
  intro g i
  simp only [Function.comp_apply, ← l.equivariant, map_mul, ← map_add, ← map_sub, db]
  rfl

theorem global_boundary (r : ∀ v, Localization X (Z v)) {c : X.Two} (h : IsTwoCocycle c) :
    ∃ z : relativeCycles r, z.val.1 = 0 ∧ (∀ v, z.val.2 v = (r v).pull c) ∧
      z ∈ relativeBoundaries r := by
  have hc := (DiscreteModule.closed_iff (X := X)).mp h
  have hv (v : V) := (DiscreteModule.closed_iff (X := Z v)).mp ((r v).pull_cocycle h)
  refine ⟨⟨(0, fun v => (r v).pull c), IsLocallyConstant.zero, ?_, ?_⟩,
    rfl, fun _ => rfl, c, hc.1, hc.2, fun v => ⟨0, IsLocallyConstant.zero, ?_⟩⟩
  · funext g i j k
    simp [DiscreteModule.d₃]
  · intro v
    refine ⟨(hv v).1, fun g i j => ?_⟩
    dsimp only
    rw [(hv v).2]
    exact (map_zero _).symm
  · intro g i
    simp [DiscreteModule.d₁, Localization.pull]

theorem supported_boundary (hz : Supported S z) (hb : z ∈ relativeBoundaries r) :
    ∃ c : X.Two, IsTwoCocycle c ∧ localSupport z = ramificationSet r c ∧
      ∀ v, IsBoundary ((r v).pull c + (r v).pull c) := by
  obtain ⟨c, hc, dc, hl⟩ := hb
  have e (v : V) : IsBoundary (z.val.2 v - (r v).pull c) := by
    obtain ⟨b, h, db⟩ := hl v
    refine ⟨b, h, fun g i => ?_⟩
    change (Z v).d₁ b g i = z.val.2 v g i - (r v).incl (c ((r v).res g) ((r v).res i))
    rw [← db, add_sub_cancel_left]
  refine ⟨c, (DiscreteModule.closed_iff (X := X)).mpr ⟨hc, dc.trans hz.1⟩, ?_, ?_⟩
  · ext v
    apply not_congr
    simpa only [sub_add_cancel] using (e v).add_iff (b := (r v).pull c)
  · intro v
    have a := ((e v).add (e v)).neg.add (hz.2.2.2 v)
    convert a using 1
    abel

end B0198.Cohomology
