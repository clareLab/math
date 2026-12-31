module

public import B0198.Cohomology.QuadraticNorm
public import B0198.Cohomology.SylowDescent
import Mathlib.Tactic.Abel

public section

namespace B0198.Cohomology

namespace DiscreteModule

variable {X : DiscreteModule} {J H : Subgroup X.G} {c : X.Two}

theorem firstVanishing_restrict (hle : J ≤ H) (hv : FirstVanishing X J) :
    FirstVanishing (X.restrict H) (J.subgroupOf H) := by
  intro f hf df
  let e (g : J) : J.subgroupOf H := ⟨⟨g.val, hle g.property⟩, g.property⟩
  have he : Continuous e := (continuous_subtype_val.subtype_mk _).subtype_mk _
  obtain ⟨u, hu⟩ := hv (f ∘ e) (hf.comp_continuous he) (fun g h => df (e g) (e h))
  exact ⟨u, fun g => hu ⟨g.val.val, g.property⟩⟩

theorem restriction_cocycle (H : Subgroup X.G) (hc : IsTwoCocycle c) :
    IsTwoCocycle (X.restriction H c) := by
  refine ⟨?_, fun g h k => hc.2 g.val h.val k.val⟩
  exact hc.1.comp_continuous ((continuous_subtype_val.comp continuous_fst).prodMk
    (continuous_subtype_val.comp continuous_snd))

theorem restriction_split (H : Subgroup X.G) (hs : SplitsOver J c) :
    SplitsOver (M := X.A) (J.subgroupOf H) (X.restriction H c) := by
  obtain ⟨b, hb, db⟩ := hs
  let e (g : J.subgroupOf H) : J := ⟨g.val.val, g.property⟩
  have he : Continuous e := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  exact ⟨b ∘ e, hb.comp_continuous he, fun g h => db (e g) (e h)⟩

theorem factor_of_split (ho : IsOpen (H : Set X.G)) (hi : H.index = 2)
    (h₁ : FirstVanishing X H) (hc : IsTwoCocycle c) (hs : SplitsOver H c) :
    ∃ x : X.A, X.Invariants ⊤ x ∧ IsBoundary (c - X.factorSet H x) := by
  obtain ⟨τ, hτ, _⟩ := Subgroup.index_eq_two_iff_exists_notMem_and.mp hi
  obtain ⟨a, ha, da⟩ := normalize ho hi hc hs
  have hz : ∀ g h, h ∈ H → (c - X.d₁ a) g h = 0 :=
    fun g h e => sub_eq_zero.mpr (da g h e).symm
  have h := subtract_boundary hc ha
  obtain ⟨b, hb, db⟩ := normalize_left ho hi h₁ hτ h hz
  obtain ⟨hx, ex⟩ := invariant_factor hi hτ (subtract_boundary h hb)
    (fun g l e => sub_eq_zero.mpr (db g l e).symm)
  refine ⟨_, hx, a + b, ha.add hb, fun g l => ?_⟩
  rw [← ex]
  simp only [Pi.add_apply, Pi.sub_apply, d₁, smul_add]
  abel

end DiscreteModule

end B0198.Cohomology
