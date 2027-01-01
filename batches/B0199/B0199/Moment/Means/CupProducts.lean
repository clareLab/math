module

public import B0199.Moment.Means.RowCharacter
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

namespace B0199.Moment.Means

variable {G M : Type} [Group G] [AddCommGroup M] {p : ℕ}

def IsTwistedCoboundary [TopologicalSpace G] (κ : G → ZMod p) (e : G → G → ZMod p) : Prop :=
  ∃ b : G → ZMod p, IsLocallyConstant b ∧ ∀ g h, e g h = b g + κ g * b h - b (g * h)

variable {act : G → M → M} {κ : G → ZMod p} {u : G → M} {w : G → M →+ ZMod p}

theorem cup_swap_identity (hact : IsDistribAction act) (hu : IsCocycle act u)
    (hw : IsDualCocycle act κ w) (g h : G) :
    w g (act g (u h)) + κ g * w h (act g⁻¹ (u g)) =
      w (g * h) (u (g * h)) - w g (u g) - κ g * w h (u h) := by
  rw [hu g h, hw g h]
  simp only [map_add, hact.2.2, act_inv_mul hact]
  ring

theorem twisted_coboundary_of_sum [TopologicalSpace G] {e e' : G → G → ZMod p}
    {c : G → ZMod p} (hc : IsLocallyConstant c)
    (hsum : ∀ g h, e g h + e' g h = c g + κ g * c h - c (g * h))
    (he : IsTwistedCoboundary κ e) : IsTwistedCoboundary κ e' := by
  obtain ⟨b, hb, hbe⟩ := he
  refine ⟨fun g => c g - b g, hc.comp₂ hb fun x y => x - y, fun g h => ?_⟩
  have := hsum g h
  rw [hbe] at this
  linear_combination this

theorem cup_swap_coboundary [TopologicalSpace G] (hact : IsDistribAction act)
    (hu : IsCocycle act u) (hw : IsDualCocycle act κ w) (hu' : IsLocallyConstant u)
    (hw' : IsLocallyConstant w) :
    IsTwistedCoboundary κ (fun g h => w g (act g (u h))) ↔
      IsTwistedCoboundary κ (fun g h => κ g * w h (act g⁻¹ (u g))) := by
  have hc : IsLocallyConstant fun k => -w k (u k) := hw'.comp₂ hu' fun f x => -f x
  have key : ∀ g h, w g (act g (u h)) + κ g * w h (act g⁻¹ (u g)) =
      -w g (u g) + κ g * -w h (u h) - -w (g * h) (u (g * h)) := by
    intro g h
    rw [cup_swap_identity hact hu hw g h]
    ring
  constructor
  · exact twisted_coboundary_of_sum hc key
  · exact twisted_coboundary_of_sum hc fun g h => (add_comm _ _).trans (key g h)

end B0199.Moment.Means
