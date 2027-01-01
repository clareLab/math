module

public import B0199.Moment.Means.RowCharacter
public import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

namespace B0199.Moment.Means

variable {G M : Type} [Group G] [AddCommGroup M] {p : ℕ}

abbrev distribMulActionOf {act : G → M → M} (hact : IsDistribAction act) :
    DistribMulAction G M where
  smul := act
  one_smul := hact.1
  mul_smul := hact.2.1
  smul_zero g := act_zero hact g
  smul_add := hact.2.2

theorem isDistribAction_prod {act : G → M → M} (hact : IsDistribAction act) :
    IsDistribAction (fun g (x : M × M) => (act g x.1, act g x.2)) :=
  ⟨fun _ => Prod.ext (hact.1 _) (hact.1 _),
    fun _ _ _ => Prod.ext (hact.2.1 _ _ _) (hact.2.1 _ _ _),
    fun _ _ _ => Prod.ext (hact.2.2 _ _ _) (hact.2.2 _ _ _)⟩

def pairDual (w w₁ : G → M →+ ZMod p) (g : G) : M × M →+ ZMod p :=
  (w g).comp (AddMonoidHom.fst M M) - (w₁ g).comp (AddMonoidHom.snd M M)

omit [Group G] in
theorem pairDual_apply (w w₁ : G → M →+ ZMod p) (g : G) (x : M × M) :
    pairDual w w₁ g x = w g x.1 - w₁ g x.2 := rfl

variable {act : G → M → M} {κ : G → ZMod p}

theorem isCocycle_prod {u u₁ : G → M} (hu : IsCocycle act u) (hu₁ : IsCocycle act u₁) :
    IsCocycle (fun g (x : M × M) => (act g x.1, act g x.2)) fun g => (u g, u₁ g) :=
  fun g h => Prod.ext (hu g h) (hu₁ g h)

theorem isDualCocycle_pairDual {w w₁ : G → M →+ ZMod p} (hw : IsDualCocycle act κ w)
    (hw₁ : IsDualCocycle act κ w₁) :
    IsDualCocycle (fun g (x : M × M) => (act g x.1, act g x.2)) κ (pairDual w w₁) := by
  intro g h x
  simp only [pairDual_apply]
  rw [hw g h, hw₁ g h]
  ring

theorem cup_coboundary_of_coboundaries (hact : IsDistribAction act)
    {u u₁ : G → M} {w w₁ : G → M →+ ZMod p} (hu₁ : IsCocycle act u₁) (hw : IsDualCocycle act κ w)
    (H : Subgroup G) (x : M →+ ZMod p) (y : M)
    (hx : ∀ g ∈ H, ∀ m, w g m - w₁ g m = κ g * x (act g⁻¹ m) - x m)
    (hy : ∀ g ∈ H, u g - u₁ g = act g y - y) :
    ∀ g ∈ H, ∀ h ∈ H, w g (act g (u h)) - w₁ g (act g (u₁ h)) =
      (-w g (act g y) + x (u₁ g)) + κ g * (-w h (act h y) + x (u₁ h)) -
        (-w (g * h) (act (g * h) y) + x (u₁ (g * h))) := by
  intro g hg h hh
  have e1 : u h = u₁ h + (act h y - y) := by rw [← hy h hh]; abel
  have e2 := hx g hg (act g (u₁ h))
  rw [act_inv_mul hact] at e2
  have e3 := hw g h (act (g * h) y)
  rw [← hact.2.1, inv_mul_cancel_left] at e3
  have e4 := hu₁ g h
  have hsub : ∀ a b : M, act g (a - b) = act g a - act g b := by
    intro a b
    have h' := hact.2.2 g (a - b) b
    rw [sub_add_cancel] at h'
    rw [h', add_sub_cancel_right]
  rw [e1, hact.2.2, hsub, ← hact.2.1, map_add, map_sub, e3, e4, map_add]
  linear_combination e2

end B0199.Moment.Means
