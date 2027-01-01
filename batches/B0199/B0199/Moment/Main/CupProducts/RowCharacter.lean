module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

namespace B0199.Moment.CupProducts

variable {G M : Type} [Group G] [AddCommGroup M] {p : ℕ}

abbrev IsDistribAction (act : G → M → M) : Prop :=
  (∀ x, act 1 x = x) ∧ (∀ g h x, act (g * h) x = act g (act h x)) ∧
    ∀ g x y, act g (x + y) = act g x + act g y

abbrev IsCharacter (κ : G → ZMod p) : Prop :=
  κ 1 = 1 ∧ ∀ g h, κ (g * h) = κ g * κ h

abbrev IsCocycle (act : G → M → M) (u : G → M) : Prop :=
  ∀ g h, u (g * h) = u g + act g (u h)

abbrev IsDualCocycle (act : G → M → M) (κ : G → ZMod p) (w : G → M →+ ZMod p) : Prop :=
  ∀ g h x, w (g * h) x = w g x + κ g * w h (act g⁻¹ x)

def rowValue (u : G → M) (w : G → M →+ ZMod p) (a b : ZMod p) (l : M →+ ZMod p) (m : M)
    (h : G) : ZMod p :=
  a * l (u h) + b * w h m

variable {act : G → M → M} {κ : G → ZMod p} {u : G → M} {w : G → M →+ ZMod p}

theorem act_mul_inv (hact : IsDistribAction act) (g : G) (x : M) : act g (act g⁻¹ x) = x := by
  rw [← hact.2.1, mul_inv_cancel, hact.1]

theorem act_inv_mul (hact : IsDistribAction act) (g : G) (x : M) : act g⁻¹ (act g x) = x := by
  rw [← hact.2.1, inv_mul_cancel, hact.1]

theorem act_inv_of_trivial (hact : IsDistribAction act) {τ : G} (hτ : ∀ x, act τ x = x)
    (x : M) : act τ⁻¹ x = x := by
  rw [← hτ (act τ⁻¹ x), act_mul_inv hact]

theorem act_zero (hact : IsDistribAction act) (g : G) : act g (0 : M) = 0 := by
  have h := hact.2.2 g 0 0
  rw [add_zero] at h
  exact left_eq_add.mp h

theorem character_inv (hκ : IsCharacter κ) {g : G} (hg : κ g = 1) : κ g⁻¹ = 1 := by
  have h := hκ.2 g g⁻¹
  rw [mul_inv_cancel, hκ.1, hg, one_mul] at h
  exact h.symm

theorem cocycle_one (hact : IsDistribAction act) (hu : IsCocycle act u) : u 1 = 0 := by
  have h := hu 1 1
  rw [one_mul, hact.1] at h
  exact left_eq_add.mp h

theorem cocycle_conj (hact : IsDistribAction act) (hu : IsCocycle act u) {τ : G}
    (hτ : ∀ x, act τ x = x) (k : G) : u (k * τ * k⁻¹) = act k (u τ) := by
  have h1 := hu (k * τ) k⁻¹
  have h2 := hu k τ
  have h3 := hu k k⁻¹
  rw [mul_inv_cancel, cocycle_one hact hu] at h3
  rw [h1, h2, hact.2.1, hτ]
  calc u k + act k (u τ) + act k (u k⁻¹) = act k (u τ) + (u k + act k (u k⁻¹)) := by abel
    _ = act k (u τ) := by rw [← h3, add_zero]

theorem dual_cocycle_one (hκ : IsCharacter κ) (hact : IsDistribAction act)
    (hw : IsDualCocycle act κ w) : w 1 = 0 := by
  ext x
  have h := hw 1 1 x
  rw [one_mul, hκ.1, one_mul, inv_one, hact.1] at h
  rw [AddMonoidHom.zero_apply]
  exact left_eq_add.mp h

theorem dual_cocycle_conj (hκ : IsCharacter κ) (hact : IsDistribAction act)
    (hw : IsDualCocycle act κ w) {τ : G} (hτ : ∀ x, act τ x = x) (hκτ : κ τ = 1) (k : G)
    (x : M) : w (k * τ * k⁻¹) x = κ k * w τ (act k⁻¹ x) := by
  have h0 := hw k k⁻¹ x
  rw [mul_inv_cancel, dual_cocycle_one hκ hact hw, AddMonoidHom.zero_apply] at h0
  have hinv : act (k * τ)⁻¹ x = act k⁻¹ x := by
    rw [mul_inv_rev, hact.2.1, act_inv_of_trivial hact hτ]
  rw [hw (k * τ) k⁻¹, hw k τ, hκ.2, hκτ, mul_one, hinv]
  linear_combination -h0

theorem dual_fixed_invariant (hact : IsDistribAction act) {l : M →+ ZMod p} {g : G}
    (hκg : κ g = 1) (hl : ∀ x, κ g * l (act g⁻¹ x) = l x) (x : M) : l (act g x) = l x := by
  have h := hl (act g x)
  rw [hκg, one_mul, act_inv_mul hact] at h
  exact h.symm

theorem row_additive (hact : IsDistribAction act) (hu : IsCocycle act u)
    (hw : IsDualCocycle act κ w) (H : Subgroup G) (a b : ZMod p) (l : M →+ ZMod p) (m : M)
    (hκH : ∀ g ∈ H, κ g = 1) (hm : ∀ g ∈ H, act g m = m)
    (hl : ∀ g ∈ H, ∀ x, κ g * l (act g⁻¹ x) = l x) {g : G} (hg : g ∈ H) (h : G) :
    rowValue u w a b l m (g * h) = rowValue u w a b l m g + rowValue u w a b l m h := by
  unfold rowValue
  rw [hu g h, hw g h m, map_add, dual_fixed_invariant hact (hκH g hg) (hl g hg),
    hm g⁻¹ (H.inv_mem hg), hκH g hg, one_mul]
  ring

theorem row_one (hκ : IsCharacter κ) (hact : IsDistribAction act) (hu : IsCocycle act u)
    (hw : IsDualCocycle act κ w) (a b : ZMod p) (l : M →+ ZMod p) (m : M) :
    rowValue u w a b l m 1 = 0 := by
  unfold rowValue
  rw [cocycle_one hact hu, dual_cocycle_one hκ hact hw, map_zero, AddMonoidHom.zero_apply]
  ring

theorem row_conj (hκ : IsCharacter κ) (hact : IsDistribAction act) (hu : IsCocycle act u)
    (hw : IsDualCocycle act κ w) {τ : G} (hτ : ∀ x, act τ x = x) (hκτ : κ τ = 1)
    (a b : ZMod p) (l : M →+ ZMod p) (m : M) (k : G) :
    rowValue u w a b l m (k * τ * k⁻¹) = a * l (act k (u τ)) + b * (κ k * w τ (act k⁻¹ m)) := by
  unfold rowValue
  rw [cocycle_conj hact hu hτ k, dual_cocycle_conj hκ hact hw hτ hκτ k m]

theorem row_conj_zero (hκ : IsCharacter κ) (hact : IsDistribAction act)
    (hu : IsCocycle act u) (hw : IsDualCocycle act κ w) {g : G} (hg : ∀ x, act g x = x)
    (hκg : κ g = 1) (hug : u g = 0) (hwg : w g = 0) (a b : ZMod p) (l : M →+ ZMod p) (m : M)
    (k : G) : rowValue u w a b l m (k * g * k⁻¹) = 0 := by
  rw [row_conj hκ hact hu hw hg hκg a b l m k, hug, hwg, AddMonoidHom.zero_apply,
    act_zero hact, map_zero]
  ring

omit [Group G] in
theorem isLocallyConstant_rowValue [TopologicalSpace G] (hu : IsLocallyConstant u)
    (hw : IsLocallyConstant w) (a b : ZMod p) (l : M →+ ZMod p) (m : M) :
    IsLocallyConstant (rowValue u w a b l m) :=
  hu.comp₂ hw fun x f => a * l x + b * f m

def rowHom (hκ : IsCharacter κ) (hact : IsDistribAction act) (hu : IsCocycle act u)
    (hw : IsDualCocycle act κ w) (H : Subgroup G) (a b : ZMod p) (l : M →+ ZMod p) (m : M)
    (hκH : ∀ g ∈ H, κ g = 1) (hm : ∀ g ∈ H, act g m = m)
    (hl : ∀ g ∈ H, ∀ x, κ g * l (act g⁻¹ x) = l x) : H →* Multiplicative (ZMod p) where
  toFun g := Multiplicative.ofAdd (rowValue u w a b l m g)
  map_one' := by
    change Multiplicative.ofAdd (rowValue u w a b l m 1) = 1
    rw [row_one hκ hact hu hw]
    rfl
  map_mul' g h := by
    change Multiplicative.ofAdd (rowValue u w a b l m (g.1 * h.1)) = _
    rw [row_additive hact hu hw H a b l m hκH hm hl g.2]
    rfl

theorem rowHom_apply (hκ : IsCharacter κ) (hact : IsDistribAction act) (hu : IsCocycle act u)
    (hw : IsDualCocycle act κ w) (H : Subgroup G) (a b : ZMod p) (l : M →+ ZMod p) (m : M)
    (hκH : ∀ g ∈ H, κ g = 1) (hm : ∀ g ∈ H, act g m = m)
    (hl : ∀ g ∈ H, ∀ x, κ g * l (act g⁻¹ x) = l x) (g : H) :
    Multiplicative.toAdd (rowHom hκ hact hu hw H a b l m hκH hm hl g) =
      rowValue u w a b l m g := rfl

end B0199.Moment.CupProducts
