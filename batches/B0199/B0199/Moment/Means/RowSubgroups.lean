module

public import B0199.Moment.Means.RowCharacter
public import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Tactic.Ring

@[expose] public section

namespace B0199.Moment.Means

variable {G M : Type} [Group G] [AddCommGroup M] {p : ℕ}
variable {act : G → M → M} {κ : G → ZMod p} {u : G → M} {w : G → M →+ ZMod p}

def stabilizerOf (hact : IsDistribAction act) (m : M) : Subgroup G where
  carrier := {g | act g m = m}
  one_mem' := hact.1 m
  mul_mem' := fun {a b} ha hb => by
    change act (a * b) m = m
    change act a m = m at ha
    change act b m = m at hb
    rw [hact.2.1, hb, ha]
  inv_mem' := fun {a} ha => by
    change act a m = m at ha
    change act a⁻¹ m = m
    conv_lhs => rw [← ha]
    exact act_inv_mul hact a m

def characterKernel (hκ : IsCharacter κ) : Subgroup G where
  carrier := {g | κ g = 1}
  one_mem' := hκ.1
  mul_mem' := fun {a b} ha hb => by
    change κ (a * b) = 1
    change κ a = 1 at ha
    change κ b = 1 at hb
    rw [hκ.2, ha, hb, one_mul]
  inv_mem' := fun {a} ha => character_inv hκ ha

def dualStabilizerOf (hκ : IsCharacter κ) (hact : IsDistribAction act) (l : M →+ ZMod p) :
    Subgroup G where
  carrier := {g | ∀ x, κ g * l (act g⁻¹ x) = l x}
  one_mem' := fun x => by
    change κ 1 * l (act 1⁻¹ x) = l x
    rw [hκ.1, one_mul, inv_one, hact.1]
  mul_mem' := fun {a b} ha hb x => by
    change ∀ x, κ a * l (act a⁻¹ x) = l x at ha
    change ∀ x, κ b * l (act b⁻¹ x) = l x at hb
    rw [mul_inv_rev, hact.2.1, hκ.2, mul_assoc, hb, ha]
  inv_mem' := fun {a} ha x => by
    change ∀ x, κ a * l (act a⁻¹ x) = l x at ha
    have h1 := ha (act a x)
    rw [act_inv_mul hact] at h1
    have h2 := hκ.2 a⁻¹ a
    rw [inv_mul_cancel, hκ.1] at h2
    rw [inv_inv, ← h1, ← mul_assoc, ← h2, one_mul]

theorem row_additive_closure (hκ : IsCharacter κ) (hact : IsDistribAction act)
    (hu : IsCocycle act u) (hw : IsDualCocycle act κ w) (s : Set G) (a b : ZMod p)
    (l : M →+ ZMod p) (m : M)
    (hs : ∀ g ∈ s, κ g = 1 ∧ act g m = m ∧ ∀ x, κ g * l (act g⁻¹ x) = l x)
    {g : G} (hg : g ∈ Subgroup.closure s) (h : G) :
    rowValue u w a b l m (g * h) = rowValue u w a b l m g + rowValue u w a b l m h := by
  have hle : Subgroup.closure s ≤
      characterKernel hκ ⊓ stabilizerOf hact m ⊓ dualStabilizerOf hκ hact l := by
    rw [Subgroup.closure_le]
    intro x hx
    obtain ⟨h1, h2, h3⟩ := hs x hx
    exact ⟨⟨h1, h2⟩, h3⟩
  refine row_additive hact hu hw (characterKernel hκ ⊓ stabilizerOf hact m ⊓
    dualStabilizerOf hκ hact l) a b l m (fun x hx => hx.1.1) (fun x hx => hx.1.2)
    (fun x hx => hx.2) (hle hg) h

end B0199.Moment.Means
