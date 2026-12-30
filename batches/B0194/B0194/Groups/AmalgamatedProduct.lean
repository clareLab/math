module

public import B0194.Rank.DoubleKernel
public import B0194.Rank.ClassTRanks
public import B0194.Groups.TorsionFree

@[expose] public noncomputable section

namespace B0194.AmalgamatedProduct

open Monoid SemidirectProduct GroupDouble
open scoped Classical

universe u

variable {G H : Type u} [Group G] [Group H] (φ : Bool → H →* G)

abbrev GroupProduct := PushoutI φ

abbrev factor (b : Bool) : G →* GroupProduct φ := PushoutI.of (φ := φ) b

abbrev edge : H →* GroupProduct φ := PushoutI.base φ

def inclusion : GroupProduct φ →* Extension (edge φ) :=
  PushoutI.lift (fun b => (branch (edge φ) b).comp (factor φ b)) (inr.comp (edge φ)) (by
    intro b
    rw [MonoidHom.comp_assoc, show (factor φ b).comp (φ b) = edge φ from
      PushoutI.of_comp_eq_base (φ := φ) b, branch_agree])

theorem inclusion_of (b : Bool) (x : G) :
    inclusion φ (factor φ b x) = branch (edge φ) b (factor φ b x) :=
  PushoutI.lift_of (φ := φ) (i := b) _ _ _ _

theorem inclusion_right (x : GroupProduct φ) : (inclusion φ x).right = x := by
  have he : rightHom.comp (inclusion φ) = MonoidHom.id _ := by
    apply PushoutI.hom_ext_nonempty
    intro b
    apply MonoidHom.ext
    intro g
    change (inclusion φ (factor φ b g)).right = factor φ b g
    rw [inclusion_of]
    cases b <;> rfl
  exact DFunLike.congr_fun he x

def potential (b : Bool) (x : GroupProduct φ) : FreeGroup (GroupProduct φ ⧸ (edge φ).range) :=
  if b then (inclusion φ x).left * letter (edge φ) x else (inclusion φ x).left

theorem potential_mul (b : Bool) (x : GroupProduct φ) (g : G) :
    potential φ b (x * factor φ b g) = potential φ b x := by
  cases b
  · change (inclusion φ (x * factor φ false g)).left = (inclusion φ x).left
    rw [map_mul, inclusion_of, SemidirectProduct.mul_left]
    change (inclusion φ x).left * action (edge φ) (inclusion φ x).right 1 = _
    rw [map_one, mul_one]
  change (inclusion φ (x * factor φ true g)).left * letter (edge φ) (x * factor φ true g) =
    (inclusion φ x).left * letter (edge φ) x
  rw [map_mul, inclusion_of, SemidirectProduct.mul_left, inclusion_right]
  let i := edge φ
  let y := factor φ true g
  change (inclusion φ x).left * action i x (letter i 1 * (letter i y)⁻¹) *
    letter i (x * y) = _
  rw [map_mul, map_inv, action_letter, action_letter, mul_one, mul_assoc,
    inv_mul_cancel_right]

abbrev Side (b : Bool) := GroupProduct φ ⧸ (factor φ b).range

def value (b : Bool) : Side φ b → FreeGroup (GroupProduct φ ⧸ (edge φ).range) :=
  Quotient.lift (potential φ b) (by
    intro x y he
    obtain ⟨g, hg⟩ := QuotientGroup.leftRel_apply.mp he
    have h : y = x * factor φ b g := by rw [hg, mul_inv_cancel_left]
    rw [h, potential_mul])

abbrev Vertex := Side φ false ⊕ Side φ true

def count (x : GroupProduct φ) : Vertex φ → Multiplicative ℤ :=
  (FreeGroup.lift (fun a : GroupProduct φ ⧸ (edge φ).range =>
    if a = ↑x then Multiplicative.ofAdd (1 : ℤ) else 1)) ∘
      Sum.elim (value φ false) (value φ true)

def left (g : GroupProduct φ) : Vertex φ := .inl ↑g

def right (g : GroupProduct φ) : Vertex φ := .inr ↑g

theorem count_right (x g : GroupProduct φ) :
    count φ x (right φ g) = count φ x (left φ g) *
      if (↑g : GroupProduct φ ⧸ (edge φ).range) = ↑x then Multiplicative.ofAdd 1 else 1 := by
  let f := FreeGroup.lift (fun a : GroupProduct φ ⧸ (edge φ).range =>
    if a = ↑x then Multiplicative.ofAdd (1 : ℤ) else 1)
  change f ((inclusion φ g).left * FreeGroup.of (↑g : GroupProduct φ ⧸ (edge φ).range)) =
    f (inclusion φ g).left * _
  rw [map_mul]
  exact congrArg _ FreeGroup.lift_apply_of

theorem endpoints_eq {x g : GroupProduct φ}
    (h : (↑g : GroupProduct φ ⧸ (edge φ).range) = ↑x) :
    left φ g = left φ x ∧ right φ g = right φ x := by
  obtain ⟨a, ha⟩ := QuotientGroup.eq.mp h
  have he (b : Bool) : (↑g : Side φ b) = ↑x :=
    QuotientGroup.eq.mpr ⟨φ b a, (PushoutI.of_apply_eq_base φ b a).trans ha⟩
  exact ⟨congrArg Sum.inl (he false), congrArg Sum.inr (he true)⟩

end B0194.AmalgamatedProduct
