module

public import B0194.Rank.AmalgamatedAlgebra
public import B0194.Rank.VirtualIndicability
public import Mathlib.GroupTheory.FreeGroup.NielsenSchreier

@[expose] public noncomputable section

namespace B0194

open SemidirectProduct

universe u

variable {H G : Type u} [Group H] [Group G]

theorem locallyIndicable_free (X : Type u) : LocallyIndicable (FreeGroup X) := by
  intro K hk hfg
  have hn : Nonempty (IsFreeGroup.Generators K) := by
    by_contra! h
    have he : MonoidHom.id K = (1 : K →* K) :=
      IsFreeGroup.ext_hom fun x => isEmptyElim x
    exact hk (eq_bot_iff.mpr fun x hx => congrArg Subtype.val
      (DFunLike.congr_fun he (⟨x, hx⟩ : K)))
  obtain ⟨x⟩ := hn
  have : Group.FG K := (Group.fg_iff_subgroup_fg K).mpr hfg
  let f := IsFreeGroup.lift fun _ : IsFreeGroup.Generators K => Multiplicative.ofAdd (1 : ℤ)
  exact exists_surjective_int_of_nontrivial f ⟨IsFreeGroup.of x, by
    rw [show f (IsFreeGroup.of x) = _ from IsFreeGroup.lift_of _ x]
    decide⟩

namespace GroupDouble

variable (i : H →* G)

def action : G →* MulAut (FreeGroup (G ⧸ i.range)) where
  toFun g :=
    { toFun := FreeGroup.map (g • ·)
      invFun := FreeGroup.map (g⁻¹ • ·)
      left_inv := fun x => by simp [FreeGroup.map.comp, Function.comp_def]
      right_inv := fun x => by simp [FreeGroup.map.comp, Function.comp_def]
      map_mul' := map_mul _ }
  map_one' := by
    apply MulEquiv.ext
    intro x
    change FreeGroup.map ((1 : G) • ·) x = x
    simp
  map_mul' g h := by
    apply MulEquiv.ext
    intro x
    change FreeGroup.map ((g * h) • ·) x = FreeGroup.map (g • ·) (FreeGroup.map (h • ·) x)
    simp [FreeGroup.map.comp, Function.comp_def, mul_smul]

abbrev Extension := FreeGroup (G ⧸ i.range) ⋊[action i] G

def letter (x : G) : FreeGroup (G ⧸ i.range) := FreeGroup.of (x : G ⧸ i.range)

theorem action_letter (g x : G) : action i g (letter i x) = letter i (g * x) := rfl

def conjugate : G →* Extension i where
  toFun x := ⟨letter i 1 * (letter i x)⁻¹, x⟩
  map_one' := SemidirectProduct.ext (mul_inv_cancel _) rfl
  map_mul' x y := by
    refine SemidirectProduct.ext ?_ rfl
    change letter i 1 * (letter i (x * y))⁻¹ = letter i 1 * (letter i x)⁻¹ *
      action i x (letter i 1 * (letter i y)⁻¹)
    rw [map_mul, map_inv, action_letter, action_letter, mul_one]
    simp [mul_assoc]

def branch (b : Bool) : G →* Extension i := if b then conjugate i else inr

theorem branch_agree (b : Bool) : (branch i b).comp i = inr.comp i := by
  apply MonoidHom.ext
  intro h
  cases b
  · rfl
  have he : (↑(i h) : G ⧸ i.range) = ↑(1 : G) := by
    symm
    apply QuotientGroup.eq.mpr
    rw [inv_one, one_mul]
    exact ⟨h, rfl⟩
  refine SemidirectProduct.ext ?_ rfl
  change letter i 1 * (letter i (i h))⁻¹ = 1
  simp [letter, he]

def inclusion : GroupDouble i →* Extension i :=
  Monoid.PushoutI.lift (φ := fun _ : Bool => i) (branch i) (inr.comp i) (branch_agree i)

theorem inclusion_apply (b : Bool) (x : G) : inclusion i (doubleMap i b x) = branch i b x :=
  Monoid.PushoutI.lift_of _ _ _ _

def fold : GroupDouble i →* G := rightHom.comp (inclusion i)

def difference : G ⧸ i.range → GroupDouble i :=
  Quotient.lift (fun x => doubleMap i false x * (doubleMap i true x)⁻¹) (by
    intro x y h
    obtain ⟨t, ht⟩ := QuotientGroup.leftRel_apply.mp h
    have hy : y = x * i t := by rw [ht, mul_inv_cancel_left]
    rw [hy, map_mul, map_mul, mul_inv_rev,
      show doubleMap i false (i t) = doubleMap i true (i t) from
        DFunLike.congr_fun (doubleMap_agree i) t]
    simp [mul_assoc])

def evaluate := FreeGroup.lift (difference i)

theorem evaluate_letter (x : G) :
    evaluate i (letter i x) = doubleMap i false x * (doubleMap i true x)⁻¹ :=
  FreeGroup.lift_apply_of

theorem evaluate_inclusion (y : GroupDouble i) (x : G) :
    evaluate i (action i x (inclusion i y).left) =
      doubleMap i false x * y * (doubleMap i false (x * fold i y))⁻¹ := by
  induction y using Monoid.PushoutI.induction_on generalizing x with
  | of b g =>
    change evaluate i (action i x (inclusion i (doubleMap i b g)).left) =
      _ * doubleMap i b g * (doubleMap i false (x * (inclusion i (doubleMap i b g)).right))⁻¹
    rw [inclusion_apply]
    cases b
    · change evaluate i (action i x 1) = _ * _ * (doubleMap i false (x * g))⁻¹
      simp
    · change evaluate i (action i x (letter i 1 * (letter i g)⁻¹)) =
        _ * _ * (doubleMap i false (x * g))⁻¹
      rw [map_mul, map_inv, action_letter, action_letter, mul_one, map_mul, map_inv,
        evaluate_letter, evaluate_letter, map_mul (doubleMap i true)]
      group
  | base h =>
    rw [← Monoid.PushoutI.of_apply_eq_base _ false]
    change evaluate i (action i x (inclusion i (doubleMap i false (i h))).left) =
      _ * doubleMap i false (i h) *
        (doubleMap i false (x * (inclusion i (doubleMap i false (i h))).right))⁻¹
    rw [inclusion_apply]
    change evaluate i (action i x 1) = _ * _ * (doubleMap i false (x * i h))⁻¹
    simp
  | mul y z hy hz =>
    rw [map_mul (inclusion i), SemidirectProduct.mul_left, map_mul, map_mul, hy]
    change _ * evaluate i (action i x (action i (fold i y) (inclusion i z).left)) = _
    rw [← MulAut.mul_apply, ← map_mul, hz, map_mul (fold i), ← mul_assoc x]
    group

def kernelMap : (fold i).ker →* FreeGroup (G ⧸ i.range) where
  toFun x := (inclusion i x).left
  map_one' := by simp
  map_mul' x y := by
    change (inclusion i (x.val * y.val)).left = _
    rw [map_mul, SemidirectProduct.mul_left, show (inclusion i x.val).right = 1 from x.property,
      map_one]
    rfl

theorem locallyIndicable_kernel : LocallyIndicable (fold i).ker := by
  have he (x : (fold i).ker) : evaluate i (kernelMap i x) = x.val := by
    have h := evaluate_inclusion i x.val 1
    rw [show fold i x.val = 1 from x.property] at h
    simpa [kernelMap] using h
  exact locallyIndicable_of_injective (kernelMap i) (fun x y h => Subtype.ext
    ((he x).symm.trans ((congrArg (evaluate i) h).trans (he y)))) (locallyIndicable_free _)

end GroupDouble

end B0194
