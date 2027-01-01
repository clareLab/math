module

public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.Data.Int.Basic
public import Mathlib.Tactic.Linarith

@[expose] public noncomputable section

namespace B0194

open scoped Classical
open SemidirectProduct

universe u

namespace SemidirectExtension

variable {G : Type u} [Group G]

def shift (G : Type u) [Group G] : G →* MulAut (G → Multiplicative ℤ) where
  toFun g :=
    { toFun := fun f k => f (g⁻¹ * k)
      invFun := fun f k => f (g * k)
      left_inv := fun f => funext fun k => by simp
      right_inv := fun f => funext fun k => by simp
      map_mul' := fun _ _ => rfl }
  map_one' := by
    ext f k
    change f ((1 : G)⁻¹ * k) = f k
    simp
  map_mul' g h := by
    ext f k
    change f ((g * h)⁻¹ * k) = f (h⁻¹ * (g⁻¹ * k))
    rw [mul_inv_rev, mul_assoc]

abbrev Extension (G : Type u) [Group G] := (G → Multiplicative ℤ) ⋊[shift G] G

def affine (n : ℤ) (b : G → ℤ) : Extension G →* Extension G where
  toFun x := ⟨fun k => Multiplicative.ofAdd
    (n * (x.left k).toAdd + b k - b (x.right⁻¹ * k)), x.right⟩
  map_one' := by
    refine SemidirectProduct.ext (funext fun k => ?_) rfl
    apply Multiplicative.toAdd.injective
    change n * 0 + b k - b ((1 : G)⁻¹ * k) = 0
    simp
  map_mul' x y := by
    refine SemidirectProduct.ext (funext fun k => ?_) rfl
    apply Multiplicative.toAdd.injective
    change n * ((x.left k).toAdd + (y.left (x.right⁻¹ * k)).toAdd) + b k -
      b ((x.right * y.right)⁻¹ * k) =
        n * (x.left k).toAdd + b k - b (x.right⁻¹ * k) +
        (n * (y.left (x.right⁻¹ * k)).toAdd + b (x.right⁻¹ * k) -
          b (y.right⁻¹ * (x.right⁻¹ * k)))
    rw [mul_inv_rev, mul_assoc, mul_add]
    linarith

theorem affine_injective {n : ℤ} (hn : n ≠ 0) (b : G → ℤ) :
    Function.Injective (affine n b) := by
  intro x y he
  have hr := congrArg SemidirectProduct.right he
  change x.right = y.right at hr
  refine SemidirectProduct.ext (funext fun k => ?_) hr
  have h := congrArg (fun z : Extension G => (z.left k).toAdd) he
  change n * (x.left k).toAdd + b k - b (x.right⁻¹ * k) =
    n * (y.left k).toAdd + b k - b (y.right⁻¹ * k) at h
  rw [hr] at h
  exact Multiplicative.toAdd.injective (mul_left_cancel₀ hn
    (add_right_cancel (sub_left_inj.mp h)))

theorem affine_inr (n : ℤ) (b : G → ℤ) {g : G} (h : ∀ k, b (g⁻¹ * k) = b k) :
    affine n b (inr g) = inr g := by
  refine SemidirectProduct.ext (funext fun k => ?_) rfl
  apply Multiplicative.toAdd.injective
  change n * 0 + b k - b (g⁻¹ * k) = 0
  rw [h, mul_zero, zero_add, sub_self]

theorem exists_endomorphism (J : Subgroup G) (x : Extension G)
    (hx : x.left ≠ 1 ∨ x.right ∉ J) :
    ∃ ψ : Extension G →* Extension G, Function.Injective ψ ∧
      (∀ g ∈ J, ψ (inr g) = inr g) ∧ (∀ y, (ψ y).right = y.right) ∧ x ∉ ψ.range := by
  by_cases h : x.left = 1
  · have hg := hx.resolve_left (not_not.mpr h)
    let b : G → ℤ := fun k => if k ∈ J then 1 else 0
    refine ⟨affine 2 b, affine_injective (by decide) b, fun g hg' =>
      affine_inr _ _ fun k => ?_, fun _ => rfl, ?_⟩
    · simp only [b, J.mul_mem_cancel_left (J.inv_mem hg')]
    · rintro ⟨y, hy⟩
      have hr := congrArg SemidirectProduct.right hy
      change y.right = x.right at hr
      have he := congrArg (fun z : Extension G => (z.left 1).toAdd) hy
      change 2 * (y.left 1).toAdd + b 1 - b (y.right⁻¹ * 1) = (x.left 1).toAdd at he
      rw [hr, h, mul_one, show b 1 = 1 from ite_eq_left J.one_mem,
        show b x.right⁻¹ = 0 from ite_eq_right (mt J.inv_mem_iff.mp hg)] at he
      change 2 * (y.left 1).toAdd + 1 - 0 = 0 at he
      omega
  · obtain ⟨k, hk⟩ := Function.ne_iff.mp h
    let a := (x.left k).toAdd
    have ha : a ≠ 0 := fun he => hk (Multiplicative.toAdd.injective he)
    let n := a.natAbs + 1
    refine ⟨affine n (fun _ => 0), affine_injective (by unfold n; omega) _,
      fun _ _ => affine_inr _ _ fun _ => rfl, fun _ => rfl, ?_⟩
    rintro ⟨y, hy⟩
    have he := congrArg (fun z : Extension G => (z.left k).toAdd) hy
    change (n : ℤ) * (y.left k).toAdd + 0 - 0 = a at he
    rw [add_zero, sub_zero] at he
    have hn : (n : ℤ) ∣ a := ⟨_, he.symm⟩
    have := Nat.le_of_dvd (Int.natAbs_pos.mpr ha) (Int.natCast_dvd.mp hn)
    unfold n at this
    omega

end SemidirectExtension

end B0194
