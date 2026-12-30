module

public import B0192.Tree.TwoSyllables

@[expose] public section

namespace B0192

open Monoid.Coprod

universe u

variable {G : Type u} [Group G] {z : G}

theorem exists_cyclic_coordinate (hz : Function.Injective (zpowersHom G z)) :
    ∃ k : G → ℤ, ∀ g n, k (g * z ^ (n : ℤ)) = k g + n := by
  let L := Subgroup.zpowers z
  let r (g : G) := (↑g : G ⧸ L).out
  have he (g : G) : ∃ n : ℤ, g = r g * z ^ n := by
    obtain ⟨y, hy⟩ := QuotientGroup.mk_out_eq_mul (s := L) g
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp y.2
    exact ⟨-n, by rw [zpow_neg, hn, show r g = g * y.val from hy, mul_inv_cancel_right]⟩
  choose k hk using he
  refine ⟨k, fun g n => ?_⟩
  have hr : r (g * z ^ n) = r g := by
    unfold r
    rw [QuotientGroup.mk_mul_of_mem g (show z ^ n ∈ L from Subgroup.zpow_mem_zpowers _ _)]
  have hh := hk (g * z ^ n)
  rw [hr] at hh
  apply Multiplicative.ofAdd.injective
  apply hz
  change z ^ k (g * z ^ n) = z ^ (k g + n)
  apply mul_left_cancel (a := r g)
  rw [← hh, zpow_add, ← mul_assoc, ← hk g]

theorem exists_cyclic_difference (k : G → ℤ) (hk : ∀ g n, k (g * z ^ (n : ℤ)) = k g + n)
    {F : Type*} [Group F] (f : G → F) :
    ∃ c : G → F, (∀ g, k g = 0 → c g = 1) ∧ ∀ g, c (g * z) = f g * c g := by
  let T : Equiv.Perm (G × F) :=
    { toFun := fun y => (y.1 * z, f y.1 * y.2)
      invFun := fun y => (y.1 * z⁻¹, (f (y.1 * z⁻¹))⁻¹ * y.2)
      left_inv := fun y => by simp
      right_inv := fun y => by simp }
  have ht (x : G × F) (n : ℤ) : ((T ^ n) x).1 = x.1 * z ^ n := by
    induction n with
    | zero => simp
    | succ i ih =>
      rw [add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply]
      change _ * z = _
      rw [ih, mul_assoc, add_comm, zpow_add, zpow_one]
    | pred i ih =>
      rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg, zpow_one, Equiv.Perm.mul_apply]
      change _ * z⁻¹ = _
      rw [ih, mul_assoc, add_comm, zpow_add, zpow_neg z 1, zpow_one]
  let r (g : G) := g * z ^ (-k g)
  let t (g : G) := (T ^ k g) (r g, 1)
  have he (g) : (t g).1 = g := by
    unfold t
    rw [ht]
    simp [r]
  refine ⟨fun g => (t g).2, fun g h => by simp [t, h], fun g => ?_⟩
  have h : k (g * z) = k g + 1 := by simpa using hk g 1
  have hr : r (g * z) = r g := by
    unfold r
    rw [h, neg_add_rev, zpow_add, zpow_neg, zpow_one, ← mul_assoc, mul_inv_cancel_right]
  have hs : t (g * z) = T (t g) := by
    unfold t
    rw [hr, h, add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply]
  change (t (g * z)).2 = _
  rw [hs]
  exact congrArg (fun y => f y * (t g).2) (he g)

end B0192
