module

public import B0198.RamifiedCharacters.Arithmetic.InertiaCocycles
import all B0198.RamifiedCharacters.Arithmetic.InertiaCocycles
public import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.Tactic.Abel

public section

namespace B0198.RamifiedCharacters

open Multiplicative

variable {Q M : Type} [Group Q] [AddCommGroup M] [DistribMulAction Q M] {n : ℕ}

local notation "A" => Multiplicative M ⋊[multiplicativeAction Q M] Q

theorem affine_exponent (hq : ∀ z : Q, z ^ (2 ^ n : ℕ) = 1)
    (hm : ∀ z : M, (2 ^ n : ℕ) • z = 0) (z : A) : z ^ (2 ^ (n + n) : ℕ) = 1 := by
  let r : A →* Q := SemidirectProduct.rightHom
  let i : Multiplicative M →* A := SemidirectProduct.inl
  let u := z ^ (2 ^ n : ℕ)
  have e : r u = 1 := by rw [show r u = _ from map_pow r z (2 ^ n : ℕ), hq]
  have h : u = i u.left := SemidirectProduct.ext rfl e
  have hp : u.left ^ (2 ^ n : ℕ) = 1 := by
    apply toAdd.injective
    rw [toAdd_pow, hm, toAdd_one]
  rw [pow_add, pow_mul]
  change u ^ (2 ^ n : ℕ) = 1
  exact (congrArg (· ^ (2 ^ n : ℕ)) h).trans (by rw [← map_pow, hp, map_one])

theorem affine_hom {G : Type} [Group G] (ρ : G →* Q) (c : G → M)
    (hc : ∀ g h, c (g * h) = c g + ρ g • c h) :
    ∃ f : G →* A, ∀ g, f g = ⟨ofAdd (c g), ρ g⟩ := by
  have e : c 1 = 0 := by simpa using (hc 1 1).symm
  exact ⟨{ toFun := fun g => ⟨ofAdd (c g), ρ g⟩
           map_one' := SemidirectProduct.ext (congrArg ofAdd e) (map_one ρ)
           map_mul' := fun g h =>
             SemidirectProduct.ext (congrArg ofAdd (hc g h)) (map_mul ρ g h) }, fun _ => rfl⟩

theorem affine_mul (z w : A) :
    (z * w).left.toAdd = z.left.toAdd + z.right • w.left.toAdd := by
  rw [SemidirectProduct.mul_left, toAdd_mul]
  rfl

theorem affine_involution {x : Q} {a : M} (hx : x ^ 2 = 1) (ha : a + x • a = 0) :
    (⟨ofAdd a, x⟩ : A) ^ 2 = 1 := by
  rw [pow_two]
  exact SemidirectProduct.ext (congrArg ofAdd ha) ((pow_two x).symm.trans hx)

theorem affine_generators (x y : Q) (hx : x ^ 2 = 1) (hy : y ^ (2 ^ n : ℕ) = 1)
    (hxy : Commute x y) (hn : 0 < n) (hm : ∀ z : M, (2 ^ n : ℕ) • z = 0)
    (σ : M →+ M) (hs : Function.Involutive σ) (t : Bool)
    (ax : ∀ z : M, x • z = -σ z) (ay : ∀ z : M, y • z = if t then σ z else z)
    (a b : M) :
    let X : A := ⟨ofAdd (a + σ a), x⟩
    let Y : A := ⟨ofAdd (b - σ b), y⟩
    X ^ 2 = 1 ∧ Y ^ (2 ^ n : ℕ) = 1 ∧ Commute X Y := by
  intro X Y
  have e : x • (b - σ b) = b - σ b := by rw [ax, map_sub, hs b, neg_sub]
  have f : y • (a + σ a) = a + σ a := by
    cases t <;> simp [ay, hs a, add_comm]
  refine ⟨affine_involution hx ?_, ?_, SemidirectProduct.ext ?_ hxy.eq⟩
  · rw [ax, map_add, hs a]
    abel
  · have right : (Y ^ (2 ^ n : ℕ)).right = 1 :=
      (map_pow (SemidirectProduct.rightHom : A →* Q) Y _).trans hy
    refine SemidirectProduct.ext (toAdd.injective ?_) right
    cases t
    · have h (k : ℕ) : (Y ^ k).left.toAdd = k • (b - σ b) := by
        induction k with
        | zero => simp
        | succ k ih =>
          rw [pow_succ', affine_mul, ih]
          change (b - σ b) + y • (k • (b - σ b)) = _
          rw [ay, ite_eq_right (by decide), succ_nsmul, add_comm]
      rw [h, hm, SemidirectProduct.one_left, toAdd_one]
    · have h (k : ℕ) : (Y ^ (2 * k)).left.toAdd = 0 := by
        induction k with
        | zero => simp
        | succ k ih =>
          rw [Nat.mul_succ, Nat.add_comm, pow_add, affine_mul, ih, smul_zero, add_zero,
            pow_two, affine_mul]
          change (b - σ b) + y • (b - σ b) = 0
          simp [ay, hs b]
      obtain ⟨k, hk⟩ := dvd_pow_self (2 : ℕ) hn.ne'
      rw [hk, h, SemidirectProduct.one_left, toAdd_one]
  · apply toAdd.injective
    change (a + σ a) + x • (b - σ b) = (b - σ b) + y • (a + σ a)
    rw [e, f, add_comm]

end B0198.RamifiedCharacters
