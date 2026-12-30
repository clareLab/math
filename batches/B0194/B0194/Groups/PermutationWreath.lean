module

public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.SetTheory.Cardinal.Finite

@[expose] public noncomputable section

namespace B0194

open SemidirectProduct

namespace PermutationWreath

variable {Q A B : Type*} [Group Q] [Group A] [Group B]

def shift (S : Subgroup Q) (A : Type*) [Group A] : Q →* MulAut ((Q ⧸ S) → A) where
  toFun g :=
    { toFun := fun f x => f (g⁻¹ • x)
      invFun := fun f x => f (g • x)
      left_inv := fun f => funext fun x => by simp
      right_inv := fun f => funext fun x => by simp
      map_mul' := fun _ _ => rfl }
  map_one' := by
    ext f x
    change f ((1 : Q)⁻¹ • x) = f x
    simp
  map_mul' g h := by
    ext f x
    change f ((g * h)⁻¹ • x) = f (h⁻¹ • g⁻¹ • x)
    rw [mul_inv_rev, mul_smul]

abbrev Wreath (S : Subgroup Q) (A : Type*) [Group A] := ((Q ⧸ S) → A) ⋊[shift S A] Q

variable (S : Subgroup Q)

theorem finite [Finite Q] [Finite A] : Finite (Wreath S A) :=
  Finite.of_injective _ (SemidirectProduct.equivProd (φ := shift S A)).injective

theorem card_power [Finite Q] {p : ℕ} (hQ : ∃ n : ℕ, Nat.card Q = p ^ n)
    (hA : ∃ n : ℕ, Nat.card A = p ^ n) : ∃ n : ℕ, Nat.card (Wreath S A) = p ^ n := by
  obtain ⟨m, hm⟩ := hQ
  obtain ⟨n, hn⟩ := hA
  refine ⟨n * Nat.card (Q ⧸ S) + m, ?_⟩
  rw [SemidirectProduct.card, Nat.card_fun, hm, hn, pow_add, pow_mul]

def map (e : A →* B) : Wreath S A →* Wreath S B where
  toFun w := ⟨fun x => e (w.left x), w.right⟩
  map_one' := SemidirectProduct.ext (funext fun _ => map_one e) rfl
  map_mul' _ _ := SemidirectProduct.ext (funext fun _ => map_mul e _ _) rfl

theorem map_surjective (e : A →* B) (he : Function.Surjective e) :
    Function.Surjective (map S e) := by
  intro w
  choose a ha using fun x => he (w.left x)
  exact ⟨⟨a, w.right⟩, SemidirectProduct.ext (funext ha) rfl⟩

abbrev origin : Q ⧸ S := QuotientGroup.mk (1 : Q)

theorem smul_origin {g : Q} (hg : g ∈ S) : g • origin S = origin S := by
  change (↑(g * 1) : Q ⧸ S) = ↑(1 : Q)
  rw [mul_one, eq_comm, QuotientGroup.eq, inv_one, one_mul]
  exact hg

open scoped Classical in
def representative (x : Q ⧸ S) : Q :=
  if x = origin S then 1 else x.out

theorem representative_origin : representative S (origin S) = 1 := ite_eq_left rfl

theorem representative_spec (x : Q ⧸ S) : (↑(representative S x) : Q ⧸ S) = x := by
  by_cases hx : x = origin S
  · rw [hx, representative_origin]
  rw [representative, ite_eq_right hx, QuotientGroup.out_eq']

def cocycle (g : Q) (x : Q ⧸ S) : S :=
  ⟨(representative S x)⁻¹ * (g * representative S (g⁻¹ • x)), by
    rw [← QuotientGroup.eq, representative_spec]
    change x = g • (↑(representative S (g⁻¹ • x)) : Q ⧸ S)
    rw [representative_spec, smul_inv_smul]⟩

theorem cocycle_mul (g h : Q) (x : Q ⧸ S) :
    cocycle S (g * h) x = cocycle S g x * cocycle S h (g⁻¹ • x) := by
  apply Subtype.ext
  simp only [cocycle, Subgroup.coe_mul, mul_inv_rev, mul_smul, mul_assoc,
    mul_inv_cancel_left]

theorem cocycle_origin (g : S) : cocycle S g.val (origin S) = g := by
  apply Subtype.ext
  simp only [cocycle, smul_origin S (S.inv_mem g.property), representative_origin,
    inv_one, mul_one, one_mul]

def induced (f : S →* B) : Q →* Wreath S B where
  toFun g := ⟨fun x => f (cocycle S g x), g⟩
  map_one' := by
    refine SemidirectProduct.ext (funext fun x => ?_) rfl
    have h : cocycle S 1 x = 1 := by
      apply Subtype.ext
      simp [cocycle]
    exact (congrArg f h).trans (map_one f)
  map_mul' g h := by
    refine SemidirectProduct.ext (funext fun x => ?_) rfl
    exact (congrArg f (cocycle_mul S g h x)).trans (map_mul f _ _)

end PermutationWreath

end B0194
