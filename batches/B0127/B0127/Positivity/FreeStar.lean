module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.Star.Free
public import Mathlib.Algebra.Star.StarAlgHom
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

namespace B0127

open MonoidAlgebra

abbrev FreeStarAlgebra (W : Type) : Type := MonoidAlgebra ℂ (FreeMonoid W)

namespace FreeStarAlgebra

variable {W : Type}

noncomputable instance : Star (FreeStarAlgebra W) where
  star x := x.coeff.sum fun w c => single (star w) (star c)

theorem star_def (x : FreeStarAlgebra W) :
    star x = x.coeff.sum fun w c => single (star w) (star c) := rfl

theorem star_add' (x y : FreeStarAlgebra W) : star (x + y) = star x + star y := by
  simp only [star_def, coeff_add]
  exact Finsupp.sum_add_index' (fun _ => by simp) fun _ _ _ => by rw [star_add, single_add]

theorem star_zero' : star (0 : FreeStarAlgebra W) = 0 := by
  simp [star_def]

theorem star_single (w : FreeMonoid W) (c : ℂ) :
    star (single w c : FreeStarAlgebra W) = single (star w) (star c) := by
  rw [star_def, coeff_single, Finsupp.sum_single_index (by simp)]

theorem star_star' (x : FreeStarAlgebra W) : star (star x) = x := by
  induction x using induction_linear with
  | zero => rw [star_zero', star_zero']
  | add x y hx hy => rw [star_add', star_add', hx, hy]
  | single w c => rw [star_single, star_single, star_star, star_star]

theorem star_mul' (x y : FreeStarAlgebra W) : star (x * y) = star y * star x := by
  induction x using induction_linear with
  | zero => rw [zero_mul, star_zero', mul_zero]
  | add x x' hx hx' => rw [add_mul, star_add', hx, hx', star_add', mul_add]
  | single w c =>
    induction y using induction_linear with
    | zero => rw [mul_zero, star_zero', zero_mul]
    | add y y' hy hy' => rw [mul_add, star_add', hy, hy', star_add', add_mul]
    | single v d =>
      rw [single_mul_single, star_single, star_single, star_single, single_mul_single, star_mul,
        star_mul]

noncomputable instance : StarRing (FreeStarAlgebra W) where
  star_involutive := star_star'
  star_mul := star_mul'
  star_add := star_add'

instance : StarModule ℂ (FreeStarAlgebra W) where
  star_smul c x := by
    induction x using induction_linear with
    | zero => rw [smul_zero, star_zero, smul_zero]
    | add x y hx hy => rw [smul_add, star_add, hx, hy, star_add, smul_add]
    | single w d =>
      rw [smul_single', star_single, star_single, smul_single', _root_.star_mul', mul_comm]

noncomputable def word (s : List W) : FreeStarAlgebra W := single (FreeMonoid.ofList s) 1

noncomputable def gen (w : W) : FreeStarAlgebra W := word [w]

theorem star_word (s : List W) : star (word s) = word s.reverse := by
  rw [word, word, star_single, star_one]
  rfl

theorem star_gen (w : W) : star (gen w) = gen w := star_word [w]

theorem word_nil : word ([] : List W) = 1 := rfl

theorem word_append (s s' : List W) : word (s ++ s') = word s * word s' := by
  rw [word, word, word, single_mul_single, one_mul, FreeMonoid.ofList_append]

theorem word_cons (w : W) (s : List W) : word (w :: s) = gen w * word s := by
  rw [show w :: s = [w] ++ s from rfl, word_append]
  rfl

theorem single_eq_smul_word (s : List W) (c : ℂ) :
    (single (FreeMonoid.ofList s) c : FreeStarAlgebra W) = c • word s := by
  rw [word, smul_single', mul_one]

section Lift

variable {𝒜 : Type*} [Ring 𝒜] [StarRing 𝒜] [Algebra ℂ 𝒜] [StarModule ℂ 𝒜]

omit [Algebra ℂ 𝒜] [StarModule ℂ 𝒜] in
theorem freeMonoidLift_star (p : W → 𝒜) (hp : ∀ w, star (p w) = p w) (m : FreeMonoid W) :
    FreeMonoid.lift p (star m) = star (FreeMonoid.lift p m) := by
  induction m using FreeMonoid.inductionOn with
  | one => simp
  | of w => rw [FreeMonoid.star_of, FreeMonoid.lift_eval_of, hp]
  | mul x y hx hy => rw [star_mul, map_mul, hx, hy, map_mul, star_mul]

noncomputable def lift (p : W → 𝒜) (hp : ∀ w, star (p w) = p w) :
    FreeStarAlgebra W →⋆ₐ[ℂ] 𝒜 where
  toAlgHom := MonoidAlgebra.lift ℂ 𝒜 (FreeMonoid W) (FreeMonoid.lift p)
  map_star' x := by
    change MonoidAlgebra.lift ℂ 𝒜 (FreeMonoid W) (FreeMonoid.lift p) (star x) =
      star (MonoidAlgebra.lift ℂ 𝒜 (FreeMonoid W) (FreeMonoid.lift p) x)
    induction x using induction_linear with
    | zero => rw [star_zero, map_zero, star_zero]
    | add x y hx hy => rw [star_add, map_add, hx, hy, map_add, star_add]
    | single w c =>
      rw [star_single, MonoidAlgebra.lift_single, MonoidAlgebra.lift_single, star_smul,
        freeMonoidLift_star p hp]

theorem lift_word (p : W → 𝒜) (hp : ∀ w, star (p w) = p w) (s : List W) :
    lift p hp (word s) = (s.map p).prod := by
  show MonoidAlgebra.lift ℂ 𝒜 (FreeMonoid W) (FreeMonoid.lift p) (word s) = _
  rw [word, MonoidAlgebra.lift_single, one_smul, FreeMonoid.lift_ofList]

theorem lift_gen (p : W → 𝒜) (hp : ∀ w, star (p w) = p w) (w : W) :
    lift p hp (gen w) = p w := by
  rw [gen, lift_word, List.map_singleton, List.prod_singleton]

end Lift

theorem induction_word {motive : FreeStarAlgebra W → Prop} (x : FreeStarAlgebra W)
    (zero : motive 0) (add : ∀ x y, motive x → motive y → motive (x + y))
    (smul_word : ∀ (c : ℂ) s, motive (c • word s)) : motive x := by
  induction x using induction_linear with
  | zero => exact zero
  | add x y hx hy => exact add x y hx hy
  | single m c =>
    rw [← FreeMonoid.ofList_toList m, single_eq_smul_word]
    exact smul_word c _

theorem starAlgHom_ext {𝒜 : Type*} [Ring 𝒜] [StarRing 𝒜] [Algebra ℂ 𝒜]
    {f g : FreeStarAlgebra W →⋆ₐ[ℂ] 𝒜} (h : ∀ w, f (gen w) = g (gen w)) : f = g := by
  have hw : ∀ s : List W, f (word s) = g (word s) := by
    intro s
    induction s with
    | nil => rw [word_nil, map_one, map_one]
    | cons w s ih => rw [word_cons, map_mul, map_mul, h, ih]
  ext x
  induction x using induction_word with
  | zero => rw [map_zero, map_zero]
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | smul_word c s => rw [map_smul, map_smul, hw]

theorem map_word {𝒜 : Type*} [Ring 𝒜] [StarRing 𝒜] [Algebra ℂ 𝒜]
    (f : FreeStarAlgebra W →⋆ₐ[ℂ] 𝒜) (s : List W) :
    f (word s) = (s.map fun w => f (gen w)).prod := by
  induction s with
  | nil => rw [word_nil, map_one, List.map_nil, List.prod_nil]
  | cons w s ih => rw [word_cons, map_mul, ih, List.map_cons, List.prod_cons]

end FreeStarAlgebra

end B0127
