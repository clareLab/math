module

public import B0198.RamifiedCharacters.Algebra.TameLifts
import Mathlib.Tactic.Abel

public section

namespace B0198.RamifiedCharacters

open Multiplicative

variable {G A : Type} [Group G] [AddCommGroup A] (w : G → G → A)
  (hw : ∀ g h k, w g h + w (g * h) k = w h k + w g (h * k))

include hw in
theorem factor_one_left (g : G) : w 1 g = w 1 1 := by
  have h := hw 1 1 g
  rw [one_mul, one_mul] at h
  exact (add_right_cancel h).symm

include hw in
theorem factor_one_right (g : G) : w g 1 = w 1 1 := by
  have h := hw g 1 1
  rw [mul_one, mul_one] at h
  exact add_right_cancel h

@[expose, instance_reducible]
def factorGroup (h : ∀ g h k, w g h + w (g * h) k = w h k + w g (h * k)) :
    Group (A × G) where
  mul x y := (x.1 + y.1 + w x.2 y.2, x.2 * y.2)
  one := (-w 1 1, 1)
  inv x := (-w 1 1 - x.1 - w x.2⁻¹ x.2, x.2⁻¹)
  one_mul := by
    rintro ⟨a, g⟩
    exact Prod.ext (show -w 1 1 + a + w 1 g = a by rw [factor_one_left w h g]; abel) (one_mul g)
  mul_one := by
    rintro ⟨a, g⟩
    exact Prod.ext (show a + -w 1 1 + w g 1 = a by rw [factor_one_right w h g]; abel) (mul_one g)
  inv_mul_cancel := by
    rintro ⟨a, g⟩
    exact Prod.ext (show -w 1 1 - a - w g⁻¹ g + a + w g⁻¹ g = -w 1 1 by abel)
      (inv_mul_cancel g)
  mul_assoc := by
    rintro ⟨a, g⟩ ⟨b, i⟩ ⟨c, j⟩
    apply Prod.ext _ (mul_assoc g i j)
    change a + b + w g i + c + w (g * i) j = a + (b + c + w i j) + w g (i * j)
    rw [add_right_comm (a + b + w g i) c, add_assoc (a + b) (w g i), h]
    abel

theorem factor_error (φ τ : G) (q : ℕ) (rel : φ * τ = τ ^ (q + 1) * φ)
    (ann : ∀ a : A, q • a = 0) (y : A × G) (hy : y.2 = φ) :
    letI := factorGroup w hw
    let x : A × G := (0, τ)
    y * x = (tameError φ τ q w - w 1 1, (1 : G)) * (x ^ (q + 1) * y) := by
  let _ := factorGroup w hw
  let π : A × G →* G :=
    { toFun := Prod.snd
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  let κ : Multiplicative A →* A × G :=
    { toFun := fun a => (toAdd a - w 1 1, 1)
      map_one' := by change ((0 : A) - w 1 1, (1 : G)) = (-w 1 1, 1); rw [zero_sub]
      map_mul' := by
        intro a b
        apply Prod.ext _ (one_mul (1 : G)).symm
        change toAdd (a * b) - w 1 1 = toAdd a - w 1 1 + (toAdd b - w 1 1) + w 1 1
        rw [toAdd_mul]
        abel }
  have inj : Function.Injective κ := by
    intro a b e
    exact toAdd.injective (sub_left_inj.mp (congrArg Prod.fst e))
  have ker (x : A × G) (hx : π x = 1) : ∃ a, x = κ a := by
    refine ⟨ofAdd (x.1 + w 1 1), Prod.ext ?_ hx⟩
    exact (add_sub_cancel_right x.1 _).symm
  have central (r) (x : A × G) : κ r * x = x * κ r := by
    apply Prod.ext _ ((one_mul x.2).trans (mul_one x.2).symm)
    change toAdd r - w 1 1 + x.1 + w 1 x.2 = x.1 + (toAdd r - w 1 1) + w x.2 1
    rw [factor_one_left w hw x.2, factor_one_right w hw x.2, add_comm _ x.1]
  let s (g : G) : A × G := (0, g)
  have fac (g h : G) : s g * s h = κ (ofAdd (w g h)) * s (g * h) := by
    apply Prod.ext _ (one_mul (g * h)).symm
    change 0 + 0 + w g h = w g h - w 1 1 + 0 + w 1 (g * h)
    rw [factor_one_left w hw (g * h)]
    abel
  have e := tame_lifts π κ s w inj (fun _ => rfl) ker central (fun _ => rfl)
    fac φ τ q rel ann (s τ) y rfl hy
  rw [mul_inv_eq_iff_eq_mul, mul_inv_eq_iff_eq_mul, mul_assoc (κ _)] at e
  exact e

end B0198.RamifiedCharacters
