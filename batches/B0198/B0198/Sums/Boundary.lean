module

public import B0198.Sums.Colours
public import B0198.Sums.Collisions
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

public section

namespace B0198.Sums

open Filter Topology Finset
open scoped BigOperators ComplexConjugate

open Classical

variable {l : List Axis} {A B C E : Type}

lemma corners_iff {P Q : Points l → Prop} (x y : Points l) :
    corners l (fun z => P z ∧ Q z) x y ↔ corners l P x y ∧ corners l Q x y := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    obtain ⟨a, x⟩ := x
    obtain ⟨b, y⟩ := y
    simp only [corners, ih]
    tauto

lemma faces_of_corners {P : Points l → Prop} {x y : Points l} (h : corners l P x y) :
    faces l P x y := by
  induction l with
  | nil => trivial
  | cons i l ih =>
    obtain ⟨a, x⟩ := x
    obtain ⟨b, y⟩ := y
    rw [corners] at h
    exact ⟨ih h.1, h.2⟩

lemma corners_of_nonzero {P : Points l → Prop} {f : Points l → ℂ}
    (hf : ∀ x, ¬ P x → f x = 0) {x y : Points l} (h : difference l f x y ≠ 0) :
    corners l P x y := by
  induction l with
  | nil => exact by_contra fun hp => h (hf x hp)
  | cons i l ih =>
    obtain ⟨a, x⟩ := x
    obtain ⟨b, y⟩ := y
    rw [difference] at h
    rw [corners]
    constructor
    · exact ih (fun z hp => by simp [hf (join a z) hp]) h
    · exact ih (fun z hp => by simp [hf (join b z) hp]) h

lemma boundary_of_nonzero {P : Points l → A → B → Prop} {D : Points l → A → B → ℂ}
    (hD : ∀ x a b, ¬ P x a b → D x a b = 0) {x y : Points l} {a r : A} {b s : B}
    (h : box (derivative l D x y) a r b s ≠ 0) : boundary l P x y a r b s := by
  have hc : ∀ i j, derivative l D x y i j ≠ 0 → corners l (fun z => P z i j) x y :=
    fun i j => corners_of_nonzero (fun z => hD z i j)
  unfold boundary
  rw [corners_iff, corners_iff]
  refine ⟨faces_of_corners (hc a b ?_), hc r b ?_, hc a s ?_, hc r s ?_⟩ <;>
    intro he <;> apply h <;> simp [box, he]

lemma face_factors (P : Points l → A → B → Prop) (y : Points l)
    (u : Points l → A → ℂ) (v : Points l → B → ℂ)
    (hu : ∀ x a, ‖u x a‖ ≤ 1) (hv : ∀ x b, ‖v x b‖ ≤ 1) :
    factors l (fun x a b => if faces l (fun z => P z a b) x y then u x a * v x b else 0) := by
  induction l with
  | nil => exact ⟨u (), v (), hu (), hv (), fun a b => by simp [faces]⟩
  | cons i l ih =>
    obtain ⟨r, y⟩ := y
    refine ⟨fun x a b => if corners l (fun z => P (join r z) a b) x y then 1 else 0,
      fun t x a b => if faces l (fun z => P (join t z) a b) x y then
        u (join t x) a * v (join t x) b else 0, ?_, ?_, ?_⟩
    · intros
      dsimp only
      split <;> simp
    · intro t
      exact ih (fun z => P (join t z)) y (fun z => u (join t z))
        (fun z => v (join t z)) (fun z => hu _) (fun z => hv _)
    · intro t x a b
      simp only [join, faces]
      by_cases h : corners l (fun z => P (r, z) a b) x y <;> simp [h]
      rfl

@[expose] noncomputable def weight (P : Points l → A → B → Prop) (y : Points l) (r : A) (s : B)
    (c : Points l → A → C) (d : Points l → B → E)
    (u : Points l → A → ℂ) (v : Points l → B → ℂ) (x : Points l) (a : A) (b : B) : ℂ :=
  if apart l x y ∧ a ≠ r ∧ b ≠ s ∧ c x a = c x r ∧ d x b = d x s ∧
    boundary l P x y a r b s then u x a * v x b else 0

lemma weight_factors (P : Points l → A → B → Prop) (y : Points l) (r : A) (s : B)
    (c : Points l → A → C) (d : Points l → B → E)
    (u : Points l → A → ℂ) (v : Points l → B → ℂ)
    (hu : ∀ x a, ‖u x a‖ ≤ 1) (hv : ∀ x b, ‖v x b‖ ≤ 1) :
    factors l (weight P y r s c d u v) := by
  let U := fun x a => if apart l x y ∧ a ≠ r ∧ c x a = c x r ∧
    corners l (fun z => P z a s ∧ P z r s) x y then u x a else 0
  let V := fun x b => if b ≠ s ∧ d x b = d x s ∧
    corners l (fun z => P z r b) x y then v x b else 0
  have hu' : ∀ x a, ‖U x a‖ ≤ 1 := by
    intro x a
    unfold U
    split
    · exact hu x a
    · simp
  have hv' : ∀ x b, ‖V x b‖ ≤ 1 := by
    intro x b
    unfold V
    split
    · exact hv x b
    · simp
  refine (congrArg (factors l) ?_).mp (face_factors P y U V hu' hv')
  funext x a b
  simp only [weight, boundary, U, V, corners_iff, ite_mul, mul_ite, mul_zero, zero_mul]
  split_ifs <;> tauto

end B0198.Sums
