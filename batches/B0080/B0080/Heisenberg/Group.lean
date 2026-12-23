module

public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Algebra.CharP.Two
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Matrix.Basis
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

@[expose] public section

namespace B0080

open Matrix

theorem zmod_two_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a
  decide

theorem vector_add_self {n : Type*} (u : n → ZMod 2) : u + u = 0 := by
  funext i
  exact CharTwo.add_self_eq_zero (u i)

theorem vector_add_add_self {n : Type*} (u v : n → ZMod 2) : u + v + v = u := by
  rw [add_assoc, vector_add_self, add_zero]

@[ext]
structure HeisenbergGroup (n : Type*) where
  phase : ZMod 2
  x : n → ZMod 2
  z : n → ZMod 2

namespace HeisenbergGroup

variable {n : Type*}

def equivProd : HeisenbergGroup n ≃ ZMod 2 × (n → ZMod 2) × (n → ZMod 2) where
  toFun a := (a.phase, a.x, a.z)
  invFun t := ⟨t.1, t.2.1, t.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable [Fintype n]

instance : Mul (HeisenbergGroup n) :=
  ⟨fun a b => ⟨a.phase + b.phase + a.z ⬝ᵥ b.x, a.x + b.x, a.z + b.z⟩⟩

instance : One (HeisenbergGroup n) :=
  ⟨⟨0, 0, 0⟩⟩

instance : Inv (HeisenbergGroup n) :=
  ⟨fun a => ⟨a.phase + a.z ⬝ᵥ a.x, a.x, a.z⟩⟩

@[simp] theorem mul_phase (a b : HeisenbergGroup n) :
    (a * b).phase = a.phase + b.phase + a.z ⬝ᵥ b.x := rfl

@[simp] theorem mul_x (a b : HeisenbergGroup n) : (a * b).x = a.x + b.x := rfl

@[simp] theorem mul_z (a b : HeisenbergGroup n) : (a * b).z = a.z + b.z := rfl

omit [Fintype n] in
@[simp] theorem one_phase : (1 : HeisenbergGroup n).phase = 0 := rfl

omit [Fintype n] in
@[simp] theorem one_x : (1 : HeisenbergGroup n).x = 0 := rfl

omit [Fintype n] in
@[simp] theorem one_z : (1 : HeisenbergGroup n).z = 0 := rfl

@[simp] theorem inv_phase (a : HeisenbergGroup n) : a⁻¹.phase = a.phase + a.z ⬝ᵥ a.x := rfl

@[simp] theorem inv_x (a : HeisenbergGroup n) : a⁻¹.x = a.x := rfl

@[simp] theorem inv_z (a : HeisenbergGroup n) : a⁻¹.z = a.z := rfl

instance : Group (HeisenbergGroup n) where
  mul := (· * ·)
  one := 1
  inv := (·⁻¹)
  mul_assoc a b c := by
    ext
    · simp only [mul_phase, mul_x, mul_z, add_dotProduct, dotProduct_add]
      ring
    · simp only [mul_x, Pi.add_apply, add_assoc]
    · simp only [mul_z, Pi.add_apply, add_assoc]
  one_mul a := by
    ext <;> simp
  mul_one a := by
    ext <;> simp
  inv_mul_cancel a := by
    ext
    · simp only [mul_phase, inv_phase, inv_z, one_phase]
      linear_combination CharTwo.add_self_eq_zero (a.phase + a.z ⬝ᵥ a.x)
    · simp only [mul_x, inv_x, one_x, Pi.add_apply, Pi.zero_apply, CharTwo.add_self_eq_zero]
    · simp only [mul_z, inv_z, one_z, Pi.add_apply, Pi.zero_apply, CharTwo.add_self_eq_zero]

variable [DecidableEq n]

instance : Fintype (HeisenbergGroup n) :=
  Fintype.ofEquiv _ equivProd.symm

instance : DecidableEq (HeisenbergGroup n) :=
  equivProd.decidableEq

theorem card_eq : Fintype.card (HeisenbergGroup n) = 2 * Fintype.card (n → ZMod 2) ^ 2 := by
  rw [Fintype.card_congr equivProd, Fintype.card_prod, Fintype.card_prod, ZMod.card, sq]

theorem closure_x_ne_zero [Nonempty n] :
    Subgroup.closure {a : HeisenbergGroup n | a.x ≠ 0} = ⊤ := by
  refine eq_top_iff.mpr fun c _ => ?_
  obtain ⟨i⟩ := ‹Nonempty n›
  obtain ⟨e, he⟩ : ∃ e : HeisenbergGroup n, e.x ≠ 0 :=
    ⟨⟨0, Pi.single i 1, 0⟩, fun h => by simpa using congrFun h i⟩
  by_cases hc : c.x = 0
  · have hce : (c * e).x ≠ 0 := by
      rw [mul_x, hc, zero_add]
      exact he
    have h : c = c * e * e⁻¹ := (mul_inv_cancel_right c e).symm
    rw [h]
    exact Subgroup.mul_mem _ (Subgroup.subset_closure hce)
      (Subgroup.inv_mem _ (Subgroup.subset_closure he))
  · exact Subgroup.subset_closure hc

end HeisenbergGroup

section Representation

variable (k : Type*) [CommRing k]

def negOnePow (a : ZMod 2) : k :=
  if a = 0 then 1 else -1

variable {k}

@[simp] theorem negOnePow_zero : negOnePow k 0 = 1 :=
  ite_eq_left rfl

@[simp] theorem negOnePow_one : negOnePow k 1 = -1 :=
  ite_eq_right (by decide)

theorem negOnePow_add (a b : ZMod 2) : negOnePow k (a + b) = negOnePow k a * negOnePow k b := by
  rcases zmod_two_cases a with rfl | rfl <;> rcases zmod_two_cases b with rfl | rfl
  · simp
  · simp
  · simp
  · rw [show (1 + 1 : ZMod 2) = 0 by decide]
    simp

variable {n : Type*} [Fintype n] [DecidableEq n]

variable (k) in
def heisenbergRepresentation : HeisenbergGroup n →* Matrix (n → ZMod 2) (n → ZMod 2) k where
  toFun a := Matrix.of fun u v => if u = v + a.x then negOnePow k (a.phase + a.z ⬝ᵥ v) else 0
  map_one' := by
    ext u v
    simp [Matrix.one_apply]
  map_mul' a b := by
    ext u w
    simp only [Matrix.of_apply, Matrix.mul_apply, HeisenbergGroup.mul_phase, HeisenbergGroup.mul_x,
      HeisenbergGroup.mul_z]
    rw [Finset.sum_eq_single (w + b.x)]
    · have hc : w + b.x + a.x = w + (a.x + b.x) := by abel
      by_cases h : u = w + (a.x + b.x)
      · rw [ite_eq_left h, ite_eq_left (h.trans hc.symm), ite_eq_left rfl, ← negOnePow_add]
        congr 1
        simp only [dotProduct_add, add_dotProduct]
        ring
      · rw [ite_eq_right h, ite_eq_right (fun h' => h (h'.trans hc)), zero_mul]
    · intro v _ hv
      rw [ite_eq_right hv, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h

theorem heisenbergRepresentation_apply (a : HeisenbergGroup n) (u v : n → ZMod 2) :
    heisenbergRepresentation k a u v =
      if u = v + a.x then negOnePow k (a.phase + a.z ⬝ᵥ v) else 0 :=
  rfl

theorem heisenbergRepresentation_inv (a : HeisenbergGroup n) :
    heisenbergRepresentation k a⁻¹ = (heisenbergRepresentation k a).transpose := by
  ext u v
  rw [Matrix.transpose_apply, heisenbergRepresentation_apply, heisenbergRepresentation_apply,
    HeisenbergGroup.inv_x, HeisenbergGroup.inv_phase, HeisenbergGroup.inv_z]
  by_cases h : u = v + a.x
  · have h' : v = u + a.x := by rw [h, vector_add_add_self]
    rw [ite_eq_left h, ite_eq_left h']
    congr 1
    rw [h, dotProduct_add]
    ring
  · have h' : ¬v = u + a.x := fun h' => h (by rw [h', vector_add_add_self])
    rw [ite_eq_right h, ite_eq_right h']

theorem sum_negOnePow_dotProduct (h2 : (2 : k) ≠ 0) [IsDomain k] (w : n → ZMod 2) :
    ∑ v : n → ZMod 2, negOnePow k (v ⬝ᵥ w) =
      if w = 0 then (Fintype.card (n → ZMod 2) : k) else 0 := by
  split_ifs with hw
  · subst hw
    simp
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hw
    have hi1 : w i = 1 := (zmod_two_cases (w i)).resolve_left hi
    have key : ∑ v : n → ZMod 2, negOnePow k (v ⬝ᵥ w) =
        -∑ v : n → ZMod 2, negOnePow k (v ⬝ᵥ w) := by
      rw [← Finset.sum_neg_distrib, ← Equiv.sum_comp
        (Equiv.addRight (Pi.single i 1 : n → ZMod 2) : (n → ZMod 2) ≃ (n → ZMod 2))
        (fun v : n → ZMod 2 => negOnePow k (v ⬝ᵥ w))]
      refine Finset.sum_congr rfl fun v _ => ?_
      simp only [Equiv.coe_addRight]
      rw [add_dotProduct, single_dotProduct, one_mul, hi1, negOnePow_add, negOnePow_one,
        mul_neg_one]
    have h2' : (2 : k) * ∑ v : n → ZMod 2, negOnePow k (v ⬝ᵥ w) = 0 := by
      rw [two_mul]
      nth_rewrite 2 [key]
      exact add_neg_cancel _
    exact (mul_eq_zero.mp h2').resolve_left h2

theorem sum_heisenbergRepresentation (h2 : (2 : k) ≠ 0) [IsDomain k] (a b : n → ZMod 2)
    (ε : ZMod 2) :
    ∑ v : n → ZMod 2, heisenbergRepresentation k (⟨ε + v ⬝ᵥ b, a + b, v⟩ : HeisenbergGroup n) =
      (negOnePow k ε * Fintype.card (n → ZMod 2)) • Matrix.single a b 1 := by
  ext x y
  rw [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply]
  simp only [heisenbergRepresentation_apply]
  by_cases hx : x = y + (a + b)
  · simp only [ite_eq_left hx]
    have hv : ∀ v : n → ZMod 2, negOnePow k (ε + v ⬝ᵥ b + v ⬝ᵥ y) =
        negOnePow k ε * negOnePow k (v ⬝ᵥ (b + y)) := by
      intro v
      rw [dotProduct_add, ← negOnePow_add, add_assoc]
    simp only [hv]
    rw [← Finset.mul_sum, sum_negOnePow_dotProduct h2]
    by_cases hy : y = b
    · subst hy
      have hxa : x = a := by
        rw [hx, add_comm a y, ← add_assoc, vector_add_self, zero_add]
      simp [hxa, vector_add_self]
    · have hby : ¬b + y = 0 := fun h => hy (by
        rw [← vector_add_add_self y b, add_comm y b, h, zero_add])
      have hn : ¬(a = x ∧ b = y) := fun h => hy h.2.symm
      rw [ite_eq_right hby, ite_eq_right hn]
      simp
  · simp only [ite_eq_right hx, Finset.sum_const_zero]
    have hn : ¬(a = x ∧ b = y) := fun h => hx (by
      rw [← h.1, ← h.2, add_comm a b, ← add_assoc, vector_add_self, zero_add])
    rw [ite_eq_right hn, smul_zero]

end Representation

end B0080
