module

public import B0198.Sums.Defs
public import B0198.Moment.Means.CirclePhase
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

namespace B0198.Moment.Means

open B0198.Sums Finset
open scoped ComplexConjugate

def vertex : (l : List Axis) → (Fin l.length → Bool) → Points l → Points l → Points l
  | [], _, x, _ => x
  | _ :: l, ε, (a, x), (b, y) =>
    (if ε ⟨0, Nat.succ_pos _⟩ then b else a, vertex l (fun i => ε i.succ) x y)

def flips {n : ℕ} (ε : Fin n → Bool) : ℕ := (univ.filter fun i => ε i = true).card

theorem flips_cons {n : ℕ} (e : Bool) (ε : Fin n → Bool) :
    flips (Fin.cons e ε : Fin (n + 1) → Bool) = (if e then 1 else 0) + flips ε := by
  unfold flips
  rw [Fin.card_filter_univ_succ']
  simp only [Fin.cons_zero, Fin.cons_succ]

theorem sum_fin_succ_pi {M : Type} [AddCommMonoid M] {n : ℕ} (g : (Fin (n + 1) → Bool) → M) :
    ∑ ε, g ε = ∑ ε : Fin n → Bool, (g (Fin.cons true ε) + g (Fin.cons false ε)) := by
  rw [← (Fin.consEquiv fun _ : Fin (n + 1) => Bool).sum_comp, Fintype.sum_prod_type,
    Fintype.sum_bool, Finset.sum_add_distrib]
  rfl

theorem vertex_cons {i : Axis} {l : List Axis} (e : Bool) (ε : Fin l.length → Bool)
    (a b : i.carrier) (x y : Points l) :
    vertex (i :: l) (Fin.cons e ε : Fin (l.length + 1) → Bool) (a, x) (b, y) =
      (if e then b else a, vertex l ε x y) := rfl

theorem corners_iff (l : List Axis) (P : Points l → Prop) (x y : Points l) :
    corners l P x y ↔ ∀ ε, P (vertex l ε x y) := by
  induction l with
  | nil => exact ⟨fun h _ => h, fun h => h fun i => i.elim0⟩
  | cons i l ih =>
    obtain ⟨a, x⟩ := x
    obtain ⟨b, y⟩ := y
    change corners l (fun z => P (join a z)) x y ∧ corners l (fun z => P (join b z)) x y ↔
      ∀ ε : Fin (l.length + 1) → Bool, P (vertex (i :: l) ε (a, x) (b, y))
    rw [ih, ih, Fin.forall_fin_succ_pi, Bool.forall_bool]
    simp only [vertex_cons, Bool.false_eq_true, ↓reduceIte]
    exact Iff.rfl

theorem faces_iff (l : List Axis) (P : Points l → Prop) (x y : Points l) :
    faces l P x y ↔ ∀ ε, (∃ i, ε i = true) → P (vertex l ε x y) := by
  induction l with
  | nil => exact ⟨fun _ _ h => h.elim fun i _ => i.elim0, fun _ => trivial⟩
  | cons i l ih =>
    obtain ⟨a, x⟩ := x
    obtain ⟨b, y⟩ := y
    change faces l (fun z => P (join a z)) x y ∧ corners l (fun z => P (join b z)) x y ↔
      ∀ ε : Fin (l.length + 1) → Bool, (∃ j, ε j = true) → P (vertex (i :: l) ε (a, x) (b, y))
    rw [ih, corners_iff, Fin.forall_fin_succ_pi, Bool.forall_bool]
    simp only [vertex_cons, Bool.false_eq_true, ↓reduceIte, Fin.exists_fin_succ, Fin.cons_zero,
      Fin.cons_succ, false_or, true_or, forall_const]
    exact Iff.rfl

theorem difference_eq_toComplex (l : List Axis) (f : Points l → ℂ) (x y : Points l)
    (θ : (Fin l.length → Bool) → B0198.Cohomology.Circle)
    (h : ∀ ε, f (vertex l ε x y) = toComplex (θ ε)) :
    difference l f x y = toComplex (∑ ε, ((-1 : ℤ) ^ flips ε) • θ ε) := by
  induction l with
  | nil =>
    have h0 : f x = toComplex (θ fun i => i.elim0) := h _
    change f x = toComplex (∑ ε : Fin 0 → Bool, ((-1 : ℤ) ^ flips ε) • θ ε)
    rw [Fintype.sum_unique, h0]
    have hf : ∀ ε : Fin 0 → Bool, flips ε = 0 := fun ε => by simp [flips]
    rw [hf, pow_zero, one_zsmul]
    exact congrArg (fun ε => toComplex (θ ε)) (Subsingleton.elim (α := Fin 0 → Bool) _ _)
  | cons i l ih =>
    obtain ⟨a, x⟩ := x
    obtain ⟨b, y⟩ := y
    change difference l (fun z => f (join a z) * conj (f (join b z))) x y =
      toComplex (∑ ε : Fin (l.length + 1) → Bool, ((-1 : ℤ) ^ flips ε) • θ ε)
    rw [ih _ x y (fun ε => θ (Fin.cons false ε) - θ (Fin.cons true ε)) fun ε => by
      rw [toComplex_sub, ← h (Fin.cons false ε), ← h (Fin.cons true ε)]
      rfl]
    congr 1
    rw [sum_fin_succ_pi]
    refine Finset.sum_congr rfl fun ε _ => ?_
    rw [flips_cons, flips_cons]
    simp only [↓reduceIte, Bool.false_eq_true, zero_add, pow_add, pow_one, neg_one_mul, neg_smul,
      smul_sub]
    abel

theorem box_derivative_eq {A B : Type} (l : List Axis) (F : Points l → A → B → ℂ)
    (x y : Points l) (a r : A) (b s : B)
    (θ : (Fin l.length → Bool) → Bool → Bool → B0198.Cohomology.Circle)
    (h : ∀ ε α β, F (vertex l ε x y) (if α then r else a) (if β then s else b) =
      toComplex (θ ε α β)) :
    box (derivative l F x y) a r b s = toComplex (∑ ε, ((-1 : ℤ) ^ flips ε) •
      (θ ε false false - θ ε true false - θ ε false true + θ ε true true)) := by
  unfold box derivative
  rw [difference_eq_toComplex l _ x y (fun ε => θ ε false false) fun ε => by
      simpa using h ε false false,
    difference_eq_toComplex l _ x y (fun ε => θ ε true false) fun ε => by
      simpa using h ε true false,
    difference_eq_toComplex l _ x y (fun ε => θ ε false true) fun ε => by
      simpa using h ε false true,
    difference_eq_toComplex l _ x y (fun ε => θ ε true true) fun ε => by
      simpa using h ε true true,
    ← toComplex_sub, ← toComplex_sub, ← toComplex_sub]
  congr 1
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun ε _ => ?_
  rw [smul_add, smul_sub, smul_sub]
  abel

end B0198.Moment.Means
