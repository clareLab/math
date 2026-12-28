module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.GroupWithZero.Basic
public import Mathlib.Basic.Finite.Prod
public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.RingTheory.PowerSeries.Basic

@[expose] public section

noncomputable section

namespace B0176

universe u v w

structure Series (B : Type u) (X : Type w) where
  coeff : List X → B

namespace Series

variable {B : Type u} {X : Type w}

theorem coeff_injective : Function.Injective (coeff : Series B X → List X → B) := by
  rintro ⟨f⟩ ⟨g⟩ h
  cases h
  rfl

@[ext]
theorem ext {f g : Series B X} (h : ∀ w, f.coeff w = g.coeff w) : f = g :=
  coeff_injective (funext h)

section Additive

variable [AddCommGroup B]

instance : Zero (Series B X) := ⟨⟨fun _ => 0⟩⟩
instance : Add (Series B X) := ⟨fun f g => ⟨fun w => f.coeff w + g.coeff w⟩⟩
instance : Neg (Series B X) := ⟨fun f => ⟨fun w => -f.coeff w⟩⟩
instance : Sub (Series B X) := ⟨fun f g => ⟨fun w => f.coeff w - g.coeff w⟩⟩
instance : SMul ℕ (Series B X) := ⟨fun n f => ⟨fun w => n • f.coeff w⟩⟩
instance : SMul ℤ (Series B X) := ⟨fun n f => ⟨fun w => n • f.coeff w⟩⟩

@[simp]
theorem coeff_zero (w : List X) : (0 : Series B X).coeff w = 0 := rfl

@[simp]
theorem coeff_add (f g : Series B X) (w : List X) : (f + g).coeff w = f.coeff w + g.coeff w :=
  rfl

@[simp]
theorem coeff_neg (f : Series B X) (w : List X) : (-f).coeff w = -f.coeff w := rfl

@[simp]
theorem coeff_sub (f g : Series B X) (w : List X) : (f - g).coeff w = f.coeff w - g.coeff w :=
  rfl

instance : AddCommGroup (Series B X) :=
  Function.Injective.addCommGroup coeff coeff_injective rfl (fun _ _ => rfl) (fun _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

end Additive

section Ring

variable [Ring B]

instance : One (Series B X) := ⟨⟨fun w => if w.length = 0 then 1 else 0⟩⟩

instance : Mul (Series B X) :=
  ⟨fun f g => ⟨fun w => ∑ i ∈ Finset.range (w.length + 1),
    f.coeff (w.take i) * g.coeff (w.drop i)⟩⟩

theorem coeff_one (w : List X) :
    (1 : Series B X).coeff w = if w.length = 0 then 1 else 0 := rfl

theorem coeff_mul (f g : Series B X) (w : List X) :
    (f * g).coeff w =
      ∑ i ∈ Finset.range (w.length + 1), f.coeff (w.take i) * g.coeff (w.drop i) := rfl

theorem sum_range_triangle {M : Type*} [AddCommMonoid M] (n : ℕ) (F : ℕ → ℕ → M) :
    ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (i + 1), F j i =
      ∑ j ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n - j + 1), F j (j + k) := by
  have h := Finset.sum_comm' (s := Finset.range (n + 1)) (t := fun i => Finset.range (i + 1))
    (t' := Finset.range (n + 1)) (s' := fun j => Finset.Ico j (n + 1))
    (f := fun i j => F j i) (by intro i j; simp only [Finset.mem_range, Finset.mem_Ico]; omega)
  refine h.trans (Finset.sum_congr rfl fun j hj => ?_)
  have hj' := Finset.mem_range.mp hj
  rw [Finset.sum_Ico_eq_sum_range, show n + 1 - j = n - j + 1 by omega]

theorem mul_assoc' (f g h : Series B X) : f * g * h = f * (g * h) := by
  ext w
  simp only [coeff_mul, Finset.sum_mul, Finset.mul_sum]
  have hL : ∀ i ∈ Finset.range (w.length + 1),
      ∑ j ∈ Finset.range ((w.take i).length + 1),
        f.coeff ((w.take i).take j) * g.coeff ((w.take i).drop j) * h.coeff (w.drop i) =
      ∑ j ∈ Finset.range (i + 1),
        f.coeff (w.take j) * g.coeff ((w.drop j).take (i - j)) * h.coeff (w.drop i) := by
    intro i hi
    have hi' : i ≤ w.length := by have := Finset.mem_range.mp hi; omega
    rw [List.length_take, Nat.min_eq_left hi']
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j ≤ i := by have := Finset.mem_range.mp hj; omega
    rw [List.take_take, Nat.min_eq_left hj', List.drop_take]
  rw [Finset.sum_congr rfl hL, sum_range_triangle w.length
    (fun j i => f.coeff (w.take j) * g.coeff ((w.drop j).take (i - j)) * h.coeff (w.drop i))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [List.length_drop]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [List.drop_drop, Nat.add_sub_cancel_left, mul_assoc]

theorem length_take_eq_zero_iff (w : List X) {i : ℕ} (hi : i ∈ Finset.range (w.length + 1)) :
    (w.take i).length = 0 ↔ i = 0 := by
  have hi' := Finset.mem_range.mp hi
  rw [List.length_take]
  omega

theorem length_drop_eq_zero_iff (w : List X) {i : ℕ} (hi : i ∈ Finset.range (w.length + 1)) :
    (w.drop i).length = 0 ↔ i = w.length := by
  have hi' := Finset.mem_range.mp hi
  rw [List.length_drop]
  omega

theorem zero_mem_range (w : List X) : 0 ∈ Finset.range (w.length + 1) :=
  Finset.mem_range.mpr (Nat.succ_pos _)

theorem length_mem_range (w : List X) : w.length ∈ Finset.range (w.length + 1) :=
  Finset.mem_range.mpr (Nat.lt_succ_self _)

theorem one_mul' (f : Series B X) : 1 * f = f := by
  ext w
  rw [coeff_mul, Finset.sum_eq_single 0]
  · rw [coeff_one, ite_eq_left ((length_take_eq_zero_iff w (zero_mem_range w)).mpr rfl), one_mul,
      List.drop_zero]
  · intro i hi hi0
    rw [coeff_one, ite_eq_right (fun h => hi0 ((length_take_eq_zero_iff w hi).mp h)), zero_mul]
  · intro h
    exact absurd (zero_mem_range w) h

theorem mul_one' (f : Series B X) : f * 1 = f := by
  ext w
  rw [coeff_mul, Finset.sum_eq_single w.length]
  · rw [coeff_one, ite_eq_left ((length_drop_eq_zero_iff w (length_mem_range w)).mpr rfl), mul_one,
      List.take_length]
  · intro i hi hin
    rw [coeff_one, ite_eq_right (fun h => hin ((length_drop_eq_zero_iff w hi).mp h)), mul_zero]
  · intro h
    exact absurd (length_mem_range w) h

theorem left_distrib' (f g h : Series B X) : f * (g + h) = f * g + f * h := by
  ext w
  simp only [coeff_mul, coeff_add, mul_add, Finset.sum_add_distrib]

theorem right_distrib' (f g h : Series B X) : (f + g) * h = f * h + g * h := by
  ext w
  simp only [coeff_mul, coeff_add, add_mul, Finset.sum_add_distrib]

theorem zero_mul' (f : Series B X) : 0 * f = 0 := by
  ext w
  simp only [coeff_mul, coeff_zero, zero_mul, Finset.sum_const_zero]

theorem mul_zero' (f : Series B X) : f * 0 = 0 := by
  ext w
  simp only [coeff_mul, coeff_zero, mul_zero, Finset.sum_const_zero]

instance : Ring (Series B X) :=
  { (inferInstance : AddCommGroup (Series B X)) with
    mul := (· * ·)
    one := 1
    mul_assoc := mul_assoc'
    one_mul := one_mul'
    mul_one := mul_one'
    left_distrib := left_distrib'
    right_distrib := right_distrib'
    zero_mul := zero_mul'
    mul_zero := mul_zero' }

def C (b : B) : Series B X := ⟨fun w => if w.length = 0 then b else 0⟩

theorem coeff_C (b : B) (w : List X) :
    (C b : Series B X).coeff w = if w.length = 0 then b else 0 := rfl

theorem coeff_mul_C (f : Series B X) (b : B) (w : List X) :
    (f * C b).coeff w = f.coeff w * b := by
  rw [coeff_mul, Finset.sum_eq_single w.length]
  · rw [coeff_C, ite_eq_left ((length_drop_eq_zero_iff w (length_mem_range w)).mpr rfl),
      List.take_length]
  · intro i hi hin
    rw [coeff_C, ite_eq_right (fun h => hin ((length_drop_eq_zero_iff w hi).mp h)), mul_zero]
  · intro h
    exact absurd (length_mem_range w) h

theorem coeff_C_mul (b : B) (f : Series B X) (w : List X) :
    (C b * f).coeff w = b * f.coeff w := by
  rw [coeff_mul, Finset.sum_eq_single 0]
  · rw [coeff_C, ite_eq_left ((length_take_eq_zero_iff w (zero_mem_range w)).mpr rfl),
      List.drop_zero]
  · intro i hi hi0
    rw [coeff_C, ite_eq_right (fun h => hi0 ((length_take_eq_zero_iff w hi).mp h)), zero_mul]
  · intro h
    exact absurd (zero_mem_range w) h

def degreewiseFinite (B : Type u) (X : Type w) [Ring B] : Subring (Series B X) where
  carrier := {f | ∀ n : ℕ, {w : List X | w.length = n ∧ f.coeff w ≠ 0}.Finite}
  zero_mem' _ := Set.finite_empty.subset fun _ hw => (hw.2 rfl).elim
  one_mem' _ := (Set.finite_singleton ([] : List X)).subset fun w hw => by
    have h : w.length = 0 := by
      by_contra h
      exact hw.2 (by rw [coeff_one, ite_eq_right h])
    exact List.length_eq_zero_iff.mp h
  add_mem' {f g} hf hg n := ((hf n).union (hg n)).subset fun w hw => by
    by_contra h
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_and, not_not] at h
    exact hw.2 (by rw [coeff_add, h.1 hw.1, h.2 hw.1, add_zero])
  neg_mem' {f} hf n := (hf n).subset fun w hw =>
    ⟨hw.1, fun h => hw.2 (by rw [coeff_neg, h, neg_zero])⟩
  mul_mem' {f g} hf hg n := by
    refine (Set.Finite.biUnion (Finset.range (n + 1)).finite_toSet fun i _ =>
      (hf i).image2 (· ++ ·) (hg (n - i))).subset ?_
    intro w hw
    have h2 : ∑ i ∈ Finset.range (w.length + 1), f.coeff (w.take i) * g.coeff (w.drop i) ≠ 0 :=
      hw.2
    obtain ⟨i, hi, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h2
    have hi' := Finset.mem_range.mp hi
    have hn : w.length = n := hw.1
    refine Set.mem_iUnion₂.mpr ⟨i, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), ?_⟩
    refine Set.mem_image2.mpr ⟨w.take i, ?_, w.drop i, ?_, List.take_append_drop i w⟩
    · exact ⟨by rw [List.length_take]; omega, left_ne_zero_of_mul hne⟩
    · exact ⟨by rw [List.length_drop]; omega, right_ne_zero_of_mul hne⟩

end Ring

def map {C' : Type v} (f : B → C') (g : Series B X) : Series C' X := ⟨fun w => f (g.coeff w)⟩

def mapDegreewiseFinite {C' : Type v} [Ring B] [Ring C'] (f : B →+* C')
    (g : degreewiseFinite B X) : degreewiseFinite C' X :=
  ⟨map f g.1, fun n => (g.2 n).subset fun w hw =>
    ⟨hw.1, fun h => hw.2 (by simp only [map, h, map_zero])⟩⟩

def restrict (J : Finset X) (g : Series B X) : Series B J :=
  ⟨fun w => g.coeff (w.map Subtype.val)⟩

open scoped Classical in
def ofPowerSeries [Semiring B] (x : X) (p : PowerSeries B) : Series B X :=
  ⟨fun w => if w = List.replicate w.length x then PowerSeries.coeff w.length p else 0⟩

end Series

end B0176
