module

public import B0194.Groups.CyclicExtensions
public import Mathlib.Tactic.FieldSimp

@[expose] public noncomputable section

namespace B0194

def ascendingRelators (n : ℕ) : Set (FreeGroup Bool) :=
  {(FreeGroup.of false)⁻¹ * FreeGroup.of true * FreeGroup.of false *
    ((FreeGroup.of true) ^ n)⁻¹}

abbrev BaumslagSolitar (n : ℕ) := PresentedGroup (ascendingRelators n)

namespace BaumslagSolitar

variable {n : ℕ}

def stable (n : ℕ) : BaumslagSolitar n := PresentedGroup.of false

def base (n : ℕ) : BaumslagSolitar n := PresentedGroup.of true

theorem conjugate (n : ℕ) : (stable n)⁻¹ * base n * stable n = base n ^ n := by
  have he := PresentedGroup.one_of_mem (rels := ascendingRelators n)
    (Set.mem_singleton _)
  rw [map_mul, map_mul, map_mul, map_inv, map_inv, map_pow] at he
  exact mul_inv_eq_one.mp he

theorem generate (n : ℕ) : Subgroup.closure ({stable n, base n} : Set (BaumslagSolitar n)) = ⊤ := by
  have he : Set.range (PresentedGroup.of (rels := ascendingRelators n)) = {stable n, base n} := by
    ext x
    constructor
    · rintro ⟨b, rfl⟩
      cases b
      · exact Or.inl rfl
      exact Or.inr rfl
    rintro (rfl | h)
    · exact ⟨false, rfl⟩
    exact ⟨true, (show x = base n from h).symm⟩
  rw [← he, PresentedGroup.closure_range_of]

section

variable {H : Type*} [Group H] {a b : H} (h : a⁻¹ * b * a = b ^ n)

def lift (h : a⁻¹ * b * a = b ^ n) : BaumslagSolitar n →* H :=
  PresentedGroup.toGroup (f := fun i : Bool => if i then b else a) (by
    rintro r hr
    change r = _ at hr
    subst r
    simp [h])

theorem lift_stable : lift h (stable n) = a := PresentedGroup.toGroup.of _

theorem lift_base : lift h (base n) = b := PresentedGroup.toGroup.of _

end

def exponent (n : ℕ) : BaumslagSolitar n →* Multiplicative ℤ :=
  lift (a := Multiplicative.ofAdd 1) (b := 1) (by simp)

theorem exponent_stable (n : ℕ) : exponent n (stable n) = Multiplicative.ofAdd 1 :=
  lift_stable _

theorem exponent_base (n : ℕ) : exponent n (base n) = 1 := lift_base _

def dilation (hn : 0 < n) : Equiv.Perm ℚ where
  toFun x := x / n
  invFun x := x * n
  left_inv x := div_mul_cancel₀ _ (by positivity)
  right_inv x := mul_div_cancel_right₀ _ (by positivity)

def translation : Equiv.Perm ℚ := Equiv.addRight 1

theorem translation_pow (n : ℕ) (x : ℚ) : (translation ^ n) x = x + n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, Nat.cast_succ, ← add_assoc]
    rfl

theorem dilation_translation (hn : 0 < n) :
    (dilation hn)⁻¹ * translation * dilation hn = translation ^ n := by
  ext x
  rw [translation_pow]
  change (x / (n : ℚ) + 1) * n = x + n
  rw [add_mul, div_mul_cancel₀ _ (by positivity), one_mul]

theorem base_infinite_order (hn : 0 < n) : ¬ IsOfFinOrder (base n) := by
  intro h
  have hf := isOfFinOrder_map (lift (dilation_translation hn)) h
  rw [lift_base] at hf
  obtain ⟨m, hm, he⟩ := isOfFinOrder_iff_pow_eq_one.mp hf
  have hx := translation_pow m 0
  rw [he, zero_add] at hx
  exact (show (m : ℚ) ≠ 0 by positivity) hx.symm

theorem classT_isTorsionFree (hn : 0 < n) :
    ClassT (BaumslagSolitar n) ∧ IsTorsionFree (BaumslagSolitar n) := by
  refine classT_of_cyclic_conjugates (stable n) (base n) (base_infinite_order hn)
    (generate n) ?_ (exponent n) (exponent_stable n) (exponent_base n)
  rw [conjugate]
  exact (Subgroup.zpowers (base n)).pow_mem (Subgroup.mem_zpowers _) n

end BaumslagSolitar

end B0194
