module

public import B0179.Machine.Diagonal

@[expose] public noncomputable section

namespace B0179.Machine

open B0177

open Matrix

universe u

namespace Binary

def depth (i : ℕ) : ℕ := if i = 0 then 0 else depth (i / 2) + 1
termination_by i
decreasing_by omega

theorem depth_le (i h : ℕ) : depth i ≤ h ↔ i < 2 ^ h := by
  induction h generalizing i with
  | zero =>
    rw [depth]
    split <;> simp_all
  | succ h ih =>
    rw [depth, pow_succ]
    split
    · subst i; simp
    · rw [Nat.add_le_add_iff_right, ih]; omega

variable {n : ℕ}

structure Clock (n : ℕ) where
  height : ℕ
  size : n = 2 ^ height * 2

namespace Clock

variable (c : Clock n)

def upper (i : Fin n) : Prop := 2 ^ c.height ≤ i.val

def lower (i : Fin n) : Prop := i.val < 2 ^ c.height

def exponent (i : Fin n) := c.height + 1 - depth i.val

theorem exponent_zero (i : Fin n) (hi : c.upper i) : c.exponent i = 0 := by
  have H := (depth_le i.val c.height).not.mpr (not_lt.mpr hi)
  unfold exponent
  omega

theorem exponent_pos (i : Fin n) (hi : c.lower i) : c.exponent i ≠ 0 := by
  have H := (depth_le i.val c.height).mpr hi
  unfold exponent
  omega

def start (i : Fin n) : Fin 4 × Fin n :=
  (⟨i.val % 4, by omega⟩, ⟨2 ^ c.height + i.val / 4, by have := c.size; omega⟩)

def parent (i : Fin n) : Fin 2 × Fin n :=
  (⟨i.val % 2, by omega⟩, ⟨i.val / 2, by omega⟩)

theorem start_injective : Function.Injective c.start := by
  intro i j h
  have h₁ := congrArg (fun z : Fin 4 × Fin n => z.1.val) h
  have h₂ := congrArg (fun z : Fin 4 × Fin n => z.2.val) h
  simp only [start] at h₁ h₂
  omega

theorem parent_injective : Function.Injective (parent (n := n)) := by
  intro i j h
  have h₁ := congrArg (fun z : Fin 2 × Fin n => z.1.val) h
  have h₂ := congrArg (fun z : Fin 2 × Fin n => z.2.val) h
  simp only [parent] at h₁ h₂
  omega

theorem exponent_parent (i : Fin n) (hi : i.val ≠ 0) :
    c.exponent (parent i).2 = c.exponent i + 1 := by
  have h : depth i.val ≤ c.height + 1 := by
    rw [depth_le, pow_succ, ← c.size]
    exact i.isLt
  have he : depth i.val = depth (i.val / 2) + 1 := by rw [depth]; simp [hi]
  simp only [exponent, parent]
  omega

variable (F : Type u) [Field F]

def startMap (s : Fin 4) :=
  injection F (fun i : Fin n => True ∧ (c.start i).1 = s) (fun i => (c.start i).2)

def stepMap (s : Fin 2) :=
  injection F (fun i : Fin n => i.val ≠ 0 ∧ (parent i).1 = s) (fun i => (parent i).2)

theorem start_cover : ∑ s, (c.startMap F s)ᵀ * c.startMap F s = 1 := by
  refine (inverse_sum F (fun _ => True) c.start (fun _ _ _ _ h => c.start_injective h)).trans ?_
  ext i j
  simp [projection_apply, Matrix.one_apply]

theorem start_support (s : Fin 4) :
    c.startMap F s = projection F c.upper * c.startMap F s := by
  ext i j
  rw [projection_mul]
  by_cases h : c.upper i
  · simp [h]
  · have hne : i ≠ (c.start j).2 := by
      intro he
      apply h
      rw [he]
      exact Nat.le_add_right _ _
    simp [startMap, injection, hne]

theorem step_support (s : Fin 2) :
    stepMap F s = projection F c.lower * stepMap F s := by
  ext i j
  rw [projection_mul]
  by_cases h : c.lower i
  · simp [h]
  · have hne : i ≠ (parent j).2 := by
      intro he
      apply h
      rw [he]
      simp only [lower, parent]
      have := c.size
      omega
    simp [stepMap, injection, hne]

theorem step_shift [CharZero F] (s : Fin 2) :
    powers F c.exponent * stepMap F s =
      stepMap F s * constant F 2 * powers F c.exponent :=
  injection_shift F Shift.up (fun i hi => c.exponent_parent i hi.1) (by simp)

include c in
theorem step_error :
    (fieldRank F).rank ((∑ s, (stepMap F s)ᵀ * stepMap F s : RM F n n) - 1) = 1 := by
  have H : ∑ s, (stepMap F s)ᵀ * stepMap F s =
      projection F (fun i : Fin n => i.val ≠ 0) :=
    inverse_sum F _ parent (fun _ _ _ _ h => parent_injective h)
  have he : 1 - projection F (fun i : Fin n => i.val ≠ 0) =
      projection F (fun i : Fin n => i.val = 0) := by
    ext i j
    by_cases h : i = j <;> by_cases hi : i.val = 0 <;>
      simp [projection_apply, hi, h] <;> grind
  have hn : 0 < n := by rw [c.size]; positivity
  let e : Fin 1 ≃ {i : Fin n // i.val = 0} :=
    ⟨fun _ => ⟨⟨0, hn⟩, rfl⟩, fun _ => 0, fun _ => Subsingleton.elim _ _,
      fun i => Subtype.ext (Fin.ext i.property.symm)⟩
  rw [H, SylvesterRank.rank_sub_comm (fieldRank F), he, rank_projection F _ 1 e, Nat.cast_one]

end Clock

end Binary

end B0179.Machine
