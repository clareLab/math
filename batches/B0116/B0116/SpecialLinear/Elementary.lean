module

public import B0116.Expansion.Cones
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace B0116

open Matrix

variable {p : ℕ}

local notation "SL₃" => SpecialLinearGroup (Fin 3) (ZMod p)

local notation "mat" g => ((g : SpecialLinearGroup (Fin 3) (ZMod p)) :
  Matrix (Fin 3) (Fin 3) (ZMod p))

theorem ext_entries {g h : SL₃} (H : ∀ a b, (mat g) a b = (mat h) a b) : g = h :=
  Subtype.ext (Matrix.ext H)

def elementaryMatrix (i j : Fin 3) (t : ZMod p) : Matrix (Fin 3) (Fin 3) (ZMod p) :=
  Matrix.of fun a b => if a = b then 1 else if a = i ∧ b = j then t else 0

theorem det_elementaryMatrix (i j : Fin 3) (t : ZMod p) : (elementaryMatrix i j t).det = 1 := by
  rw [det_fin_three]
  fin_cases i <;> fin_cases j <;> simp [elementaryMatrix]

def elementary (i j : Fin 3) (t : ZMod p) : SL₃ :=
  ⟨elementaryMatrix i j t, det_elementaryMatrix i j t⟩

theorem elementary_apply (i j a b : Fin 3) (t : ZMod p) :
    (mat (elementary i j t)) a b = if a = b then 1 else if a = i ∧ b = j then t else 0 :=
  rfl

theorem elementary_self (i : Fin 3) (t : ZMod p) : elementary i i t = 1 := by
  refine ext_entries fun a b => ?_
  rw [elementary_apply, SpecialLinearGroup.coe_one, Matrix.one_apply]
  by_cases h : a = b
  · simp [h]
  · simp only [h, ↓reduceIte, ite_eq_right_iff, and_imp]
    intro h1 h2
    exact absurd (h1.trans h2.symm) h

theorem elementary_mul_apply (i j : Fin 3) (t : ZMod p) (g : SL₃) (a b : Fin 3) :
    (mat (elementary i j t * g)) a b =
      (mat g) a b + if a = i ∧ i ≠ j then t * (mat g) j b else 0 := by
  rw [SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_three]
  simp only [elementary_apply]
  fin_cases i <;> fin_cases j <;> fin_cases a <;> simp <;> ring

theorem mul_elementary_apply (i j : Fin 3) (t : ZMod p) (g : SL₃) (a b : Fin 3) :
    (mat (g * elementary i j t)) a b =
      (mat g) a b + if b = j ∧ i ≠ j then (mat g) a i * t else 0 := by
  rw [SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_three]
  simp only [elementary_apply]
  fin_cases i <;> fin_cases j <;> fin_cases b <;> simp <;> ring

theorem elementary_mul_apply_row (i j b : Fin 3) {t : ZMod p} {g : SL₃} (h : i ≠ j) :
    (mat (elementary i j t * g)) i b = (mat g) i b + t * (mat g) j b := by
  rw [elementary_mul_apply]
  simp [h]

theorem elementary_mul_apply_of_ne (i j a b : Fin 3) {t : ZMod p} {g : SL₃} (h : a ≠ i) :
    (mat (elementary i j t * g)) a b = (mat g) a b := by
  rw [elementary_mul_apply]
  simp [h]

theorem mul_elementary_apply_column (i j a : Fin 3) {t : ZMod p} {g : SL₃} (h : i ≠ j) :
    (mat (g * elementary i j t)) a j = (mat g) a j + (mat g) a i * t := by
  rw [mul_elementary_apply]
  simp [h]

theorem mul_elementary_apply_of_ne (i j a b : Fin 3) {t : ZMod p} {g : SL₃} (h : b ≠ j) :
    (mat (g * elementary i j t)) a b = (mat g) a b := by
  rw [mul_elementary_apply]
  simp [h]

def columnMatrix (i j k : Fin 3) (x : ZMod p × ZMod p) : Matrix (Fin 3) (Fin 3) (ZMod p) :=
  Matrix.of fun a b =>
    if a = b then 1 else if a = i ∧ b = k then x.1 else if a = j ∧ b = k then x.2 else 0

theorem det_columnMatrix (i j k : Fin 3) (x : ZMod p × ZMod p) :
    (columnMatrix i j k x).det = 1 := by
  rw [det_fin_three]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [columnMatrix]

def columnElement (i j k : Fin 3) (x : ZMod p × ZMod p) : SL₃ :=
  ⟨columnMatrix i j k x, det_columnMatrix i j k x⟩

def IsCyclicTriple (i j k : Fin 3) : Prop :=
  (i = 0 ∧ j = 1 ∧ k = 2) ∨ (i = 1 ∧ j = 2 ∧ k = 0) ∨ (i = 2 ∧ j = 0 ∧ k = 1)

variable [Fact p.Prime]

theorem columnElement_add {i j k : Fin 3} (hc : IsCyclicTriple i j k) (x y : ZMod p × ZMod p) :
    columnElement i j k (x + y) = columnElement i j k x * columnElement i j k y := by
  refine ext_entries fun a b => ?_
  rw [SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_three]
  rcases hc with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    fin_cases a <;> fin_cases b <;> simp [columnElement, columnMatrix] <;> ring

theorem columnElement_horizontalShear {i j k : Fin 3} (hc : IsCyclicTriple i j k)
    (x : ZMod p × ZMod p) :
    columnElement i j k (horizontalShear x) * elementary i j 1 =
      elementary i j 1 * columnElement i j k x := by
  refine ext_entries fun a b => ?_
  rw [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul, Matrix.mul_apply,
    Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_three]
  rcases hc with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    fin_cases a <;> fin_cases b <;>
    simp [columnElement, columnMatrix, elementary_apply, horizontalShear]
  ring

theorem columnElement_verticalShear {i j k : Fin 3} (hc : IsCyclicTriple i j k)
    (x : ZMod p × ZMod p) :
    columnElement i j k (verticalShear x) * elementary j i 1 =
      elementary j i 1 * columnElement i j k x := by
  refine ext_entries fun a b => ?_
  rw [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul, Matrix.mul_apply,
    Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_three]
  rcases hc with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    fin_cases a <;> fin_cases b <;>
    simp [columnElement, columnMatrix, elementary_apply, verticalShear] <;> ring

theorem columnElement_fst {i j k : Fin 3} (hc : IsCyclicTriple i j k) (t : ZMod p) :
    columnElement i j k (t, 0) = elementary i k t := by
  refine ext_entries fun a b => ?_
  rcases hc with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    fin_cases a <;> fin_cases b <;> simp [columnElement, columnMatrix, elementary_apply]

theorem columnElement_snd {i j k : Fin 3} (hc : IsCyclicTriple i j k) (t : ZMod p) :
    columnElement i j k (0, t) = elementary j k t := by
  refine ext_entries fun a b => ?_
  rcases hc with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    fin_cases a <;> fin_cases b <;> simp [columnElement, columnMatrix, elementary_apply]

def ElementaryWordLengthLE (k : ℕ) (g : SL₃) : Prop :=
  ∃ l₁ l₂ : List (Fin 3 × Fin 3 × ZMod p), l₁.length + l₂.length ≤ k ∧
    (l₁.map fun e => elementary e.1 e.2.1 e.2.2).prod * g *
      (l₂.map fun e => elementary e.1 e.2.1 e.2.2).prod = 1

omit [Fact (Nat.Prime p)] in
theorem wordLength_one : ElementaryWordLengthLE 0 (1 : SL₃) :=
  ⟨[], [], le_rfl, by simp⟩

omit [Fact (Nat.Prime p)] in
theorem wordLength_mono {k k' : ℕ} {g : SL₃} (hk : k ≤ k') (h : ElementaryWordLengthLE k g) :
    ElementaryWordLengthLE k' g :=
  let ⟨l₁, l₂, hl, he⟩ := h
  ⟨l₁, l₂, hl.trans hk, he⟩

omit [Fact (Nat.Prime p)] in
theorem wordLength_of_left {k : ℕ} {g : SL₃} (i j : Fin 3) (t : ZMod p)
    (h : ElementaryWordLengthLE k (elementary i j t * g)) : ElementaryWordLengthLE (k + 1) g := by
  obtain ⟨l₁, l₂, hl, he⟩ := h
  refine ⟨l₁ ++ [(i, j, t)], l₂, ?_, ?_⟩
  · simp only [List.length_append, List.length_cons, List.length_nil]
    omega
  simpa only [List.map_append, List.map_cons, List.map_nil, List.prod_append, List.prod_cons,
    List.prod_nil, mul_one, mul_assoc] using he

omit [Fact (Nat.Prime p)] in
theorem wordLength_of_right {k : ℕ} {g : SL₃} (i j : Fin 3) (t : ZMod p)
    (h : ElementaryWordLengthLE k (g * elementary i j t)) : ElementaryWordLengthLE (k + 1) g := by
  obtain ⟨l₁, l₂, hl, he⟩ := h
  refine ⟨l₁, (i, j, t) :: l₂, by simp only [List.length_cons]; omega, ?_⟩
  simpa only [List.map_cons, List.prod_cons, mul_assoc] using he

theorem wordLength_final (g : SL₃) (h00 : (mat g) 0 0 = 1) (h01 : (mat g) 0 1 = 0)
    (h02 : (mat g) 0 2 = 0) (h10 : (mat g) 1 0 = 0) (h20 : (mat g) 2 0 = 0)
    (h11 : (mat g) 1 1 = 1) (h21 : (mat g) 2 1 = 0) : ElementaryWordLengthLE 1 g := by
  have hdet : (mat g).det = 1 := g.2
  simp only [det_fin_three, h00, h01, h02, h10, h20, h11, h21] at hdet
  have h22 : (mat g) 2 2 = 1 := by linear_combination hdet
  refine wordLength_of_left 1 2 (-(mat g) 1 2) ?_
  have e : elementary 1 2 (-(mat g) 1 2) * g = 1 := by
    refine ext_entries fun a b => ?_
    rw [elementary_mul_apply, SpecialLinearGroup.coe_one, Matrix.one_apply]
    fin_cases a <;> fin_cases b <;> simp [h00, h01, h02, h10, h20, h11, h21, h22]
  rw [e]
  exact wordLength_one

theorem wordLength_pivot (g : SL₃) (h00 : (mat g) 0 0 = 1) (h01 : (mat g) 0 1 = 0)
    (h02 : (mat g) 0 2 = 0) (h10 : (mat g) 1 0 = 0) (h20 : (mat g) 2 0 = 0)
    (h11 : (mat g) 1 1 = 1) : ElementaryWordLengthLE 2 g := by
  refine wordLength_of_left 2 1 (-(mat g) 2 1) (wordLength_final _ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · rw [elementary_mul_apply_of_ne 2 1 0 0 (by decide), h00]
  · rw [elementary_mul_apply_of_ne 2 1 0 1 (by decide), h01]
  · rw [elementary_mul_apply_of_ne 2 1 0 2 (by decide), h02]
  · rw [elementary_mul_apply_of_ne 2 1 1 0 (by decide), h10]
  · rw [elementary_mul_apply_row 2 1 0 (by decide), h20, h10]
    ring
  · rw [elementary_mul_apply_of_ne 2 1 1 1 (by decide), h11]
  · rw [elementary_mul_apply_row 2 1 1 (by decide), h11]
    ring

theorem wordLength_corner_of_ne (g : SL₃) (h00 : (mat g) 0 0 = 1) (h01 : (mat g) 0 1 = 0)
    (h02 : (mat g) 0 2 = 0) (h10 : (mat g) 1 0 = 0) (h20 : (mat g) 2 0 = 0)
    (h21 : (mat g) 2 1 ≠ 0) : ElementaryWordLengthLE 3 g := by
  refine wordLength_of_left 1 2 ((1 - (mat g) 1 1) / (mat g) 2 1)
    (wordLength_pivot _ ?_ ?_ ?_ ?_ ?_ ?_)
  · rw [elementary_mul_apply_of_ne 1 2 0 0 (by decide), h00]
  · rw [elementary_mul_apply_of_ne 1 2 0 1 (by decide), h01]
  · rw [elementary_mul_apply_of_ne 1 2 0 2 (by decide), h02]
  · rw [elementary_mul_apply_row 1 2 0 (by decide), h10, h20]
    ring
  · rw [elementary_mul_apply_of_ne 1 2 2 0 (by decide), h20]
  · rw [elementary_mul_apply_row 1 2 1 (by decide), div_mul_cancel₀ _ h21]
    ring

theorem wordLength_corner (g : SL₃) (h00 : (mat g) 0 0 = 1) (h01 : (mat g) 0 1 = 0)
    (h02 : (mat g) 0 2 = 0) (h10 : (mat g) 1 0 = 0) (h20 : (mat g) 2 0 = 0) :
    ElementaryWordLengthLE 4 g := by
  by_cases h21 : (mat g) 2 1 = 0
  · have hdet : (mat g).det = 1 := g.2
    simp only [det_fin_three, h00, h01, h02, h10, h20, h21] at hdet
    have h11 : (mat g) 1 1 ≠ 0 := by
      intro h
      rw [h] at hdet
      simp at hdet
    refine wordLength_of_left 2 1 1 (wordLength_corner_of_ne _ ?_ ?_ ?_ ?_ ?_ ?_)
    · rw [elementary_mul_apply_of_ne 2 1 0 0 (by decide), h00]
    · rw [elementary_mul_apply_of_ne 2 1 0 1 (by decide), h01]
    · rw [elementary_mul_apply_of_ne 2 1 0 2 (by decide), h02]
    · rw [elementary_mul_apply_of_ne 2 1 1 0 (by decide), h10]
    · rw [elementary_mul_apply_row 2 1 0 (by decide), h20, h10]
      ring
    · rw [elementary_mul_apply_row 2 1 1 (by decide), h21, one_mul, zero_add]
      exact h11
  · exact wordLength_mono (by norm_num) (wordLength_corner_of_ne g h00 h01 h02 h10 h20 h21)

theorem wordLength_column (g : SL₃) (h00 : (mat g) 0 0 = 1) (h10 : (mat g) 1 0 = 0)
    (h20 : (mat g) 2 0 = 0) : ElementaryWordLengthLE 6 g := by
  refine wordLength_of_right 0 1 (-(mat g) 0 1) (wordLength_of_right 0 2 (-(mat g) 0 2)
    (wordLength_corner _ ?_ ?_ ?_ ?_ ?_))
  · rw [mul_elementary_apply_of_ne 0 2 0 0 (by decide),
      mul_elementary_apply_of_ne 0 1 0 0 (by decide), h00]
  · rw [mul_elementary_apply_of_ne 0 2 0 1 (by decide),
      mul_elementary_apply_column 0 1 0 (by decide), h00]
    ring
  · rw [mul_elementary_apply_column 0 2 0 (by decide),
      mul_elementary_apply_of_ne 0 1 0 2 (by decide),
      mul_elementary_apply_of_ne 0 1 0 0 (by decide), h00]
    ring
  · rw [mul_elementary_apply_of_ne 0 2 1 0 (by decide),
      mul_elementary_apply_of_ne 0 1 1 0 (by decide), h10]
  · rw [mul_elementary_apply_of_ne 0 2 2 0 (by decide),
      mul_elementary_apply_of_ne 0 1 2 0 (by decide), h20]

theorem wordLength_of_ne_zero (g : SL₃) (h10 : (mat g) 1 0 ≠ 0) :
    ElementaryWordLengthLE 9 g := by
  obtain ⟨s, hs⟩ : ∃ s : ZMod p, s = (1 - (mat g) 0 0) / (mat g) 1 0 := ⟨_, rfl⟩
  have a00 : (mat (elementary 0 1 s * g)) 0 0 = 1 := by
    rw [elementary_mul_apply_row 0 1 0 (by decide), hs, div_mul_cancel₀ _ h10]
    ring
  have a10 : (mat (elementary 0 1 s * g)) 1 0 = (mat g) 1 0 :=
    elementary_mul_apply_of_ne 0 1 1 0 (by decide)
  have a20 : (mat (elementary 0 1 s * g)) 2 0 = (mat g) 2 0 :=
    elementary_mul_apply_of_ne 0 1 2 0 (by decide)
  have b00 : (mat (elementary 1 0 (-(mat g) 1 0) * (elementary 0 1 s * g))) 0 0 = 1 := by
    rw [elementary_mul_apply_of_ne 1 0 0 0 (by decide), a00]
  have b10 : (mat (elementary 1 0 (-(mat g) 1 0) * (elementary 0 1 s * g))) 1 0 = 0 := by
    rw [elementary_mul_apply_row 1 0 0 (by decide), a10, a00]
    ring
  have b20 : (mat (elementary 1 0 (-(mat g) 1 0) * (elementary 0 1 s * g))) 2 0 =
      (mat g) 2 0 := by
    rw [elementary_mul_apply_of_ne 1 0 2 0 (by decide), a20]
  refine wordLength_of_left 0 1 s (wordLength_of_left 1 0 (-(mat g) 1 0)
    (wordLength_of_left 2 0 (-(mat g) 2 0) (wordLength_column _ ?_ ?_ ?_)))
  · rw [elementary_mul_apply_of_ne 2 0 0 0 (by decide), b00]
  · rw [elementary_mul_apply_of_ne 2 0 1 0 (by decide), b10]
  · rw [elementary_mul_apply_row 2 0 0 (by decide), b20, b00]
    ring

theorem wordLength_le_ten (g : SL₃) : ElementaryWordLengthLE 10 g := by
  by_cases h10 : (mat g) 1 0 = 0
  · by_cases h20 : (mat g) 2 0 = 0
    · have hdet : (mat g).det = 1 := g.2
      have h00 : (mat g) 0 0 ≠ 0 := by
        intro h
        simp only [det_fin_three, h, h10, h20] at hdet
        simp at hdet
      refine wordLength_of_left 1 0 1 (wordLength_of_ne_zero _ ?_)
      rw [elementary_mul_apply_row 1 0 0 (by decide), h10, one_mul, zero_add]
      exact h00
    · refine wordLength_of_left 1 2 1 (wordLength_of_ne_zero _ ?_)
      rw [elementary_mul_apply_row 1 2 0 (by decide), h10, one_mul, zero_add]
      exact h20
  · exact wordLength_mono (by norm_num) (wordLength_of_ne_zero g h10)

end B0116
