module

public import B0174.Linear.Basic
public import Mathlib.LinearAlgebra.Matrix.Transvection
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FinCases

@[expose] public section

namespace B0174

open Matrix Statements

section Ring

variable {R : Type*} [CommRing R]

def elementarySL (i j : Fin 3) (t : R) : Matrix.SpecialLinearGroup (Fin 3) R :=
  if h : i = j then 1 else ⟨transvection i j t, det_transvection_of_ne i j h t⟩

theorem coe_elementarySL {i j : Fin 3} (h : i ≠ j) (t : R) :
    ((elementarySL i j t : Matrix.SpecialLinearGroup (Fin 3) R) : Matrix (Fin 3) (Fin 3) R) =
      transvection i j t := by
  simp [elementarySL, h]

theorem elementarySL_add {i j : Fin 3} (h : i ≠ j) (s t : R) :
    elementarySL i j s * elementarySL i j t = elementarySL i j (s + t) := by
  apply Subtype.ext
  simp only [Matrix.SpecialLinearGroup.coe_mul, coe_elementarySL h,
    transvection_mul_transvection_same _ _ h]

theorem elementarySL_zero (i j : Fin 3) : elementarySL i j (0 : R) = 1 := by
  by_cases h : i = j
  · simp [elementarySL, h]
  · apply Subtype.ext
    simp [coe_elementarySL h]

theorem elementarySL_mul_neg {i j : Fin 3} (h : i ≠ j) (t : R) :
    elementarySL i j t * elementarySL i j (-t) = 1 := by
  rw [elementarySL_add h, add_neg_cancel, elementarySL_zero]

theorem elementarySL_comm_column {i j c : Fin 3} (hic : i ≠ c) (hjc : j ≠ c) (s t : R) :
    elementarySL j c s * elementarySL i c t = elementarySL i c t * elementarySL j c s := by
  apply Subtype.ext
  simp only [Matrix.SpecialLinearGroup.coe_mul, coe_elementarySL hic, coe_elementarySL hjc]
  simp [transvection, Matrix.add_mul, Matrix.mul_add, hic.symm, hjc.symm]
  abel

def columnHom (i j c : Fin 3) (hic : i ≠ c) (hjc : j ≠ c) :
    Multiplicative (R × R) →* Matrix.SpecialLinearGroup (Fin 3) R where
  toFun x :=
    elementarySL i c (Multiplicative.toAdd x).1 * elementarySL j c (Multiplicative.toAdd x).2
  map_one' := by simp [elementarySL_zero]
  map_mul' x y := by
    simp only [toAdd_mul, Prod.fst_add, Prod.snd_add, ← elementarySL_add hic,
      ← elementarySL_add hjc]
    simp only [mul_assoc]
    congr 1
    rw [← mul_assoc, ← mul_assoc, elementarySL_comm_column hic hjc]

theorem columnHom_apply (i j c : Fin 3) (hic : i ≠ c) (hjc : j ≠ c) (x : R × R) :
    columnHom i j c hic hjc (Multiplicative.ofAdd x) =
      elementarySL i c x.1 * elementarySL j c x.2 :=
  rfl

theorem columnHom_fst (i j c : Fin 3) (hic : i ≠ c) (hjc : j ≠ c) (t : R) :
    columnHom i j c hic hjc (Multiplicative.ofAdd (t, 0)) = elementarySL i c t := by
  rw [columnHom_apply, elementarySL_zero, mul_one]

theorem columnHom_snd (i j c : Fin 3) (hic : i ≠ c) (hjc : j ≠ c) (t : R) :
    columnHom i j c hic hjc (Multiplicative.ofAdd (0, t)) = elementarySL j c t := by
  rw [columnHom_apply, elementarySL_zero, one_mul]

theorem elementarySL_conj_fst {i j c : Fin 3} (hij : i ≠ j) (hic : i ≠ c) (hjc : j ≠ c) (t : R)
    (x : R × R) :
    elementarySL i j t * columnHom i j c hic hjc (Multiplicative.ofAdd x) =
      columnHom i j c hic hjc (Multiplicative.ofAdd (x.1 + t * x.2, x.2)) * elementarySL i j t := by
  rw [columnHom_apply, columnHom_apply]
  apply Subtype.ext
  simp only [Matrix.SpecialLinearGroup.coe_mul, coe_elementarySL hic, coe_elementarySL hjc,
    coe_elementarySL hij]
  simp [transvection, Matrix.add_mul, Matrix.mul_add, hij.symm, hic.symm, hjc.symm,
    Matrix.single_add]
  abel

theorem elementarySL_conj_snd {i j c : Fin 3} (hij : i ≠ j) (hic : i ≠ c) (hjc : j ≠ c) (t : R)
    (x : R × R) :
    elementarySL j i t * columnHom i j c hic hjc (Multiplicative.ofAdd x) =
      columnHom i j c hic hjc (Multiplicative.ofAdd (x.1, x.2 + t * x.1)) * elementarySL j i t := by
  rw [columnHom_apply, columnHom_apply]
  apply Subtype.ext
  simp only [Matrix.SpecialLinearGroup.coe_mul, coe_elementarySL hic, coe_elementarySL hjc,
    coe_elementarySL hij.symm]
  simp [transvection, Matrix.add_mul, Matrix.mul_add, hij, hjc.symm, Matrix.single_add]
  abel

theorem elementarySL_mul_apply {i j : Fin 3} (hij : i ≠ j) (t : R)
    (g : Matrix.SpecialLinearGroup (Fin 3) R) (a b : Fin 3) :
    (elementarySL i j t * g).1 a b = if a = i then g.1 a b + t * g.1 j b else g.1 a b := by
  rw [Matrix.SpecialLinearGroup.coe_mul, coe_elementarySL hij]
  split_ifs with ha
  · subst ha
    exact transvection_mul_apply_same _ _ _ _ _
  · exact transvection_mul_apply_of_ne _ _ _ _ ha _ _

theorem mul_elementarySL_apply {i j : Fin 3} (hij : i ≠ j) (t : R)
    (g : Matrix.SpecialLinearGroup (Fin 3) R) (a b : Fin 3) :
    (g * elementarySL i j t).1 a b = if b = j then g.1 a b + t * g.1 a i else g.1 a b := by
  rw [Matrix.SpecialLinearGroup.coe_mul, coe_elementarySL hij]
  split_ifs with hb
  · subst hb
    exact mul_transvection_apply_same _ _ _ _ _
  · exact mul_transvection_apply_of_ne _ _ _ _ hb _ _

end Ring

section Words

variable {p : ℕ}

theorem elemA_eq : elemA p = elementarySL 0 1 1 := by
  apply Subtype.ext
  rw [coe_elementarySL (by decide)]
  rfl

theorem cycB_mul_elementarySL_zero_one :
    cycB p * elementarySL 0 1 1 = elementarySL 1 2 1 * cycB p := by
  ext a b
  simp only [Matrix.SpecialLinearGroup.coe_mul, coe_elementarySL (show (0 : Fin 3) ≠ 1 by decide),
    coe_elementarySL (show (1 : Fin 3) ≠ 2 by decide)]
  fin_cases a <;> fin_cases b <;>
    simp [cycB, transvection, Matrix.mul_apply, Fin.sum_univ_three, Matrix.single_apply]

theorem elementarySL_zero_one_mul_cycB :
    elementarySL 0 1 1 * cycB p = cycB p * elementarySL 2 0 1 := by
  ext a b
  simp only [Matrix.SpecialLinearGroup.coe_mul, coe_elementarySL (show (0 : Fin 3) ≠ 1 by decide),
    coe_elementarySL (show (2 : Fin 3) ≠ 0 by decide)]
  fin_cases a <;> fin_cases b <;>
    simp [cycB, transvection, Matrix.mul_apply, Fin.sum_univ_three, Matrix.single_apply]

theorem elementarySL_commutator {R : Type*} [CommRing R] {i j k : Fin 3} (hij : i ≠ j)
    (hjk : j ≠ k) (hik : i ≠ k) :
    elementarySL i j (1 : R) * elementarySL j k 1 =
      elementarySL i k 1 * elementarySL j k 1 * elementarySL i j 1 := by
  apply Subtype.ext
  simp only [Matrix.SpecialLinearGroup.coe_mul, coe_elementarySL hij, coe_elementarySL hjk,
    coe_elementarySL hik]
  simp [transvection, Matrix.add_mul, Matrix.mul_add, hjk.symm, hik.symm]
  abel

end Words

section Field

variable {K : Type*} [Field K]

def IsElementaryProduct (n : ℕ) (g : Matrix.SpecialLinearGroup (Fin 3) K) : Prop :=
  ∃ l : List (Fin 3 × Fin 3 × K), l.length ≤ n ∧ (∀ x ∈ l, x.1 ≠ x.2.1) ∧
    g = (l.map fun x => elementarySL x.1 x.2.1 x.2.2).prod

theorem isElementaryProduct_one : IsElementaryProduct 0 (1 : Matrix.SpecialLinearGroup (Fin 3) K) :=
  ⟨[], le_rfl, by simp, by simp⟩

theorem IsElementaryProduct.mono {n m : ℕ} {g : Matrix.SpecialLinearGroup (Fin 3) K}
    (h : IsElementaryProduct n g) (hnm : n ≤ m) : IsElementaryProduct m g := by
  obtain ⟨l, hl, hne, he⟩ := h
  exact ⟨l, hl.trans hnm, hne, he⟩

theorem IsElementaryProduct.of_mul_left {n : ℕ} {g : Matrix.SpecialLinearGroup (Fin 3) K}
    {i j : Fin 3} (hij : i ≠ j) (t : K) (h : IsElementaryProduct n (elementarySL i j t * g)) :
    IsElementaryProduct (n + 1) g := by
  obtain ⟨l, hl, hne, he⟩ := h
  refine ⟨(i, j, -t) :: l, by simp [hl], ?_, ?_⟩
  · intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hij
    · exact hne x hx
  · rw [List.map_cons, List.prod_cons, ← he]
    simp [← mul_assoc, elementarySL_add hij, elementarySL_zero]

theorem IsElementaryProduct.of_mul_right {n : ℕ} {g : Matrix.SpecialLinearGroup (Fin 3) K}
    {i j : Fin 3} (hij : i ≠ j) (t : K) (h : IsElementaryProduct n (g * elementarySL i j t)) :
    IsElementaryProduct (n + 1) g := by
  obtain ⟨l, hl, hne, he⟩ := h
  refine ⟨l ++ [(i, j, -t)], by simp [hl], ?_, ?_⟩
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hne x hx
    · rw [List.mem_singleton.mp hx]
      exact hij
  · rw [List.map_append, List.prod_append, ← he]
    simp [mul_assoc, elementarySL_add hij, elementarySL_zero]

theorem isElementaryProduct_of_block_of_ne (g : Matrix.SpecialLinearGroup (Fin 3) K)
    (h00 : g.1 0 0 = 1) (h01 : g.1 0 1 = 0) (h02 : g.1 0 2 = 0) (h10 : g.1 1 0 = 0)
    (h20 : g.1 2 0 = 0) (h21 : g.1 2 1 ≠ 0) : IsElementaryProduct 3 g := by
  have d12 : (1 : Fin 3) ≠ 2 := by decide
  have d21 : (2 : Fin 3) ≠ 1 := by decide
  set g1 := elementarySL 1 2 ((1 - g.1 1 1) / g.1 2 1) * g with hg1
  have e1 := fun a b => elementarySL_mul_apply d12 ((1 - g.1 1 1) / g.1 2 1) g a b
  rw [← hg1] at e1
  have k00 : g1.1 0 0 = 1 := by rw [e1]; simpa using h00
  have k01 : g1.1 0 1 = 0 := by rw [e1]; simpa using h01
  have k02 : g1.1 0 2 = 0 := by rw [e1]; simpa using h02
  have k10 : g1.1 1 0 = 0 := by rw [e1]; simp [h10, h20]
  have k20 : g1.1 2 0 = 0 := by rw [e1]; simpa using h20
  have k11 : g1.1 1 1 = 1 := by
    rw [e1, ite_eq_left rfl, div_mul_cancel₀ _ h21]
    ring
  have k21 : g1.1 2 1 = g.1 2 1 := by rw [e1]; simp
  set g2 := elementarySL 2 1 (-g1.1 2 1) * g1 with hg2
  have e2 := fun a b => elementarySL_mul_apply d21 (-g1.1 2 1) g1 a b
  rw [← hg2] at e2
  have m00 : g2.1 0 0 = 1 := by rw [e2]; simpa using k00
  have m01 : g2.1 0 1 = 0 := by rw [e2]; simpa using k01
  have m02 : g2.1 0 2 = 0 := by rw [e2]; simpa using k02
  have m10 : g2.1 1 0 = 0 := by rw [e2]; simpa using k10
  have m11 : g2.1 1 1 = 1 := by rw [e2]; simpa using k11
  have m20 : g2.1 2 0 = 0 := by rw [e2]; simp [k20, k10]
  have m21 : g2.1 2 1 = 0 := by rw [e2]; simp [k11]
  have m22 : g2.1 2 2 = 1 := by
    have hd := g2.2
    rw [Matrix.det_fin_three, m00, m01, m02, m10, m11, m20, m21] at hd
    linear_combination hd
  set g3 := elementarySL 1 2 (-g2.1 1 2) * g2 with hg3
  have e3 := fun a b => elementarySL_mul_apply d12 (-g2.1 1 2) g2 a b
  rw [← hg3] at e3
  have h3 : g3 = 1 := by
    ext a b
    rw [e3]
    fin_cases a <;> fin_cases b <;> simp [m00, m01, m02, m10, m11, m20, m21, m22]
  have p3 : IsElementaryProduct 0 g3 := by rw [h3]; exact isElementaryProduct_one
  have p2 : IsElementaryProduct 1 g2 := p3.of_mul_left d12 _
  have p1 : IsElementaryProduct 2 g1 := p2.of_mul_left d21 _
  exact p1.of_mul_left d12 _

theorem isElementaryProduct_of_block (g : Matrix.SpecialLinearGroup (Fin 3) K)
    (h00 : g.1 0 0 = 1) (h01 : g.1 0 1 = 0) (h02 : g.1 0 2 = 0) (h10 : g.1 1 0 = 0)
    (h20 : g.1 2 0 = 0) : IsElementaryProduct 4 g := by
  by_cases h21 : g.1 2 1 = 0
  · have d21 : (2 : Fin 3) ≠ 1 := by decide
    have h11 : g.1 1 1 ≠ 0 := by
      intro h11
      have hd := g.2
      rw [Matrix.det_fin_three, h00, h01, h02, h10, h20, h21, h11] at hd
      simp at hd
    set g1 := elementarySL 2 1 1 * g with hg1
    have e1 := fun a b => elementarySL_mul_apply d21 (1 : K) g a b
    rw [← hg1] at e1
    have p := isElementaryProduct_of_block_of_ne g1 (by rw [e1]; simpa using h00)
      (by rw [e1]; simpa using h01) (by rw [e1]; simpa using h02) (by rw [e1]; simpa using h10)
      (by rw [e1]; simp [h20, h10]) (by rw [e1]; simp [h21, h11])
    exact p.of_mul_left d21 _
  · exact (isElementaryProduct_of_block_of_ne g h00 h01 h02 h10 h20 h21).mono (by norm_num)

theorem isElementaryProduct_of_column (g : Matrix.SpecialLinearGroup (Fin 3) K)
    (h00 : g.1 0 0 = 1) (h10 : g.1 1 0 = 0) (h20 : g.1 2 0 = 0) : IsElementaryProduct 6 g := by
  have d01 : (0 : Fin 3) ≠ 1 := by decide
  have d02 : (0 : Fin 3) ≠ 2 := by decide
  set g1 := g * elementarySL 0 1 (-g.1 0 1) with hg1
  have e1 := fun a b => mul_elementarySL_apply d01 (-g.1 0 1) g a b
  rw [← hg1] at e1
  set g2 := g1 * elementarySL 0 2 (-g1.1 0 2) with hg2
  have e2 := fun a b => mul_elementarySL_apply d02 (-g1.1 0 2) g1 a b
  rw [← hg2] at e2
  have k00 : g1.1 0 0 = 1 := by rw [e1]; simpa using h00
  have k10 : g1.1 1 0 = 0 := by rw [e1]; simpa using h10
  have k20 : g1.1 2 0 = 0 := by rw [e1]; simpa using h20
  have k01 : g1.1 0 1 = 0 := by rw [e1]; simp [h00]
  have p := isElementaryProduct_of_block g2 (by rw [e2]; simpa using k00)
    (by rw [e2]; simpa using k01) (by rw [e2]; simp [k00]) (by rw [e2]; simpa using k10)
    (by rw [e2]; simpa using k20)
  exact (p.of_mul_right d02 _).of_mul_right d01 _

theorem isElementaryProduct_of_corner (g : Matrix.SpecialLinearGroup (Fin 3) K)
    (h00 : g.1 0 0 = 1) : IsElementaryProduct 8 g := by
  have d10 : (1 : Fin 3) ≠ 0 := by decide
  have d20 : (2 : Fin 3) ≠ 0 := by decide
  set g1 := elementarySL 1 0 (-g.1 1 0) * g with hg1
  have e1 := fun a b => elementarySL_mul_apply d10 (-g.1 1 0) g a b
  rw [← hg1] at e1
  set g2 := elementarySL 2 0 (-g1.1 2 0) * g1 with hg2
  have e2 := fun a b => elementarySL_mul_apply d20 (-g1.1 2 0) g1 a b
  rw [← hg2] at e2
  have k00 : g1.1 0 0 = 1 := by rw [e1]; simpa using h00
  have k10 : g1.1 1 0 = 0 := by rw [e1]; simp [h00]
  have p := isElementaryProduct_of_column g2 (by rw [e2]; simpa using k00)
    (by rw [e2]; simpa using k10) (by rw [e2]; simp [k00])
  exact (p.of_mul_left d20 _).of_mul_left d10 _

theorem isElementaryProduct_of_ne (g : Matrix.SpecialLinearGroup (Fin 3) K)
    (h10 : g.1 1 0 ≠ 0) : IsElementaryProduct 9 g := by
  have d01 : (0 : Fin 3) ≠ 1 := by decide
  set g1 := elementarySL 0 1 ((1 - g.1 0 0) / g.1 1 0) * g with hg1
  have e1 := fun a b => elementarySL_mul_apply d01 ((1 - g.1 0 0) / g.1 1 0) g a b
  rw [← hg1] at e1
  have p := isElementaryProduct_of_corner g1 (by
    rw [e1, ite_eq_left rfl, div_mul_cancel₀ _ h10]
    ring)
  exact p.of_mul_left d01 _

theorem isElementaryProduct_ten (g : Matrix.SpecialLinearGroup (Fin 3) K) :
    IsElementaryProduct 10 g := by
  by_cases h10 : g.1 1 0 = 0
  · by_cases h00 : g.1 0 0 = 0
    · have h20 : g.1 2 0 ≠ 0 := by
        intro h20
        have hd := g.2
        rw [Matrix.det_fin_three, h00, h10, h20] at hd
        simp at hd
      have d12 : (1 : Fin 3) ≠ 2 := by decide
      have p := isElementaryProduct_of_ne (elementarySL 1 2 1 * g) (by
        rw [elementarySL_mul_apply d12]
        simpa [h10] using h20)
      exact p.of_mul_left d12 _
    · have d10 : (1 : Fin 3) ≠ 0 := by decide
      have p := isElementaryProduct_of_ne (elementarySL 1 0 1 * g) (by
        rw [elementarySL_mul_apply d10]
        simpa [h10] using h00)
      exact p.of_mul_left d10 _
  · exact (isElementaryProduct_of_ne g h10).mono (by norm_num)

end Field

end B0174
