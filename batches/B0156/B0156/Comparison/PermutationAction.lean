module

public import B0156.Basic.LocalTerm
public import B0156.Comparison.PermutationList
public import Mathlib.Tactic.FinCases

@[expose] public section

namespace B0156

open Matrix Equiv Finset

variable {n : ℕ}

lemma mem_finsetCongr (σ : Perm (Fin n)) (V : Config n) (x : Fin n) :
    x ∈ σ.finsetCongr V ↔ σ⁻¹ x ∈ V := by
  rw [Equiv.finsetCongr_apply, Finset.mem_map_equiv]
  rfl

lemma finsetCongr_mul (σ τ : Perm (Fin n)) (V : Config n) :
    (σ * τ).finsetCongr V = σ.finsetCongr (τ.finsetCongr V) := by
  ext x
  rw [mem_finsetCongr, mem_finsetCongr, mem_finsetCongr, _root_.mul_inv_rev, Perm.mul_apply]

lemma finsetCongr_one (V : Config n) : (1 : Perm (Fin n)).finsetCongr V = V := by
  ext x
  rw [mem_finsetCongr, inv_one, Perm.one_apply]

lemma eq_finsetCongr_iff (σ : Perm (Fin n)) (U V : Config n) :
    V = σ.finsetCongr U ↔ U = σ⁻¹.finsetCongr V := by
  constructor
  · rintro rfl
    rw [← finsetCongr_mul, inv_mul_cancel, finsetCongr_one]
  · rintro rfl
    rw [← finsetCongr_mul, mul_inv_cancel, finsetCongr_one]

def permOperator : Perm (Fin n) →* Operator n where
  toFun σ := Matrix.of fun U V => if U = σ.finsetCongr V then (1 : ℂ) else 0
  map_one' := by
    ext U V
    simp only [of_apply, finsetCongr_one, Matrix.one_apply]
  map_mul' σ τ := by
    ext U W
    simp only [of_apply, Matrix.mul_apply]
    rw [Finset.sum_eq_single (τ.finsetCongr W)]
    · rw [finsetCongr_mul]
      simp
    · intro V _ hV
      simp only [hV, ↓reduceIte, mul_zero]
    · intro h
      exact absurd (mem_univ _) h

lemma permOperator_apply (σ : Perm (Fin n)) (U V : Config n) :
    permOperator σ U V = if U = σ.finsetCongr V then 1 else 0 := rfl

lemma isUnitaryRepresentation_permOperator :
    IsUnitaryRepresentation (permOperator (n := n)) := by
  intro σ
  ext U V
  rw [conjTranspose_apply, permOperator_apply, permOperator_apply]
  by_cases h : V = σ.finsetCongr U
  · rw [ite_eq_left h, ite_eq_left ((eq_finsetCongr_iff σ U V).mp h)]
    simp
  · rw [ite_eq_right h, ite_eq_right fun h' => h ((eq_finsetCongr_iff σ U V).mpr h')]
    simp

lemma mem_swap_finsetCongr {i j : Fin n} (V : Config n) (x : Fin n) :
    x ∈ (swap i j).finsetCongr V ↔ swap i j x ∈ V := by
  simp [Equiv.finsetCongr_apply, Finset.mem_map_equiv, Equiv.symm_swap]

lemma sdiff_pair_eq_iff {i j : Fin n} {U V : Config n} :
    U \ {i, j} = V \ {i, j} ↔ ∀ x, x ≠ i → x ≠ j → (x ∈ U ↔ x ∈ V) := by
  constructor
  · intro h x hi hj
    have := congrArg (fun S => x ∈ S) h
    simpa [hi, hj] using this
  · intro h
    ext x
    simp only [mem_sdiff, mem_insert, mem_singleton, not_or]
    constructor
    · rintro ⟨hx, hi, hj⟩
      exact ⟨(h x hi hj).mp hx, hi, hj⟩
    · rintro ⟨hx, hi, hj⟩
      exact ⟨(h x hi hj).mpr hx, hi, hj⟩

lemma bit_eq_bit_iff_mem {U V : Config n} {i j : Fin n} : bit U i = bit V j ↔ (i ∈ U ↔ j ∈ V) := by
  unfold bit
  split_ifs <;> simp_all

lemma eq_iff_bits {i j : Fin n} {U V : Config n} :
    U = V ↔ U \ {i, j} = V \ {i, j} ∧ bit U i = bit V i ∧ bit U j = bit V j := by
  constructor
  · rintro rfl
    exact ⟨rfl, rfl, rfl⟩
  · rintro ⟨h, hi, hj⟩
    rw [sdiff_pair_eq_iff] at h
    rw [bit_eq_bit_iff_mem] at hi hj
    ext x
    by_cases hxi : x = i
    · rw [hxi]
      exact hi
    · by_cases hxj : x = j
      · rw [hxj]
        exact hj
      · exact h x hxi hxj

lemma eq_swap_iff_bits {i j : Fin n} {U V : Config n} :
    U = (swap i j).finsetCongr V ↔
      U \ {i, j} = V \ {i, j} ∧ bit U i = bit V j ∧ bit U j = bit V i := by
  rw [eq_iff_bits (i := i) (j := j) (U := U) (V := (swap i j).finsetCongr V)]
  have h1 : bit ((swap i j).finsetCongr V) i = bit V j := by
    rw [bit_eq_bit_iff_mem, mem_swap_finsetCongr, swap_apply_left]
  have h2 : bit ((swap i j).finsetCongr V) j = bit V i := by
    rw [bit_eq_bit_iff_mem, mem_swap_finsetCongr, swap_apply_right]
  have h3 : (swap i j).finsetCongr V \ {i, j} = V \ {i, j} := by
    rw [sdiff_pair_eq_iff]
    intro x hi hj
    rw [mem_swap_finsetCongr, swap_apply_of_ne_of_ne hi hj]
  rw [h1, h2, h3]

lemma exchange_matrix_eq {s : Fin n → ℝ} {i j : Fin n} (hi : s i = 1) (hj : s j = 1)
    (a b : Fin 2 × Fin 2) :
    vecMulVec (exchangeVector s i j) (star (exchangeVector s i j)) a b =
      (if a = b then 1 else 0) - if a = (b.2, b.1) then 1 else 0 := by
  simp only [vecMulVec_apply, Pi.star_apply, exchangeVector, hi, hj, Complex.ofReal_one]
  obtain ⟨a1, a2⟩ := a
  obtain ⟨b1, b2⟩ := b
  fin_cases a1 <;> fin_cases a2 <;> fin_cases b1 <;> fin_cases b2 <;> simp

lemma localTerm_exchange_eq {s : Fin n → ℝ} {i j : Fin n} (hi : s i = 1)
    (hj : s j = 1) :
    localTerm (vecMulVec (exchangeVector s i j) (star (exchangeVector s i j))) i j =
      1 - permOperator (swap i j) := by
  ext U V
  rw [localTerm_apply, Matrix.sub_apply, Matrix.one_apply, permOperator_apply]
  by_cases h : U \ {i, j} = V \ {i, j}
  · rw [ite_eq_left h, exchange_matrix_eq hi hj]
    have e1 : (U = V) ↔ ((bit U i, bit U j) = (bit V i, bit V j)) := by
      rw [eq_iff_bits (i := i) (j := j) (U := U) (V := V), Prod.mk.injEq]
      exact ⟨fun h' => h'.2, fun h' => ⟨h, h'⟩⟩
    have e2 : (U = (swap i j).finsetCongr V) ↔
        ((bit U i, bit U j) = ((bit V i, bit V j).2, (bit V i, bit V j).1)) := by
      rw [eq_swap_iff_bits, Prod.mk.injEq]
      exact ⟨fun h' => h'.2, fun h' => ⟨h, h'⟩⟩
    simp only [e1, e2]
  · rw [ite_eq_right h]
    have e1 : U ≠ V := fun h' => h (by rw [h'])
    have e2 : U ≠ (swap i j).finsetCongr V := fun h' => h (eq_swap_iff_bits.mp h').1
    rw [ite_eq_right e1, ite_eq_right e2, sub_zero]

end B0156
