module

public import Mathlib.LinearAlgebra.Matrix.Determinant.TotallyUnimodular
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

@[expose] public section

namespace B0174

open Matrix Finset

theorem mem_range_signType_iff (x : ℤ) : x ∈ Set.range SignType.cast ↔ |x| ≤ 1 := by
  constructor
  · rintro ⟨t, rfl⟩
    cases t <;> simp
  · intro h
    have h1 := abs_le.mp h
    rcases (show x = -1 ∨ x = 0 ∨ x = 1 by omega) with rfl | rfl | rfl
    · exact ⟨-1, by simp⟩
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩

theorem isTotallyUnimodular_of_pivot {m n : Type*} (A : Matrix m n ℤ)
    (h : ∀ (k : ℕ) (f : Fin (k + 1) → m) (g : Fin (k + 1) → n), f.Injective → g.Injective →
      (A.submatrix f g).det = 0 ∨
      (∃ i c, |A (f i) (g c)| = 1 ∧ ∀ c', c' ≠ c → A (f i) (g c') = 0) ∨
      (∃ i c, |A (f i) (g c)| = 1 ∧ ∀ i', i' ≠ i → A (f i') (g c) = 0)) :
    A.IsTotallyUnimodular := by
  intro k
  induction k with
  | zero =>
    intro f g _ _
    rw [mem_range_signType_iff, det_fin_zero]
    simp
  | succ k ih =>
    intro f g hf hg
    rw [mem_range_signType_iff]
    rcases h k f g hf hg with h0 | ⟨i, c, hic, hrow⟩ | ⟨i, c, hic, hcol⟩
    · rw [h0]
      simp
    · rw [det_succ_row _ i, Finset.sum_eq_single c]
      · have hm := ih (f ∘ i.succAbove) (g ∘ c.succAbove) (hf.comp Fin.succAbove_right_injective)
          (hg.comp Fin.succAbove_right_injective)
        rw [mem_range_signType_iff] at hm
        rw [submatrix_submatrix]
        simp only [submatrix_apply, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, hic]
        exact hm
      · intro c' _ hc'
        simp [hrow c' hc']
      · intro hc
        exact absurd (Finset.mem_univ c) hc
    · rw [det_succ_column _ c, Finset.sum_eq_single i]
      · have hm := ih (f ∘ i.succAbove) (g ∘ c.succAbove) (hf.comp Fin.succAbove_right_injective)
          (hg.comp Fin.succAbove_right_injective)
        rw [mem_range_signType_iff] at hm
        rw [submatrix_submatrix]
        simp only [submatrix_apply, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, hic]
        exact hm
      · intro i' _ hi'
        simp [hcol i' hi']
      · intro hi
        exact absurd (Finset.mem_univ i) hi

theorem isTotallyUnimodular_of_columns {m n : Type*} (A : Matrix m n ℤ)
    (h01 : ∀ i j, A i j = 0 ∨ A i j = 1 ∨ A i j = -1)
    (hpos : ∀ j i i', A i j = 1 → A i' j = 1 → i = i')
    (hneg : ∀ j i i', A i j = -1 → A i' j = -1 → i = i') : A.IsTotallyUnimodular := by
  refine isTotallyUnimodular_of_pivot A fun k f g hf hg => ?_
  by_cases hcol : ∃ c, ∀ i i', A (f i) (g c) ≠ 0 → A (f i') (g c) ≠ 0 → i = i'
  · obtain ⟨c, hc⟩ := hcol
    by_cases hz : ∀ i, A (f i) (g c) = 0
    · left
      exact det_eq_zero_of_column_eq_zero c fun i => hz i
    · push Not at hz
      obtain ⟨i, hi⟩ := hz
      right
      right
      refine ⟨i, c, ?_, fun i' hi' => ?_⟩
      · rcases h01 (f i) (g c) with h | h | h
        · exact absurd h hi
        · rw [h]; rfl
        · rw [h]; rfl
      · by_contra hne
        exact hi' (hc i' i hne hi)
  · left
    push Not at hcol
    refine (exists_vecMul_eq_zero_iff (M := A.submatrix f g)).mp
      ⟨fun _ => 1, fun h1 => one_ne_zero (congrFun h1 0), ?_⟩
    funext c
    obtain ⟨i, i', hi, hi', hii'⟩ := hcol c
    have hval : ∀ a b, a ≠ b → A (f a) (g c) ≠ 0 → A (f b) (g c) ≠ 0 →
        A (f a) (g c) + A (f b) (g c) = 0 := by
      intro a b hab ha hb
      rcases h01 (f a) (g c) with h | h | h
      · exact absurd h ha
      · rcases h01 (f b) (g c) with h' | h' | h'
        · exact absurd h' hb
        · exact absurd (hf (hpos _ _ _ h h')) hab
        · rw [h, h']; rfl
      · rcases h01 (f b) (g c) with h' | h' | h'
        · exact absurd h' hb
        · rw [h, h']; rfl
        · exact absurd (hf (hneg _ _ _ h h')) hab
    have hrest : ∀ x, x ≠ i ∧ x ≠ i' → A (f x) (g c) = 0 := by
      rintro x ⟨hx, hx'⟩
      by_contra hne
      have e1 := hval x i hx hne hi
      have e2 := hval x i' hx' hne hi'
      have e3 := hval i i' hii' hi hi'
      rcases h01 (f x) (g c) with h | h | h
      · exact hne h
      · omega
      · omega
    simp only [vecMul, dotProduct, one_mul, submatrix_apply, Pi.zero_apply]
    rw [Fintype.sum_eq_add i i' hii' hrest]
    exact hval i i' hii' hi hi'

theorem isTotallyUnimodular_of_laminar {m n : Type*} (A : Matrix m n ℤ)
    (h01 : ∀ i j, A i j = 0 ∨ A i j = 1)
    (hlam : ∀ i i', (∀ j, A i j = 1 → A i' j = 1) ∨ (∀ j, A i' j = 1 → A i j = 1) ∨
      (∀ j, A i j = 1 → A i' j = 0)) : A.IsTotallyUnimodular := by
  classical
  refine isTotallyUnimodular_of_pivot A fun k f g hf hg => ?_
  set S : Fin (k + 1) → Finset (Fin (k + 1)) :=
    fun i => Finset.univ.filter fun c => A (f i) (g c) = 1 with hS
  obtain ⟨r, -, hr⟩ := Finset.exists_min_image Finset.univ (fun i => (S i).card)
    Finset.univ_nonempty
  have hmem : ∀ i c, c ∈ S i ↔ A (f i) (g c) = 1 := fun i c => by simp [hS]
  have hzero : ∀ i c, c ∉ S i → A (f i) (g c) = 0 := fun i c hc => by
    rcases h01 (f i) (g c) with h | h
    · exact h
    · exact absurd ((hmem i c).mpr h) hc
  rcases Nat.lt_or_ge (S r).card 2 with hlt | hge
  · rcases Nat.lt_or_ge (S r).card 1 with h0 | h1
    · left
      refine det_eq_zero_of_row_eq_zero r fun c => ?_
      have : S r = ∅ := Finset.card_eq_zero.mp (by omega : (S r).card = 0)
      exact hzero r c (by rw [this]; exact Finset.notMem_empty c)
    · obtain ⟨c, hc⟩ := Finset.card_eq_one.mp (by omega : (S r).card = 1)
      right
      left
      refine ⟨r, c, ?_, fun c' hc' => hzero r c' (by rw [hc]; simpa using hc')⟩
      rw [(hmem r c).mp (by rw [hc]; exact Finset.mem_singleton_self c)]
      rfl
  · left
    obtain ⟨c, hc, c', hc', hcc'⟩ := Finset.one_lt_card.mp hge
    refine det_zero_of_column_eq hcc' fun i => ?_
    simp only [submatrix_apply]
    rcases hlam (f r) (f i) with hsub | hsup | hdis
    · rw [hsub _ ((hmem r c).mp hc), hsub _ ((hmem r c').mp hc')]
    · have hsub' : S i ⊆ S r := fun x hx => (hmem r x).mpr (hsup _ ((hmem i x).mp hx))
      have heq := Finset.eq_of_subset_of_card_le hsub' (hr i (Finset.mem_univ i))
      rw [← heq] at hc hc'
      rw [(hmem i c).mp hc, (hmem i c').mp hc']
    · rw [hdis _ ((hmem r c).mp hc), hdis _ ((hmem r c').mp hc')]

theorem IsTotallyUnimodular.diagonal_mul_mul_diagonal {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {A : Matrix m n ℤ} (hA : A.IsTotallyUnimodular) (d : m → ℤ)
    (e : n → ℤ) (hd : ∀ i, |d i| = 1) (he : ∀ j, |e j| = 1) :
    (diagonal d * A * diagonal e).IsTotallyUnimodular := by
  intro k f g hf hg
  have hsub : (diagonal d * A * diagonal e).submatrix f g =
      diagonal (d ∘ f) * A.submatrix f g * diagonal (e ∘ g) := by
    ext a b
    simp [diagonal_mul, mul_diagonal]
  have hA' := hA k f g hf hg
  rw [mem_range_signType_iff] at hA' ⊢
  rw [hsub, det_mul, det_mul, det_diagonal, det_diagonal, abs_mul, abs_mul,
    Finset.abs_prod, Finset.abs_prod]
  simp only [Function.comp_apply, hd, he, Finset.prod_const_one, one_mul, mul_one]
  exact hA'

end B0174
