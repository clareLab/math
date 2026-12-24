module

public import B0034.Basic.Monomial
public import Mathlib.Data.Fintype.Pi

@[expose] public section

namespace B0092

open Finset Matrix B0034 B0034.Statements

variable {n : ℕ}

def monomialMatrix {R : Type*} [Zero R] (τ : Equiv.Perm (Fin n)) (c : Fin n → R) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j => if i = τ j then c j else 0

section Semiring

variable {R : Type*} [Semiring R]

theorem monomialMatrix_mul (τ ρ : Equiv.Perm (Fin n)) (a b : Fin n → R) :
    monomialMatrix τ a * monomialMatrix ρ b =
      monomialMatrix (τ * ρ) fun l => a (ρ l) * b l := by
  ext i l
  rw [Matrix.mul_apply, Finset.sum_eq_single (ρ l)]
  · by_cases h : i = τ (ρ l) <;> simp [monomialMatrix, h]
  · intro j _ hj
    simp [monomialMatrix, hj]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem monomialMatrix_one : monomialMatrix (1 : Equiv.Perm (Fin n)) (fun _ => (1 : R)) = 1 := by
  ext i j
  by_cases h : i = j <;> simp [monomialMatrix, Matrix.one_apply, h]

theorem monomialMatrix_map {S : Type*} [Semiring S] (f : R →+* S) (τ : Equiv.Perm (Fin n))
    (c : Fin n → R) : (monomialMatrix τ c).map f = monomialMatrix τ fun j => f (c j) := by
  ext i j
  by_cases h : i = τ j <;> simp [monomialMatrix, h]

end Semiring

variable {K : Type*} [Field K]

theorem isMonomial_monomialMatrix (τ : Equiv.Perm (Fin n)) (c : Fin n → K)
    (hc : ∀ j, c j ≠ 0) : IsMonomial (monomialMatrix τ c) := by
  refine isMonomial_of_perm τ⁻¹ (fun i => c (τ⁻¹ i)) (fun i => hc _) _ fun i j => ?_
  by_cases h : i = τ j
  · subst h
    simp [monomialMatrix]
  · have h' : j ≠ τ.symm i := fun h' => h (by rw [h']; simp)
    simp [monomialMatrix, h, h']

theorem exists_monomialMatrix {P : Matrix (Fin n) (Fin n) K} (hP : IsMonomial P) :
    ∃ (τ : Equiv.Perm (Fin n)) (c : Fin n → K), (∀ j, c j ≠ 0) ∧ P = monomialMatrix τ c := by
  obtain ⟨σ, w, hw, hPw⟩ := exists_perm_of_isMonomial hP
  refine ⟨σ⁻¹, fun j => w (σ⁻¹ j), fun j => hw _, ?_⟩
  ext i j
  rw [hPw]
  by_cases h : j = σ i
  · subst h
    simp [monomialMatrix]
  · have h' : i ≠ σ.symm j := fun h' => h (by rw [h']; simp)
    simp [monomialMatrix, h, h']

theorem monomialMatrix_col_eq_iff {τ ρ : Equiv.Perm (Fin n)} {a b : Fin n → K} {l : Fin n}
    (ha : a l ≠ 0) : (∀ i, monomialMatrix τ a i l = monomialMatrix ρ b i l) ↔
      τ l = ρ l ∧ a l = b l := by
  constructor
  · intro h
    have h1 := h (τ l)
    by_cases hτ : τ l = ρ l
    · simp [monomialMatrix, hτ] at h1
      exact ⟨hτ, h1⟩
    · simp [monomialMatrix, hτ, ha] at h1
  · rintro ⟨h1, h2⟩ i
    simp [monomialMatrix, h1, h2]

def differingColumns {R : Type*} [DecidableEq R] (X Y : Matrix (Fin n) (Fin n) R) :
    Finset (Fin n) :=
  univ.filter fun j => ∃ i, X i j ≠ Y i j

theorem mem_differingColumns {R : Type*} [DecidableEq R] (X Y : Matrix (Fin n) (Fin n) R)
    (j : Fin n) : j ∈ differingColumns X Y ↔ ∃ i, X i j ≠ Y i j := by
  simp [differingColumns]

theorem mem_differingColumns_monomialMatrix [DecidableEq K] {τ ρ : Equiv.Perm (Fin n)}
    {a b : Fin n → K} {l : Fin n} (ha : a l ≠ 0) :
    l ∈ differingColumns (monomialMatrix τ a) (monomialMatrix ρ b) ↔
      ¬ (τ l = ρ l ∧ a l = b l) := by
  rw [mem_differingColumns, ← monomialMatrix_col_eq_iff ha, not_forall]

theorem rank_sub_le_card_differingColumns [DecidableEq K] (X Y : Matrix (Fin n) (Fin n) K) :
    (X - Y).rank ≤ (differingColumns X Y).card := by
  refine rank_le_of_zero_cols (X - Y) _ fun j hj i => ?_
  rw [mem_differingColumns, not_exists] at hj
  rw [Matrix.sub_apply]
  exact sub_eq_zero.mpr (not_not.mp (hj i))

theorem card_le_rank_of_pivots {m l : Type*} [Fintype m] [Fintype l] (M : Matrix m l K)
    (C : Finset l) (r : l → m) (hdiag : ∀ c ∈ C, M (r c) c ≠ 0)
    (hoff : ∀ c ∈ C, ∀ c' ∈ C, c ≠ c' → M (r c') c = 0) : C.card ≤ M.rank := by
  classical
  have hli : LinearIndependent K fun c : C => Mᵀ c := by
    rw [Fintype.linearIndependent_iff]
    intro g hg c
    have h := congrFun hg (r c)
    rw [Finset.sum_apply, Finset.sum_eq_single c] at h
    · simp only [Pi.smul_apply, smul_eq_mul, Matrix.transpose_apply, Pi.zero_apply] at h
      exact (mul_eq_zero.mp h).resolve_right (hdiag c c.2)
    · intro c' _ hc'
      simp only [Pi.smul_apply, smul_eq_mul, Matrix.transpose_apply]
      rw [hoff c' c'.2 c c.2 fun h => hc' (Subtype.ext h), mul_zero]
    · intro h
      exact absurd (Finset.mem_univ c) h
  rw [Matrix.rank_eq_finrank_span_cols, ← Fintype.card_coe C, ← finrank_span_eq_card hli]
  refine Submodule.finrank_mono (Submodule.span_mono ?_)
  rintro _ ⟨c, rfl⟩
  exact ⟨c.1, rfl⟩

theorem card_differingColumns_le_three_mul_rank [DecidableEq K] (τ ρ : Equiv.Perm (Fin n))
    (a b : Fin n → K) (ha : ∀ j, a j ≠ 0) :
    (differingColumns (monomialMatrix τ a) (monomialMatrix ρ b)).card ≤
      3 * (monomialMatrix τ a - monomialMatrix ρ b).rank := by
  set M := univ.filter fun j => τ j ≠ ρ j with hM
  set T := univ.filter fun j => τ j = ρ j ∧ a j ≠ b j with hT
  set V := M.powerset.filter fun S => ∀ j ∈ S, ∀ j' ∈ S, τ j ≠ ρ j' with hV
  obtain ⟨S, hSV, hSmax⟩ := V.exists_max_image Finset.card ⟨∅, by simp [hV]⟩
  rw [hV, mem_filter, mem_powerset] at hSV
  obtain ⟨hSM, hSval⟩ := hSV
  have hcover : M ⊆ S ∪ S.image (fun j => ρ⁻¹ (τ j)) ∪ S.image (fun j => τ⁻¹ (ρ j)) := by
    intro j hj
    by_contra hnot
    simp only [mem_union, mem_image, not_or, not_exists, not_and] at hnot
    obtain ⟨⟨hjS, h1⟩, h2⟩ := hnot
    have hins : insert j S ∈ V := by
      rw [hV, mem_filter, mem_powerset]
      refine ⟨insert_subset hj hSM, ?_⟩
      intro x hx y hy
      rw [mem_insert] at hx hy
      rcases hx with hx | hx <;> rcases hy with hy | hy
      · rw [hx, hy]
        exact (mem_filter.mp hj).2
      · rw [hx]
        intro h
        exact h2 y hy (by rw [← h]; simp)
      · rw [hy]
        intro h
        exact h1 x hx (by rw [h]; simp)
      · exact hSval x hx y hy
    have := hSmax _ hins
    rw [card_insert_of_notMem hjS] at this
    omega
  have hMcard : M.card ≤ 3 * S.card := by
    have h1 := card_le_card hcover
    have h2 := card_union_le (S ∪ S.image fun j => ρ⁻¹ (τ j)) (S.image fun j => τ⁻¹ (ρ j))
    have h3 := card_union_le S (S.image fun j => ρ⁻¹ (τ j))
    have h4 := card_image_le (s := S) (f := fun j => ρ⁻¹ (τ j))
    have h5 := card_image_le (s := S) (f := fun j => τ⁻¹ (ρ j))
    omega
  have hdisj : Disjoint S T := by
    rw [Finset.disjoint_left]
    intro j hjS hjT
    exact (mem_filter.mp (hSM hjS)).2 (mem_filter.mp hjT).2.1
  have hrank : (S ∪ T).card ≤ (monomialMatrix τ a - monomialMatrix ρ b).rank := by
    refine card_le_rank_of_pivots _ (S ∪ T) τ (fun c hc => ?_) fun c hc c' hc' hne => ?_
    · rw [mem_union] at hc
      rcases hc with hc | hc
      · have hne : τ c ≠ ρ c := (mem_filter.mp (hSM hc)).2
        simp [monomialMatrix, hne, ha c]
      · obtain ⟨h1, h2⟩ := (mem_filter.mp hc).2
        simp only [monomialMatrix, Matrix.sub_apply, Matrix.of_apply, h1]
        simp only [ite_true]
        exact sub_ne_zero.mpr h2
    · have hτ : τ c' ≠ τ c := fun h => hne (τ.injective h).symm
      have hρ : τ c' ≠ ρ c := by
        intro h
        rw [mem_union] at hc hc'
        by_cases hcT : c ∈ T
        · exact hne (τ.injective ((mem_filter.mp hcT).2.1.trans h.symm))
        · by_cases hcT' : c' ∈ T
          · exact hne (ρ.injective (((mem_filter.mp hcT').2.1).symm.trans h)).symm
          · exact hSval c' (hc'.resolve_right hcT') c (hc.resolve_right hcT) h
      simp [monomialMatrix, hτ, hρ]
  rw [card_union_of_disjoint hdisj] at hrank
  have hham : (differingColumns (monomialMatrix τ a) (monomialMatrix ρ b)).card ≤
      (M ∪ T).card := by
    refine card_le_card fun l hl => ?_
    rw [mem_differingColumns_monomialMatrix (ha l)] at hl
    rw [mem_union, hM, hT, mem_filter, mem_filter]
    by_cases h : τ l = ρ l
    · exact Or.inr ⟨mem_univ l, h, fun h' => hl ⟨h, h'⟩⟩
    · exact Or.inl ⟨mem_univ l, h⟩
  have := card_union_le M T
  omega

end B0092
