module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import B0169.MinorMultiplicity

@[expose] public section

namespace B0169

open MvPolynomial Finset Matrix Module

variable {E : Type*} [Field E] {σ : Type*}

def DegreeAtMost (p : MvPolynomial σ E) (k : ℕ) : Prop :=
  ∀ m ∈ p.support, (m.sum fun _ e => e) ≤ k

theorem DegreeAtMost.add {p q : MvPolynomial σ E} {k : ℕ} (hp : DegreeAtMost p k)
    (hq : DegreeAtMost q k) : DegreeAtMost (p + q) k := fun m hm => by
  classical
  rcases Finset.mem_union.1 (MvPolynomial.support_add hm) with h | h
  exacts [hp m h, hq m h]

theorem DegreeAtMost.mul {p q : MvPolynomial σ E} {k l : ℕ} (hp : DegreeAtMost p k)
    (hq : DegreeAtMost q l) : DegreeAtMost (p * q) (k + l) := fun m hm => by
  classical
  obtain ⟨m₁, hm₁, m₂, hm₂, rfl⟩ := Finset.mem_add.1 (MvPolynomial.support_mul p q hm)
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
  exact Nat.add_le_add (hp m₁ hm₁) (hq m₂ hm₂)

theorem degreeAtMost_C (c : E) : DegreeAtMost (C c : MvPolynomial σ E) 0 := fun m hm => by
  classical
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C] at hm
  split_ifs at hm with h
  · subst h
    simp
  · exact absurd rfl hm

theorem degreeAtMost_X (i : σ) : DegreeAtMost (X i : MvPolynomial σ E) 1 := fun m hm => by
  classical
  rw [MvPolynomial.support_X, Finset.mem_singleton] at hm
  subst hm
  simp

theorem degreeAtMost_sum {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ E) {k : ℕ}
    (h : ∀ i ∈ s, DegreeAtMost (f i) k) : DegreeAtMost (∑ i ∈ s, f i) k := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro m hm
    simp at hm
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (mem_insert_self a s)).add (ih fun i hi => h i (mem_insert_of_mem hi))

theorem degreeAtMost_prod {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ E) (k : ι → ℕ)
    (h : ∀ i ∈ s, DegreeAtMost (f i) (k i)) : DegreeAtMost (∏ i ∈ s, f i) (∑ i ∈ s, k i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty, ← C_1]
    exact degreeAtMost_C 1
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (h a (mem_insert_self a s)).mul (ih fun i hi => h i (mem_insert_of_mem hi))

theorem degreeAtMost_det {g : ℕ} (A : Matrix (Fin g) (Fin g) (MvPolynomial σ E))
    (hA : ∀ i j, DegreeAtMost (A i j) 1) : DegreeAtMost A.det g := by
  classical
  rw [Matrix.det_apply]
  refine degreeAtMost_sum _ _ fun τ _ => ?_
  rw [Units.smul_def, zsmul_eq_mul, ← map_intCast (C : E →+* MvPolynomial σ E)]
  have h := (degreeAtMost_C (((Equiv.Perm.sign τ : ℤ) : E))).mul
    (degreeAtMost_prod univ (fun i => A (τ i) i) (fun _ => 1) fun i _ => hA _ _)
  have hs : (0 + ∑ _i : Fin g, 1) = g := by simp
  rwa [hs] at h

theorem totalDegree_le_of_degreeAtMost {p : MvPolynomial σ E} {k : ℕ} (h : DegreeAtMost p k) :
    p.totalDegree ≤ k :=
  Finset.sup_le h

theorem totalDegree_det_genericMatrix_le {k g : ℕ} (D : Fin k → Matrix (Fin g) (Fin g) E) :
    (genericMatrix D).det.totalDegree ≤ g := by
  refine totalDegree_le_of_degreeAtMost (degreeAtMost_det _ fun i j => ?_)
  rw [genericMatrix_apply]
  refine degreeAtMost_sum _ _ fun l _ => ?_
  simpa using (degreeAtMost_X l).mul (degreeAtMost_C (D l i j))

theorem exists_card_mul_sub_rank_le [Fintype E] {k g : ℕ}
    (D : Fin k → Matrix (Fin g) (Fin g) E) (hf : (genericMatrix D).det ≠ 0) :
    ∃ a : Fin k → E, Fintype.card E * (g - (∑ l, a l • D l).rank) ≤ g := by
  classical
  by_contra h
  simp only [not_exists, not_le] at h
  set q := Fintype.card E
  have h1 := card_mul_sum_multiplicityAt_le k _ hf
  have h3 : ∑ _a : Fin k → E, (g + 1) ≤ ∑ a : Fin k → E, q * (g - (∑ l, a l • D l).rank) :=
    Finset.sum_le_sum fun a _ => h a
  have h4 : ∑ a : Fin k → E, q * (g - (∑ l, a l • D l).rank) ≤
      q * ∑ a : Fin k → E, multiplicityAt (genericMatrix D).det a := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun a _ =>
      Nat.mul_le_mul_left _ (sub_rank_le_multiplicityAt D hf a)
  have h5 : ∑ _a : Fin k → E, (g + 1) = (g + 1) * q ^ k := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, smul_eq_mul,
      mul_comm]
  have h6 : (genericMatrix D).det.totalDegree * q ^ k ≤ g * q ^ k :=
    Nat.mul_le_mul_right _ (totalDegree_det_genericMatrix_le D)
  have hq : 0 < q ^ k := pow_pos Fintype.card_pos k
  have h7 := h3.trans (h4.trans (h1.trans h6))
  rw [h5] at h7
  nlinarith

variable {m n : Type*} [Fintype m] [Fintype n]

omit [Fintype m] in
theorem exists_linearIndependent_col (A : Matrix m n E) {t : ℕ} (ht : A.rank = t) :
    ∃ c : Fin t → n, LinearIndependent E fun j => A.col (c j) := by
  classical
  obtain ⟨κ, a, ha, hspan, hli⟩ := exists_linearIndependent' E A.col
  have : Fintype κ := Fintype.ofInjective a ha
  have hcard : Fintype.card κ = t := by
    rw [← ht, rank_eq_finrank_span_cols, ← hspan, finrank_span_eq_card hli]
  let e : Fin t ≃ κ := (Fintype.equivFinOfCardEq hcard).symm
  exact ⟨a ∘ e, hli.comp e e.injective⟩

theorem exists_submatrix_det_ne_zero (A : Matrix m n E) :
    ∃ (r : Fin A.rank → m) (c : Fin A.rank → n), (A.submatrix r c).det ≠ 0 := by
  classical
  set t := A.rank
  obtain ⟨c, hc⟩ := exists_linearIndependent_col A rfl
  set B : Matrix m (Fin t) E := A.submatrix id c
  have hB : B.rank = t := by
    rw [rank_eq_finrank_span_cols]
    exact (finrank_span_eq_card hc).trans (Fintype.card_fin t)
  have hBt : Bᵀ.rank = t := by rw [rank_transpose, hB]
  obtain ⟨r, hr⟩ := exists_linearIndependent_col Bᵀ hBt
  set M : Matrix (Fin t) (Fin t) E := Bᵀ.submatrix id r
  have hM : IsUnit M := linearIndependent_col_iff_isUnit.1 hr
  have hdet : M.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det M).1 hM).ne_zero
  refine ⟨r, c, ?_⟩
  have e : A.submatrix r c = Mᵀ := by
    ext i j
    rfl
  rw [e, Matrix.det_transpose]
  exact hdet

omit [Fintype m] in
theorem le_rank_of_submatrix_det_ne_zero (A : Matrix m n E) {t : ℕ} (r : Fin t → m)
    (c : Fin t → n) (h : (A.submatrix r c).det ≠ 0) : t ≤ A.rank := by
  classical
  have h1 := Matrix.rank_of_det_ne_zero h
  rw [Fintype.card_fin] at h1
  rw [← h1]
  exact Matrix.rank_submatrix_le A r c

end B0169
