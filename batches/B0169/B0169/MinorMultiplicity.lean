module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Transvection
public import B0169.Multiplicity

@[expose] public section

namespace B0169

open MvPolynomial Finset Matrix

variable {E : Type*} [Field E] {σ : Type*}

def OrderAtLeast (p : MvPolynomial σ E) (k : ℕ) : Prop :=
  ∀ m ∈ p.support, k ≤ m.sum fun _ e => e

theorem orderAtLeast_zero (p : MvPolynomial σ E) : OrderAtLeast p 0 :=
  fun _ _ => Nat.zero_le _

theorem OrderAtLeast.add {p q : MvPolynomial σ E} {k : ℕ} (hp : OrderAtLeast p k)
    (hq : OrderAtLeast q k) : OrderAtLeast (p + q) k := fun m hm => by
  classical
  rcases Finset.mem_union.1 (MvPolynomial.support_add hm) with h | h
  exacts [hp m h, hq m h]

theorem OrderAtLeast.mul {p q : MvPolynomial σ E} {k l : ℕ} (hp : OrderAtLeast p k)
    (hq : OrderAtLeast q l) : OrderAtLeast (p * q) (k + l) := fun m hm => by
  classical
  obtain ⟨m₁, hm₁, m₂, hm₂, rfl⟩ := Finset.mem_add.1 (MvPolynomial.support_mul p q hm)
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
  exact Nat.add_le_add (hp m₁ hm₁) (hq m₂ hm₂)

theorem orderAtLeast_X (i : σ) : OrderAtLeast (X i : MvPolynomial σ E) 1 := fun m hm => by
  classical
  rw [MvPolynomial.support_X, Finset.mem_singleton] at hm
  subst hm
  simp

theorem orderAtLeast_sum {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ E) {k : ℕ}
    (h : ∀ i ∈ s, OrderAtLeast (f i) k) : OrderAtLeast (∑ i ∈ s, f i) k := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro m hm
    simp at hm
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (mem_insert_self a s)).add (ih fun i hi => h i (mem_insert_of_mem hi))

theorem orderAtLeast_prod {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ E) (k : ι → ℕ)
    (h : ∀ i ∈ s, OrderAtLeast (f i) (k i)) : OrderAtLeast (∏ i ∈ s, f i) (∑ i ∈ s, k i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty]
    exact orderAtLeast_zero _
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (h a (mem_insert_self a s)).mul (ih fun i hi => h i (mem_insert_of_mem hi))

theorem orderAtLeast_det {g : ℕ} (A : Matrix (Fin g) (Fin g) (MvPolynomial σ E))
    (R : Finset (Fin g)) (hR : ∀ i ∈ R, ∀ j, OrderAtLeast (A i j) 1) :
    OrderAtLeast A.det R.card := by
  classical
  rw [Matrix.det_apply]
  refine orderAtLeast_sum _ _ fun τ _ => ?_
  rw [Units.smul_def, zsmul_eq_mul]
  have h := orderAtLeast_prod univ (fun i => A (τ i) i)
    (fun i => if τ i ∈ R then 1 else 0) fun i _ => by
      split_ifs with hi
      · exact hR _ hi i
      · exact orderAtLeast_zero _
  have hc : ∑ i, (if τ i ∈ R then 1 else 0) = R.card := by
    rw [Finset.sum_boole]
    have e : (univ.filter fun i => τ i ∈ R) = R.map τ.symm.toEmbedding := by
      ext i
      simp [Finset.mem_map_equiv]
    rw [e, Finset.card_map]
    simp
  have h2 := (orderAtLeast_zero (((Equiv.Perm.sign τ : ℤ) : MvPolynomial σ E))).mul h
  rwa [hc, zero_add] at h2

theorem le_multiplicityAt {f : MvPolynomial σ E} {a : σ → E} {k : ℕ} (hf : f ≠ 0)
    (h : OrderAtLeast (mvTaylor a f) k) : k ≤ multiplicityAt f a := by
  obtain ⟨m, hm, e⟩ := exists_mem_support_multiplicityAt hf a
  rw [← e]
  exact h m hm

theorem orderAtLeast_mul_mul_entry {g : ℕ} (P Q : Matrix (Fin g) (Fin g) E)
    (N : Matrix (Fin g) (Fin g) (MvPolynomial σ E)) (hN : ∀ i j, OrderAtLeast (N i j) 1)
    (i j : Fin g) :
    OrderAtLeast ((P.map (C : E →+* MvPolynomial σ E) * N *
      Q.map (C : E →+* MvPolynomial σ E)) i j) 1 := by
  simp only [Matrix.mul_apply, Matrix.map_apply]
  refine orderAtLeast_sum _ _ fun b _ => ?_
  have h := ((orderAtLeast_sum univ _ fun a _ =>
    ((orderAtLeast_zero (C (P i a))).mul (hN a b))).mul (orderAtLeast_zero (C (Q b j))))
  simpa using h

noncomputable def genericMatrix {k g : ℕ} (D : Fin k → Matrix (Fin g) (Fin g) E) :
    Matrix (Fin g) (Fin g) (MvPolynomial (Fin k) E) :=
  Matrix.of fun i j => ∑ l, X l * C (D l i j)

theorem genericMatrix_apply {k g : ℕ} (D : Fin k → Matrix (Fin g) (Fin g) E) (i j : Fin g) :
    genericMatrix D i j = ∑ l, X l * C (D l i j) := rfl

theorem sub_rank_le_multiplicityAt {k g : ℕ} (D : Fin k → Matrix (Fin g) (Fin g) E)
    (hf : (genericMatrix D).det ≠ 0) (a : Fin k → E) :
    g - (∑ l, a l • D l).rank ≤ multiplicityAt (genericMatrix D).det a := by
  classical
  set A : Matrix (Fin g) (Fin g) E := ∑ l, a l • D l
  have hN : ∀ i j, OrderAtLeast (genericMatrix D i j) 1 := by
    intro i j
    rw [genericMatrix_apply]
    refine orderAtLeast_sum _ _ fun l _ => ?_
    simpa using (orderAtLeast_X l).mul (orderAtLeast_zero (C (D l i j)))
  have hshift : (mvTaylor a).mapMatrix (genericMatrix D) = A.map C + genericMatrix D := by
    ext i j
    simp only [A, AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.sum_apply,
      Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, genericMatrix_apply, map_sum, map_mul,
      mvTaylor_X, mvTaylor_C, add_mul, Finset.sum_add_distrib]
    rw [add_comm]
  obtain ⟨L, L', w, hA⟩ := Matrix.Pivot.exists_list_transvec_mul_mul_list_transvec_eq_diagonal A
  set P := (L.map TransvectionStruct.toMatrix).prod
  set Q := (L'.map TransvectionStruct.toMatrix).prod
  have hP : P.det = 1 := TransvectionStruct.det_toMatrix_prod L
  have hQ : Q.det = 1 := TransvectionStruct.det_toMatrix_prod L'
  have hPu : IsUnit P.det := by rw [hP]; exact isUnit_one
  have hQu : IsUnit Q.det := by rw [hQ]; exact isUnit_one
  have hAeq : A = P⁻¹ * diagonal w * Q⁻¹ := by
    rw [← hA, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hPu,
      Matrix.one_mul, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hQu, Matrix.mul_one]
  have hmapdet : ∀ U : Matrix (Fin g) (Fin g) E, U.det = 1 →
      (U.map (C : E →+* MvPolynomial (Fin k) E)).det = 1 := by
    intro U hU
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, hU, map_one]
  have hPi : (P⁻¹).det = 1 := by rw [Matrix.det_nonsing_inv, hP, Ring.inverse_one]
  have hQi : (Q⁻¹).det = 1 := by rw [Matrix.det_nonsing_inv, hQ, Ring.inverse_one]
  set N' : Matrix (Fin g) (Fin g) (MvPolynomial (Fin k) E) :=
    P.map C * genericMatrix D * Q.map C with hN'
  set M : Matrix (Fin g) (Fin g) (MvPolynomial (Fin k) E) := (diagonal w).map C + N' with hM
  have hdecomp : A.map C + genericMatrix D = P⁻¹.map C * M * Q⁻¹.map C := by
    have e1 : (P⁻¹.map C * P.map C : Matrix (Fin g) (Fin g) (MvPolynomial (Fin k) E)) = 1 := by
      rw [← Matrix.map_mul, Matrix.nonsing_inv_mul _ hPu,
        Matrix.map_one _ (map_zero C) (map_one C)]
    have e2 : (Q.map C * Q⁻¹.map C : Matrix (Fin g) (Fin g) (MvPolynomial (Fin k) E)) = 1 := by
      rw [← Matrix.map_mul, Matrix.mul_nonsing_inv _ hQu,
        Matrix.map_one _ (map_zero C) (map_one C)]
    rw [hM, Matrix.mul_add, Matrix.add_mul]
    congr 1
    · rw [hAeq, Matrix.map_mul, Matrix.map_mul]
    · rw [hN', ← Matrix.mul_assoc, ← Matrix.mul_assoc, e1, Matrix.one_mul, Matrix.mul_assoc,
        e2, Matrix.mul_one]
  have hdet : mvTaylor a (genericMatrix D).det = M.det := by
    rw [AlgHom.map_det, hshift, hdecomp, Matrix.det_mul, Matrix.det_mul, hmapdet _ hPi,
      hmapdet _ hQi, one_mul, mul_one]
  set R := univ.filter fun i => w i = 0
  have hR : ∀ i ∈ R, ∀ j, OrderAtLeast (M i j) 1 := by
    intro i hi j
    have hwi : w i = 0 := (Finset.mem_filter.1 hi).2
    have hd : (diagonal w).map (C : E →+* MvPolynomial (Fin k) E) i j = 0 := by
      by_cases hij : i = j
      · subst hij
        simp [hwi]
      · simp [Matrix.diagonal_apply_ne _ hij]
    rw [hM, Matrix.add_apply, hd, zero_add]
    exact orderAtLeast_mul_mul_entry P Q _ hN i j
  have hrank : A.rank = Fintype.card {i // w i ≠ 0} := by
    rw [hAeq, Matrix.rank_mul_eq_left_of_isUnit_det _ _ (by rw [hQi]; exact isUnit_one),
      Matrix.rank_mul_eq_right_of_isUnit_det _ _ (by rw [hPi]; exact isUnit_one),
      Matrix.rank_diagonal]
  have hcard : g - A.rank ≤ R.card := by
    have h1 : R.card + Fintype.card {i // w i ≠ 0} = g := by
      rw [Fintype.card_subtype]
      have h2 := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin g)))
        (fun i => w i = 0)
      rw [Finset.card_univ, Fintype.card_fin] at h2
      convert h2 using 3
    omega
  refine hcard.trans (le_multiplicityAt hf ?_)
  rw [hdet]
  exact orderAtLeast_det M R hR

end B0169
