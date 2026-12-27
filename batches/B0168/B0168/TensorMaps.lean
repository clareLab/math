module

public import B0168.Statements.Main
public import B0168.SurjectiveTuples
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fin.Tuple.Finset

@[expose] public section

namespace B0168

open Module Polynomial

variable {K : Type*} [Field K] {R : Type*} [CommRing R]

def tensorMapOver (f : R →+* K) {k : ℕ} {N : Fin k → Type*} [∀ i, Fintype (N i)]
    {p : Fin k → ℕ} (A : ∀ i, Matrix (Fin (p i)) (N i) R) :
    ((∀ i, N i) → K) →ₗ[K] ((∀ i, Fin (p i)) → K) where
  toFun y j := ∑ u, (∏ i, f (A i (j i) (u i))) * y u
  map_add' x y := by
    funext j
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    funext j
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun u _ => by ring

theorem tensorMapOver_apply (f : R →+* K) {k : ℕ} {N : Fin k → Type*} [∀ i, Fintype (N i)]
    {p : Fin k → ℕ} (A : ∀ i, Matrix (Fin (p i)) (N i) R) (y : (∀ i, N i) → K)
    (j : ∀ i, Fin (p i)) : tensorMapOver f A y j = ∑ u, (∏ i, f (A i (j i) (u i))) * y u :=
  rfl

theorem tensorMapN_apply {d : ℕ} {M : Fin d → Type*} [∀ i, Fintype (M i)] {p : Fin d → ℕ}
    (A : ∀ i, Matrix (Fin (p i)) (M i) K) (x : (∀ i, M i) → K) (j : ∀ i, Fin (p i)) :
    tensorMapN A x j = ∑ u, (∏ i, A i (j i) (u i)) * x u :=
  rfl

theorem compressN_apply (f : R →+* K) {d : ℕ} {M : Fin (d + 1) → Type*} [∀ i, Fintype (M i)]
    {p : Fin (d + 1) → ℕ} (σ : Fin (p 0) → M 0)
    (A : ∀ i : Fin d, Matrix (Fin (p i.succ)) (M i.succ) R) (x : (∀ i, M i) → K)
    (j : ∀ i, Fin (p i)) :
    compressN f σ A x j =
      tensorMapOver f A (fun v => x (Fin.cons (σ (j 0)) v)) (fun i => j i.succ) :=
  rfl

theorem isPolynomialPathConnected_tensorMapOver (f : R →+* K) {r : ℕ → R} (hr0 : r 0 = 0)
    (hr1 : r 1 = 1) {k : ℕ} (N : Fin k → Type*) [∀ i, Fintype (N i)] (p : Fin k → ℕ) :
    IsPolynomialPathConnected (fun n => f (r n))
      (fun A : ∀ i, Matrix (Fin (p i)) (N i) R => tensorMapOver f A) := by
  intro a b
  refine ⟨fun n => a + r n • (b - a), by simp [hr0], by simp [hr1], ?_⟩
  refine isPolynomialFamily_of_coord fun y j => ⟨∑ u, (∏ i, (C (f (a i (j i) (u i))) +
    X * C (f ((b - a) i (j i) (u i))))) * C (y u), fun n => ?_⟩
  rw [tensorMapOver_apply, eval_finsetSum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [eval_mul, eval_prod, eval_C]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [eval_add, eval_mul, eval_C, eval_X, Pi.add_apply, Pi.smul_apply, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul, map_add, map_mul]

theorem sum_pi_fin_succ {β : Type*} [AddCommMonoid β] {k : ℕ} {N : Fin (k + 1) → Type*}
    [∀ i, Fintype (N i)] (F : (∀ i, N i) → β) :
    ∑ u, F u = ∑ a : N 0, ∑ v : ∀ i : Fin k, N i.succ, F (Fin.cons a v) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Fin.consEquiv N) _ _ fun x => rfl).symm

def selectionMatrix {n : ℕ} {N : Type*} [DecidableEq N] (σ : Fin n → N) : Matrix (Fin n) N R :=
  Matrix.of fun j u => if σ j = u then 1 else 0

theorem tensorMapOver_cons_selectionMatrix (f : R →+* K) {k : ℕ} {N : Fin (k + 1) → Type*}
    [∀ i, Fintype (N i)] [DecidableEq (N 0)] {p : Fin (k + 1) → ℕ} (σ : Fin (p 0) → N 0)
    (A : ∀ i : Fin k, Matrix (Fin (p i.succ)) (N i.succ) R) :
    tensorMapOver f (Fin.cons (selectionMatrix σ) A : ∀ i, Matrix (Fin (p i)) (N i) R) =
      compressN f σ A := by
  refine LinearMap.ext fun y => funext fun j => ?_
  rw [tensorMapOver_apply, compressN_apply, tensorMapOver_apply, sum_pi_fin_succ]
  have hS : ∀ a, f (selectionMatrix σ (j 0) a) = if σ (j 0) = a then 1 else 0 := fun a => by
    simp only [selectionMatrix, Matrix.of_apply]
    split_ifs <;> simp
  simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, hS, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]

def slice {k : ℕ} {N : Fin (k + 1) → Type*} (W : Submodule K ((∀ i, N i) → K)) (a : N 0) :
    W →ₗ[K] ((∀ i : Fin k, N i.succ) → K) :=
  (LinearMap.funLeft K K (fun v => (Fin.cons a v : ∀ i, N i))).comp W.subtype

theorem jointlyInjective_slice {k : ℕ} {N : Fin (k + 1) → Type*}
    (W : Submodule K ((∀ i, N i) → K)) : B0090.JointlyInjective (slice W) := by
  intro x hx
  refine Subtype.ext (funext fun w => ?_)
  have h := congrFun (hx (w 0)) (Fin.tail w)
  simp only [slice, LinearMap.comp_apply, LinearMap.funLeft_apply, Submodule.subtype_apply,
    Fin.cons_self_tail, Pi.zero_apply] at h
  exact h

theorem surjective_compressN_of_pi (f : R →+* K) {k : ℕ} {N : Fin (k + 1) → Type*}
    [∀ i, Fintype (N i)] (W : Submodule K ((∀ i, N i) → K)) {p : Fin (k + 1) → ℕ}
    {σ : Fin (p 0) → N 0} {A : ∀ i : Fin k, Matrix (Fin (p i.succ)) (N i.succ) R}
    (h : Function.Surjective (LinearMap.pi fun j => (tensorMapOver f A).comp (slice W (σ j)))) :
    Function.Surjective ((compressN f σ A).comp W.subtype) := by
  intro z
  obtain ⟨x, hx⟩ := h fun j0 j' => z (Fin.cons j0 j')
  refine ⟨x, funext fun j => ?_⟩
  have h1 := congrFun (congrFun hx (j 0)) (Fin.tail j)
  have h2 : ((compressN f σ A).comp W.subtype) x j =
      (LinearMap.pi fun j => (tensorMapOver f A).comp (slice W (σ j))) x (j 0) (Fin.tail j) :=
    rfl
  rw [h2, h1, Fin.cons_self_tail]

theorem exists_compressN_of_le (f : R →+* K) {d : ℕ} {M : Fin (d + 1) → Type*}
    [∀ i, Fintype (M i)] (U : Submodule K ((∀ i, M i) → K)) {p p' : Fin (d + 1) → ℕ}
    (h : p' ≤ p) {σ : Fin (p 0) → M 0} {A : ∀ i : Fin d, Matrix (Fin (p i.succ)) (M i.succ) R}
    (hσ : Function.Injective σ) (hs : Function.Surjective ((compressN f σ A).comp U.subtype)) :
    ∃ (σ' : Fin (p' 0) → M 0) (A' : ∀ i : Fin d, Matrix (Fin (p' i.succ)) (M i.succ) R),
      Function.Injective σ' ∧ Function.Surjective ((compressN f σ' A').comp U.subtype) := by
  classical
  refine ⟨σ ∘ Fin.castLE (h 0), fun i => (A i).submatrix (Fin.castLE (h i.succ)) id,
    hσ.comp (Fin.castLE_injective _), fun z => ?_⟩
  obtain ⟨x, hx⟩ := hs fun j => if hj : ∀ i, (j i : ℕ) < p' i then z (fun i => ⟨j i, hj i⟩) else 0
  refine ⟨x, funext fun j => ?_⟩
  have key : ((compressN f (σ ∘ Fin.castLE (h 0))
      (fun i => (A i).submatrix (Fin.castLE (h i.succ)) id)).comp U.subtype) x j =
      ((compressN f σ A).comp U.subtype) x (fun i => Fin.castLE (h i) (j i)) := rfl
  rw [key, hx]
  simp

theorem injective_intCast_natCast [CharZero K] :
    Function.Injective fun n : ℕ => Int.castRingHom K (n : ℤ) := fun a b h => by
  simpa using h

theorem exists_injective_zero_one [Infinite K] :
    ∃ r : ℕ → K, r 0 = 0 ∧ r 1 = 1 ∧ Function.Injective r := by
  let g := Infinite.natEmbedding K
  have h10 : g 1 - g 0 ≠ 0 := sub_ne_zero.2 fun h => absurd (g.injective h) (by norm_num)
  refine ⟨fun n => (g n - g 0) / (g 1 - g 0), by simp, div_self h10, fun a b h => ?_⟩
  exact g.injective (sub_left_inj.1 ((div_left_inj₀ h10).1 h))

theorem exists_injective_zero_one_of_infinite_range (f : R →+* K) (hf : (Set.range f).Infinite) :
    ∃ r : ℕ → R, r 0 = 0 ∧ r 1 = 1 ∧ Function.Injective fun n => f (r n) := by
  have hS : (Set.range f \ {0, 1}).Infinite := hf.sdiff (Set.toFinite _)
  let g := hS.natEmbedding
  have hg : ∀ n, ∃ x, f x = (g n : K) := fun n => (g n).2.1
  choose s hs using hg
  have h01 : ∀ n, (g n : K) ≠ 0 ∧ (g n : K) ≠ 1 := fun n => by
    have h := (g n).2.2
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at h
    exact h
  let r : ℕ → R := fun n => if n = 0 then 0 else if n = 1 then 1 else s (n - 2)
  refine ⟨r, by simp [r], by simp [r], ?_⟩
  intro a b h
  rcases a with _ | _ | a <;> rcases b with _ | _ | b
  · rfl
  · exact absurd h (by simp [r])
  · exact absurd h.symm (by simpa [r, hs] using (h01 b).1)
  · exact absurd h (by simp [r])
  · rfl
  · exact absurd h.symm (by simpa [r, hs] using (h01 b).2)
  · exact absurd h (by simpa [r, hs] using (h01 a).1)
  · exact absurd h (by simpa [r, hs] using (h01 a).2)
  · have h' : (g a : K) = g b := by simpa [r, hs] using h
    rw [g.injective (Subtype.ext h')]

end B0168
