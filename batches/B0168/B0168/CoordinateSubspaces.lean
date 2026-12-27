module

public import B0168.TensorMaps
public import B0168.DownSets
public import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

@[expose] public section

namespace B0168

open Module Finset

variable {K : Type*} [Field K]

def supportedOn {ι : Type*} (D : Finset ι) : Submodule K (ι → K) where
  carrier := {x | ∀ u, u ∉ D → x u = 0}
  add_mem' {x y} hx hy := by
    simp only [Set.mem_ofPred_eq] at hx hy ⊢
    intro u hu
    simp [hx u hu, hy u hu]
  zero_mem' := by
    simp only [Set.mem_ofPred_eq]
    intro u _
    rfl
  smul_mem' c x hx := by
    simp only [Set.mem_ofPred_eq] at hx ⊢
    intro u hu
    simp [hx u hu]

theorem mem_supportedOn {ι : Type*} {D : Finset ι} {x : ι → K} :
    x ∈ supportedOn D ↔ ∀ u, u ∉ D → x u = 0 :=
  Iff.rfl

def supportedOnEquiv {ι : Type*} [DecidableEq ι] (D : Finset ι) :
    supportedOn (K := K) D ≃ₗ[K] (D → K) where
  toFun x u := x.1 u.1
  invFun z := ⟨fun u => if h : u ∈ D then z ⟨u, h⟩ else 0,
    mem_supportedOn.2 fun _ hu => dite_eq_right hu⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv x := Subtype.ext <| funext fun u => by
    by_cases h : u ∈ D
    · simp [h]
    · simp [h, mem_supportedOn.1 x.2 u h]
  right_inv z := funext fun u => by simp

theorem finrank_supportedOn {ι : Type*} [Fintype ι] [DecidableEq ι] (D : Finset ι) :
    finrank K (supportedOn (K := K) D) = #D := by
  rw [(supportedOnEquiv D).finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_coe]

theorem exists_ne_zero_sum_mul_eq_zero {p q : ℕ} (hp : 1 ≤ p) (A : Matrix (Fin p) (Fin q) K) :
    ∃ c : Fin p → K, c ≠ 0 ∧ ∀ v : Fin q, (v : ℕ) + 1 < p → ∑ j, c j * A j v = 0 := by
  classical
  obtain ⟨c, hc0, hc⟩ := (Matrix.exists_vecMul_eq_zero_iff (M := Matrix.of fun (j l : Fin p) =>
      if h : (l : ℕ) + 1 < p ∧ (l : ℕ) < q then A j ⟨l, h.2⟩ else 0)).2
    (Matrix.det_eq_zero_of_column_eq_zero ⟨p - 1, by omega⟩ fun j => by
      simp only [Matrix.of_apply]
      exact dite_eq_right (by omega))
  refine ⟨c, hc0, fun v hv => ?_⟩
  have h := congrFun hc ⟨v, by omega⟩
  simpa [Matrix.vecMul, dotProduct, hv] using h

theorem sum_prod_mul_tensorMapN {d : ℕ} {M : Fin d → Type*} [∀ i, Fintype (M i)]
    {p : Fin d → ℕ} (A : ∀ i, Matrix (Fin (p i)) (M i) K) (c : ∀ i, Fin (p i) → K)
    (x : (∀ i, M i) → K) :
    ∑ j, (∏ i, c i (j i)) * tensorMapN A x j = ∑ u, (∏ i, ∑ l, c i l * A i l (u i)) * x u := by
  simp only [tensorMapN_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.prod_mul_distrib]
  ring

theorem not_surjective_tensorMapN_supportedOn {d : ℕ} {q p : Fin d → ℕ} (hp : ∀ i, 1 ≤ p i)
    (D : Finset (∀ i, Fin (q i))) (hD : ∀ u ∈ D, ∃ i, (u i : ℕ) + 1 < p i)
    (A : ∀ i, Matrix (Fin (p i)) (Fin (q i)) K) :
    ¬ Function.Surjective ((tensorMapN A).comp (supportedOn (K := K) D).subtype) := by
  classical
  intro hs
  choose c hc0 hc using fun i => exists_ne_zero_sum_mul_eq_zero (hp i) (A i)
  choose j₀ hj₀ using fun i => Function.ne_iff.1 (hc0 i)
  obtain ⟨⟨x, hx⟩, hxz⟩ := hs fun j => if j = j₀ then 1 else 0
  have h1 : ∑ j, (∏ i, c i (j i)) * tensorMapN A x j = 0 := by
    rw [sum_prod_mul_tensorMapN]
    refine Finset.sum_eq_zero fun u _ => ?_
    by_cases hu : u ∈ D
    · obtain ⟨i, hi⟩ := hD u hu
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (hc i (u i) hi), zero_mul]
    · rw [mem_supportedOn.1 hx u hu, mul_zero]
  have h2 : tensorMapN A x = fun j => if j = j₀ then 1 else 0 := hxz
  rw [h2] at h1
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h1
  exact Finset.prod_ne_zero_iff.2 (fun i _ => hj₀ i) h1

def coordinateMatrix (m n : ℕ) : Matrix (Fin m) (Fin n) ℤ :=
  Matrix.of fun j v => if (j : ℕ) = v then 1 else 0

theorem surjective_tensorMapN_supportedOn {d : ℕ} {q : Fin d → ℕ} {D : Finset (∀ i, Fin (q i))}
    (hD : ∀ u ∈ D, ∀ v, v ≤ u → v ∈ D) {u : ∀ i, Fin (q i)} (hu : u ∈ D) :
    Function.Surjective ((tensorMapN fun i => (coordinateMatrix ((u i : ℕ) + 1) (q i)).map
      (Int.cast : ℤ → K)).comp (supportedOn (K := K) D).subtype) := by
  classical
  intro z
  have hlt : ∀ (j : ∀ i, Fin ((u i : ℕ) + 1)) i, (j i : ℕ) < q i := fun j i => by
    have := (j i).isLt
    have := (u i).isLt
    omega
  let ι : (∀ i, Fin ((u i : ℕ) + 1)) → ∀ i, Fin (q i) := fun j i => ⟨j i, hlt j i⟩
  let x : (∀ i, Fin (q i)) → K := fun v =>
    if h : ∀ i, (v i : ℕ) ≤ u i then z fun i => ⟨v i, Nat.lt_succ_of_le (h i)⟩ else 0
  have hx : x ∈ supportedOn D := mem_supportedOn.2 fun v hv => by
    have hn : ¬ ∀ i, (v i : ℕ) ≤ u i := fun h =>
      hv (hD u hu v (Pi.le_def.2 fun i => Fin.le_iff_val_le_val.2 (h i)))
    simp only [x]
    exact dite_eq_right hn
  refine ⟨⟨x, hx⟩, funext fun j => ?_⟩
  show tensorMapN _ x j = z j
  rw [tensorMapN_apply, Finset.sum_eq_single (ι j)]
  · have hp : ∏ i, ((coordinateMatrix ((u i : ℕ) + 1) (q i)).map (Int.cast : ℤ → K)) (j i)
        (ι j i) = 1 := Finset.prod_eq_one fun i _ => by simp [coordinateMatrix, ι]
    rw [hp, one_mul]
    have h : ∀ i, ((ι j i : Fin (q i)) : ℕ) ≤ u i := fun i => Nat.lt_succ_iff.1 (j i).isLt
    simp only [x]
    rw [dite_eq_left h]
  · intro v _ hv
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hv
    have hne : (j i : ℕ) ≠ (v i : ℕ) := fun h => hi (Fin.ext h.symm)
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [coordinateMatrix, hne]), zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem downSetCoordinateSubspace :
    ∀ (K : Type) [Field K] (d : ℕ) (q : Fin d → ℕ) (D : Finset (∀ i, Fin (q i))),
      (∀ u ∈ D, ∀ v, v ≤ u → v ∈ D) →
      ∃ U : Submodule K ((∀ i, Fin (q i)) → K),
        (U : Set ((∀ i, Fin (q i)) → K)) = {x | ∀ u, u ∉ D → x u = 0} ∧ finrank K U = D.card ∧
        (∀ p : Fin d → ℕ, (∀ i, 1 ≤ p i) → (∀ u ∈ D, ∃ i, (u i : ℕ) + 1 < p i) →
          ∀ A : ∀ i, Matrix (Fin (p i)) (Fin (q i)) K,
            ¬ Function.Surjective ((tensorMapN A).comp U.subtype)) ∧
        ∀ u ∈ D, Function.Surjective ((tensorMapN fun i =>
          (1 : Matrix (Fin (q i)) (Fin (q i)) K).submatrix (Fin.castLE (u i).isLt) id).comp
            U.subtype) := by
  intro K _ d q D hD
  classical
  refine ⟨supportedOn D, rfl, finrank_supportedOn D,
    fun p hp hpD A => not_surjective_tensorMapN_supportedOn hp D hpD A, fun u hu => ?_⟩
  have h : ∀ i, (1 : Matrix (Fin (q i)) (Fin (q i)) K).submatrix (Fin.castLE (u i).isLt) id =
      (coordinateMatrix ((u i : ℕ) + 1) (q i)).map (Int.cast : ℤ → K) := fun i => by
    ext a b
    simp [coordinateMatrix, Matrix.one_apply, Fin.ext_iff]
  simp only [h]
  exact surjective_tensorMapN_supportedOn hD hu

theorem filter_shapeBox_le {k : ℕ} {q p : Fin k → ℕ} (hp : ∀ i, 1 ≤ p i) :
    {v ∈ shapeBox q | ∀ i, p i ≤ v i} = Fintype.piFinset fun i => Icc (p i) (q i) := by
  ext v
  simp only [mem_filter, mem_shapeBox, Fintype.mem_piFinset, mem_Icc]
  exact ⟨fun h i => ⟨h.2 i, (h.1 i).2⟩,
    fun h => ⟨fun i => ⟨(hp i).trans (h i).1, (h i).2⟩, fun i => (h i).1⟩⟩

theorem card_filter_sub_one_le {d : ℕ} (q p : Fin d → ℕ) (hp : ∀ i, 1 ≤ p i) :
    #{u : ∀ i, Fin (q i) | ∀ i, p i - 1 ≤ (u i : ℕ)} = ∏ i, (q i + 1 - p i) := by
  calc #{u : ∀ i, Fin (q i) | ∀ i, p i - 1 ≤ (u i : ℕ)}
      = #{u : ∀ i, Fin (q i) | ∀ i, p i ≤ (u i : ℕ) + 1} := by
        congr 1
        exact Finset.filter_congr fun u _ => forall_congr' fun i => by
          have := hp i
          omega
    _ = #{v ∈ shapeBox q | ∀ i, p i ≤ v i} := card_filter_fin_eq q fun v => ∀ i, p i ≤ v i
    _ = #(Fintype.piFinset fun i => Icc (p i) (q i)) := by rw [filter_shapeBox_le hp]
    _ = ∏ i, (q i + 1 - p i) := by simp [Fintype.card_piFinset]

theorem compressionThresholdSharp :
    ∀ (K : Type) [Field K] (d : ℕ) (q p : Fin d → ℕ), (∀ i, 1 ≤ p i) →
      ∃ U : Submodule K ((∀ i, Fin (q i)) → K),
        (U : Set ((∀ i, Fin (q i)) → K)) = {x | ∀ u, (∀ i, p i - 1 ≤ (u i : ℕ)) → x u = 0} ∧
        finrank K U = ∏ i, q i - ∏ i, (q i + 1 - p i) ∧
        ∀ A : ∀ i, Matrix (Fin (p i)) (Fin (q i)) K,
          ¬ Function.Surjective ((tensorMapN A).comp U.subtype) := by
  intro K _ d q p hp
  classical
  let D : Finset (∀ i, Fin (q i)) := {u | ¬ ∀ i, p i - 1 ≤ (u i : ℕ)}
  refine ⟨supportedOn D, ?_, ?_, fun A => not_surjective_tensorMapN_supportedOn hp D ?_ A⟩
  · ext x
    simp only [SetLike.mem_coe, mem_supportedOn, Set.mem_ofPred_eq, D, Finset.mem_filter,
      Finset.mem_univ, true_and, not_not]
  · rw [finrank_supportedOn]
    have h := Finset.card_filter_add_card_filter_not (s := (univ : Finset (∀ i, Fin (q i))))
      (fun u => ∀ i, p i - 1 ≤ (u i : ℕ))
    rw [card_filter_sub_one_le q p hp, Finset.card_univ, Fintype.card_pi] at h
    simp only [Fintype.card_fin] at h
    exact Nat.eq_sub_of_add_eq' h
  · intro u hu
    simp only [D, Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_le] at hu
    obtain ⟨i, hi⟩ := hu
    exact ⟨i, by omega⟩

theorem productSupportLowerBound :
    ∀ (K : Type) [Field K] (t d : ℕ),
      ∃ U : Submodule K ((Fin (d + 1) → Fin (2 ^ t)) → K),
        (U : Set ((Fin (d + 1) → Fin (2 ^ t)) → K)) =
          {x | ∀ u, 2 ^ t < ∏ i, ((u i : ℕ) + 1) → x u = 0} ∧
        t.choose d * 2 ^ t ≤ 2 ^ d * finrank K U ∧
        ∀ (p : Fin (d + 1) → ℕ) (A : ∀ i, Matrix (Fin (p i)) (Fin (2 ^ t)) K),
          Function.Surjective ((tensorMapN A).comp U.subtype) → ∏ i, p i ≤ 2 ^ t := by
  intro K _ t d
  classical
  let D : Finset (Fin (d + 1) → Fin (2 ^ t)) := {u | ∏ i, ((u i : ℕ) + 1) ≤ 2 ^ t}
  have hcard : #D = productCount d t :=
    card_filter_fin_eq (fun _ : Fin (d + 1) => 2 ^ t) fun v => ∏ i, v i ≤ 2 ^ t
  refine ⟨supportedOn D, ?_, ?_, fun p A hs => ?_⟩
  · ext x
    simp only [SetLike.mem_coe, mem_supportedOn, Set.mem_ofPred_eq, D, Finset.mem_filter,
      Finset.mem_univ, true_and, not_le]
  · rw [finrank_supportedOn, hcard]
    exact choose_mul_le_productCount d t
  · by_contra hlt
    rw [not_le] at hlt
    have hp : ∀ i, 1 ≤ p i := fun i => by
      by_contra h0
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (by omega)] at hlt
      exact Nat.not_lt_zero _ hlt
    refine not_surjective_tensorMapN_supportedOn hp D (fun u hu => ?_) A hs
    by_contra h
    push Not at h
    simp only [D, Finset.mem_filter, Finset.mem_univ, true_and] at hu
    exact lt_irrefl _ (hlt.trans_le
      ((Finset.prod_le_prod fun i _ => h i).trans hu))

end B0168
