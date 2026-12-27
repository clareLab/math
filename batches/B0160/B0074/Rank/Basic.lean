module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Basis.VectorSpace

@[expose] public section

namespace B0074

open Matrix
open scoped Kronecker

variable {K : Type*} [Field K] {α β D : Type*}

theorem exists_rank_factor [Fintype α] [Fintype β] [DecidableEq β] (A : Matrix α β K) :
    ∃ (U : Matrix α (Fin A.rank) K) (V : Matrix (Fin A.rank) β K), A = U * V := by
  have hC : Module.finrank K (LinearMap.range A.mulVecLin) = A.rank := rfl
  let b : Module.Basis (Fin A.rank) K (LinearMap.range A.mulVecLin) :=
    Module.finBasisOfFinrankEq K _ hC
  let col : β → LinearMap.range A.mulVecLin := fun j =>
    ⟨A *ᵥ Pi.single j 1, LinearMap.mem_range_self _ _⟩
  refine ⟨Matrix.of fun i l => (b l : α → K) i, Matrix.of fun l j => b.repr (col j) l, ?_⟩
  ext i j
  have h := congrArg (fun v : LinearMap.range A.mulVecLin => (v : α → K) i) (b.sum_repr (col j))
  simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul] at h
  rw [Matrix.mul_apply]
  simp only [Matrix.of_apply]
  have hc : ((col j : LinearMap.range A.mulVecLin) : α → K) i = A i j := by
    simp [col]
  rw [← hc, ← h]
  exact Finset.sum_congr rfl fun l _ => mul_comm _ _

theorem exists_factor_of_rank_le [Fintype α] [Fintype β] [DecidableEq β] {A : Matrix α β K}
    {ρ : ℕ} (h : A.rank ≤ ρ) :
    ∃ (U : Matrix α (Fin ρ) K) (V : Matrix (Fin ρ) β K), A = U * V := by
  obtain ⟨U, V, hUV⟩ := exists_rank_factor A
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le h
  refine ⟨Matrix.of fun i => Fin.append (U i) 0,
    Matrix.of (Fin.append (fun l => V l) fun _ => 0), ?_⟩
  ext i j
  rw [show A i j = (U * V) i j from congrFun (congrFun hUV i) j, Matrix.mul_apply, Matrix.mul_apply,
    Fin.sum_univ_add]
  simp [Fin.append_left, Fin.append_right]

theorem exists_mul_mul_eq_one [Fintype α] [Fintype β] (A : Matrix α β K) :
    ∃ (S : Matrix (Fin A.rank) α K) (T : Matrix β (Fin A.rank) K), S * A * T = 1 := by
  classical
  let b : Module.Basis (Fin A.rank) K (LinearMap.range A.mulVecLin) :=
    Module.finBasisOfFinrankEq K _ rfl
  choose w hw using fun l => (b l).2
  let T : Matrix β (Fin A.rank) K := Matrix.of fun j l => w l j
  have hT : ∀ x, T *ᵥ x = ∑ l, x l • w l := fun x => by
    ext j
    simp [T, Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
  have hAT : ∀ x, (A * T) *ᵥ x =
      ((∑ l, x l • b l : LinearMap.range A.mulVecLin) : α → K) := fun x => by
    rw [← Matrix.mulVec_mulVec, hT, Matrix.mulVec_sum, Submodule.coe_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Matrix.mulVec_smul, Submodule.coe_smul, ← hw l]
    rfl
  have hinj : LinearMap.ker (Matrix.toLin' (A * T)) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro x hx
    have h1 : ∑ l, x l • b l = 0 := Subtype.ext (by
      rw [← hAT]
      exact hx)
    exact funext fun l => Fintype.linearIndependent_iff.1 b.linearIndependent x h1 l
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective _ hinj
  refine ⟨LinearMap.toMatrix' g, T, ?_⟩
  rw [Matrix.mul_assoc, ← LinearMap.toMatrix'_toLin' (A * T), ← LinearMap.toMatrix'_comp, hg,
    LinearMap.toMatrix'_id]

theorem card_mul_rank_le_rank_one_kronecker [Fintype α] [Fintype β] [Fintype D] [DecidableEq D]
    (A : Matrix α β K) :
    Fintype.card D * A.rank ≤ ((1 : Matrix D D K) ⊗ₖ A).rank := by
  obtain ⟨S, T, hST⟩ := exists_mul_mul_eq_one A
  have h : ((1 : Matrix D D K) ⊗ₖ S) * ((1 : Matrix D D K) ⊗ₖ A) *
      ((1 : Matrix D D K) ⊗ₖ T) = 1 := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, mul_one, mul_one, hST,
      Matrix.one_kronecker_one]
  have h2 := Matrix.rank_one (n := D × Fin A.rank) (R := K)
  rw [← h, Fintype.card_prod, Fintype.card_fin] at h2
  rw [← h2]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

theorem rank_sum_kronecker_le [Fintype α] [Fintype β] [Fintype D] {ι : Type*} [Fintype ι]
    [DecidableEq ι] [DecidableEq β] {ρ : ℕ}
    (R : ι → Matrix D D K) (Δ : ι → Matrix α β K)
    (hR : ∀ i j, R i * R j = if i = j then R i else 0) (hΔ : ∀ i, (Δ i).rank ≤ ρ) :
    (∑ i, R i ⊗ₖ Δ i).rank ≤ Fintype.card D * ρ := by
  choose U V hUV using fun i => exists_factor_of_rank_le (hΔ i)
  have h : ∑ i, R i ⊗ₖ Δ i = (∑ i, R i ⊗ₖ U i) * (∑ j, R j ⊗ₖ V j) := by
    rw [Matrix.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mul_sum, Finset.sum_eq_single i]
    · rw [← Matrix.mul_kronecker_mul, hR, ite_eq_left rfl, ← hUV]
    · intro j _ hj
      rw [← Matrix.mul_kronecker_mul, hR, ite_eq_right (fun h => hj h.symm), Matrix.zero_kronecker]
    · intro h
      exact absurd (Finset.mem_univ i) h
  rw [h]
  refine (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_le_card_width _).trans ?_)
  simp

theorem rank_add_le [Fintype α] [Fintype β] (A B : Matrix α β K) :
    (A + B).rank ≤ A.rank + B.rank := by
  unfold Matrix.rank
  have e : (A + B).mulVecLin = A.mulVecLin + B.mulVecLin :=
    LinearMap.ext fun x => Matrix.add_mulVec A B x
  rw [e]
  exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)

theorem rank_neg [Fintype β] (A : Matrix α β K) : (-A).rank = A.rank := by
  unfold Matrix.rank
  have e : (-A).mulVecLin = -A.mulVecLin := LinearMap.ext fun x => Matrix.neg_mulVec x A
  rw [e, LinearMap.range_neg]

theorem rank_sub_le [Fintype α] [Fintype β] (A B : Matrix α β K) :
    (A - B).rank ≤ A.rank + B.rank := by
  rw [sub_eq_add_neg, ← rank_neg B]
  exact rank_add_le A (-B)

theorem rank_smul_le [Fintype α] [Fintype β] [DecidableEq α] (c : K) (A : Matrix α β K) :
    (c • A).rank ≤ A.rank := by
  rw [show c • A = (c • (1 : Matrix α α K)) * A by rw [Matrix.smul_mul, Matrix.one_mul]]
  exact Matrix.rank_mul_le_right _ _

theorem rank_sum_le [Fintype α] [Fintype β] {ι : Type*} (s : Finset ι) (A : ι → Matrix α β K) :
    (∑ i ∈ s, A i).rank ≤ ∑ i ∈ s, (A i).rank := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (rank_add_le _ _).trans (add_le_add le_rfl ih)

theorem rank_map_le [Fintype α] [Fintype β] {k : Type*} [Field k] [DecidableEq β]
    (φ : k →+* K) (A : Matrix α β k) :
    (A.map φ).rank ≤ A.rank := by
  obtain ⟨U, V, hUV⟩ := exists_rank_factor A
  refine (congrArg (fun M : Matrix α β k => (M.map φ).rank) hUV).trans_le ?_
  rw [Matrix.map_mul]
  exact (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_le_card_width _).trans (by simp))

theorem sum_kronecker {ι γ δ : Type*} (s : Finset ι) (A : ι → Matrix α β K)
    (B : Matrix γ δ K) : (∑ i ∈ s, A i) ⊗ₖ B = ∑ i ∈ s, A i ⊗ₖ B := by
  ext i j
  simp [Matrix.sum_apply, Finset.sum_mul]

theorem kronecker_sum {ι γ δ : Type*} (s : Finset ι) (A : Matrix α β K)
    (B : ι → Matrix γ δ K) : A ⊗ₖ (∑ i ∈ s, B i) = ∑ i ∈ s, A ⊗ₖ B i := by
  ext i j
  simp [Matrix.sum_apply, Finset.mul_sum]

theorem kronecker_sub {γ δ : Type*} (A : Matrix α β K) (B C : Matrix γ δ K) :
    A ⊗ₖ (B - C) = A ⊗ₖ B - A ⊗ₖ C := by
  ext i j
  simp [mul_sub]

end B0074
