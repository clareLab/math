module

public import B0163.Powers.Eigenprojection
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Eval

@[expose] public section

namespace B0163

open Matrix

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def genericEmbedding (K : Type*) [Field K] :
    K →+* FractionRing (MvPolynomial ℕ K) :=
  (algebraMap (MvPolynomial ℕ K) (FractionRing (MvPolynomial ℕ K))).comp MvPolynomial.C

noncomputable def genericCoefficient (K : Type*) [Field K] (j : ℕ) :
    FractionRing (MvPolynomial ℕ K) :=
  algebraMap (MvPolynomial ℕ K) (FractionRing (MvPolynomial ℕ K)) (MvPolynomial.X j)

omit [DecidableEq ι] in
theorem rank_sum_smul_le_generic (s : Finset ℕ) (Z : ℕ → Matrix ι ι K) (γ : ℕ → K) :
    (∑ j ∈ s, γ j • Z j).rank ≤
      (∑ j ∈ s, genericCoefficient K j • (Z j).map (genericEmbedding K)).rank := by
  set M : Matrix ι ι (MvPolynomial ℕ K) := ∑ j ∈ s, (MvPolynomial.X j : MvPolynomial ℕ K) •
      (Z j).map (MvPolynomial.C : K →+* MvPolynomial ℕ K)
    with hM
  have h := rank_map_le_of_section (MvPolynomial.C : K →+* MvPolynomial ℕ K) (MvPolynomial.eval γ)
    (fun x => MvPolynomial.eval_C x)
    (algebraMap (MvPolynomial ℕ K) (FractionRing (MvPolynomial ℕ K)))
    (IsFractionRing.injective _ _) M
  have e1 : M.map (MvPolynomial.eval γ) = ∑ j ∈ s, γ j • Z j := by
    ext a b
    simp [hM, Matrix.sum_apply, map_sum]
  have e2 : M.map (algebraMap (MvPolynomial ℕ K) (FractionRing (MvPolynomial ℕ K))) =
      ∑ j ∈ s, genericCoefficient K j • (Z j).map (genericEmbedding K) := by
    ext a b
    simp [hM, Matrix.sum_apply, map_sum, genericCoefficient, genericEmbedding]
    exact Finset.sum_congr rfl fun j _ => (Algebra.smul_def _ _).symm
  rw [e1, e2] at h
  exact h

theorem rank_sum_pow_mul_le {m : ℕ} (hm : (m : K) ≠ 0) {ζ : K} (hζ : IsPrimitiveRoot ζ m)
    (A : Matrix ι ι K) (hA : A ^ m = 1) (Z : ℕ → Matrix ι ι K) (hZ : ∀ j, Z j * A = A * Z j)
    (e : ℕ)
    (he : (∑ j ∈ Finset.range m, genericCoefficient K j • (Z j).map (genericEmbedding K)).rank ≤
      e)
    (l : ℕ) (hl : l ≤ m) :
    (∑ j ∈ Finset.range l, A ^ (l - 1 - j) * Z j).rank ≤ e := by
  set P : Fin m → Matrix ι ι K := fun i => eigenprojection A m (ζ ^ (i : ℕ)) with hP
  set ψ := genericEmbedding K
  set N := ∑ j ∈ Finset.range m, genericCoefficient K j • (Z j).map ψ with hN
  have hm0 : m ≠ 0 := fun h => hm (by rw [h, Nat.cast_zero])
  have hpow : ∀ i : ℕ, (ζ ^ i) ^ m = 1 := fun i => by
    rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
  have hne : ∀ i : ℕ, ζ ^ i ≠ 0 := fun i => pow_ne_zero _ (hζ.ne_zero hm0)
  have hPsum : ∑ i, P i = 1 := sum_eigenprojection hm hζ
  have hPP : ∀ i l, P i * P l = if i = l then P i else 0 :=
    eigenprojection_mul_eigenprojection_fin hm hA hζ
  have hZP : ∀ j i, Z j * P i = P i * Z j := fun j i => commute_eigenprojection (hZ j) m _
  have hblock : ∀ i : Fin m, (∑ j ∈ Finset.range l, A ^ (l - 1 - j) * Z j) * P i =
      ∑ j ∈ Finset.range m,
        (if j < l then (ζ ^ (i : ℕ)) ^ (l - 1 - j) else 0) • (Z j * P i) := by
    intro i
    rw [← Finset.sum_range_add_sum_Ico _ hl, Finset.sum_mul]
    have hzero : ∑ j ∈ Finset.Ico l m,
        (if j < l then (ζ ^ (i : ℕ)) ^ (l - 1 - j) else 0) • (Z j * P i) = 0 :=
      Finset.sum_eq_zero fun j hj => by
        rw [ite_eq_right (not_lt.2 (Finset.mem_Ico.1 hj).1), zero_smul]
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [ite_eq_left (Finset.mem_range.1 hj)]
    have hc : Commute (Z j) (A ^ (l - 1 - j)) := Commute.pow_right (hZ j) _
    rw [← hc.eq, Matrix.mul_assoc, pow_mul_eigenprojection hA (hpow _) (hne _),
      Matrix.mul_smul]
  have hbound : ∀ i : Fin m,
      ((∑ j ∈ Finset.range l, A ^ (l - 1 - j) * Z j) * P i).rank ≤ (N * (P i).map ψ).rank := by
    intro i
    rw [hblock i]
    refine (rank_sum_smul_le_generic _ _ _).trans (le_of_eq ?_)
    congr 1
    rw [hN, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.map_mul, Matrix.smul_mul]
  have hPP' : ∀ i l, (P i).map ψ * (P l).map ψ = if i = l then (P i).map ψ else 0 := by
    intro i l
    rw [← Matrix.map_mul, hPP]
    split_ifs
    · rfl
    · exact Matrix.map_zero _ (map_zero ψ)
  have hNP : ∀ i, N * (P i).map ψ = (P i).map ψ * N := by
    intro i
    rw [hN, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, ← Matrix.map_mul, ← Matrix.map_mul, hZP]
  calc (∑ j ∈ Finset.range l, A ^ (l - 1 - j) * Z j).rank
      ≤ ∑ i, ((∑ j ∈ Finset.range l, A ^ (l - 1 - j) * Z j) * P i).rank :=
        rank_le_sum_rank_mul P hPsum _
    _ ≤ ∑ i, (N * (P i).map ψ).rank := Finset.sum_le_sum fun i _ => hbound i
    _ ≤ N.rank := sum_rank_mul_le _ hPP' N hNP
    _ ≤ e := he

end B0163
