module

public import B0163.Powers.Shift
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.Algebra.Ring.GeomSum

@[expose] public section

namespace B0163

open Matrix

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem geom_sum_eq_zero_of_pow_eq_one {x : K} {m : ℕ} (hx : x ^ m = 1) (hx1 : x ≠ 1) :
    ∑ j ∈ Finset.range m, x ^ j = 0 := by
  have h := geom_sum_mul x m
  rw [hx, sub_self] at h
  exact (mul_eq_zero.1 h).resolve_right (sub_ne_zero.2 hx1)

noncomputable def eigenprojection (A : Matrix ι ι K) (m : ℕ) (μ : K) : Matrix ι ι K :=
  (m : K)⁻¹ • ∑ j ∈ Finset.range m, μ⁻¹ ^ j • A ^ j

theorem commute_eigenprojection {A N : Matrix ι ι K} (h : N * A = A * N) (m : ℕ) (μ : K) :
    N * eigenprojection A m μ = eigenprojection A m μ * N := by
  have hc : Commute N A := h
  have : Commute N (eigenprojection A m μ) := by
    unfold eigenprojection
    exact Commute.smul_right (Commute.sum_right _ _ _ fun j _ =>
      Commute.smul_right (hc.pow_right j) _) _
  exact this

theorem mul_eigenprojection {A : Matrix ι ι K} {m : ℕ} (hA : A ^ m = 1) {μ : K}
    (hμ : μ ^ m = 1) (hμ0 : μ ≠ 0) :
    A * eigenprojection A m μ = μ • eigenprojection A m μ := by
  set S := ∑ j ∈ Finset.range m, μ⁻¹ ^ j • A ^ j with hS
  have h1 : ∑ j ∈ Finset.range (m + 1), μ⁻¹ ^ j • A ^ j = S + 1 := by
    rw [Finset.sum_range_succ, hA, inv_pow, hμ, inv_one, one_smul]
  have h2 : ∑ j ∈ Finset.range (m + 1), μ⁻¹ ^ j • A ^ j =
      ∑ j ∈ Finset.range m, μ⁻¹ ^ (j + 1) • A ^ (j + 1) + 1 := by
    rw [Finset.sum_range_succ', pow_zero, pow_zero, one_smul]
  have h3 : A * S = μ • ∑ j ∈ Finset.range m, μ⁻¹ ^ (j + 1) • A ^ (j + 1) := by
    rw [hS, Finset.mul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hs : μ * μ⁻¹ ^ (j + 1) = μ⁻¹ ^ j := by
      rw [pow_succ, mul_comm μ (μ⁻¹ ^ j * μ⁻¹), mul_assoc, inv_mul_cancel₀ hμ0, mul_one]
    rw [Matrix.mul_smul, ← pow_succ', smul_smul, hs]
  have h4 : ∑ j ∈ Finset.range m, μ⁻¹ ^ (j + 1) • A ^ (j + 1) = S := by
    have := h2.symm.trans h1
    exact add_right_cancel this
  unfold eigenprojection
  rw [← hS, Matrix.mul_smul, h3, h4, smul_comm]

theorem pow_mul_eigenprojection {A : Matrix ι ι K} {m : ℕ} (hA : A ^ m = 1) {μ : K}
    (hμ : μ ^ m = 1) (hμ0 : μ ≠ 0) (n : ℕ) :
    A ^ n * eigenprojection A m μ = μ ^ n • eigenprojection A m μ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ' A n, Matrix.mul_assoc, ih, Matrix.mul_smul, mul_eigenprojection hA hμ hμ0,
      smul_smul, pow_succ μ n]

open Classical in
theorem eigenprojection_mul_eigenprojection {A : Matrix ι ι K} {m : ℕ} (hm : (m : K) ≠ 0)
    (hA : A ^ m = 1) {μ ν : K} (hμ : μ ^ m = 1) (hν : ν ^ m = 1) :
    eigenprojection A m μ * eigenprojection A m ν =
      if μ = ν then eigenprojection A m ν else 0 := by
  have hm0 : m ≠ 0 := fun h => hm (by rw [h, Nat.cast_zero])
  have hμ0 : μ ≠ 0 := fun h => by
    rw [h, zero_pow hm0] at hμ
    exact zero_ne_one hμ
  have hν0 : ν ≠ 0 := fun h => by
    rw [h, zero_pow hm0] at hν
    exact zero_ne_one hν
  have key : eigenprojection A m μ * eigenprojection A m ν =
      ((m : K)⁻¹ * ∑ j ∈ Finset.range m, (ν * μ⁻¹) ^ j) • eigenprojection A m ν := by
    conv_lhs => rw [eigenprojection]
    rw [Matrix.smul_mul, Finset.sum_mul, mul_smul, Finset.sum_smul]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.smul_mul, pow_mul_eigenprojection hA hν hν0, smul_smul, mul_pow,
      mul_comm (ν ^ j)]
  rw [key]
  by_cases h : μ = ν
  · rw [ite_eq_left h, h, mul_inv_cancel₀ hν0]
    simp [inv_mul_cancel₀ hm]
  · rw [ite_eq_right h]
    have hx : (ν * μ⁻¹) ^ m = 1 := by rw [mul_pow, inv_pow, hμ, hν, inv_one, mul_one]
    have hx1 : ν * μ⁻¹ ≠ 1 := fun e => h (by
      rw [mul_inv_eq_one₀ hμ0] at e
      exact e.symm)
    rw [geom_sum_eq_zero_of_pow_eq_one hx hx1, mul_zero, zero_smul]

theorem sum_eigenprojection {A : Matrix ι ι K} {m : ℕ} (hm : (m : K) ≠ 0) {ζ : K}
    (hζ : IsPrimitiveRoot ζ m) :
    ∑ i : Fin m, eigenprojection A m (ζ ^ (i : ℕ)) = 1 := by
  have hm0 : m ≠ 0 := fun h => hm (by rw [h, Nat.cast_zero])
  simp only [eigenprojection]
  rw [← Finset.smul_sum, Finset.sum_comm]
  have hterm : ∀ j ∈ Finset.range m, ∑ i : Fin m, (ζ ^ (i : ℕ))⁻¹ ^ j • A ^ j =
      (∑ i ∈ Finset.range m, ((ζ ^ j)⁻¹) ^ i) • A ^ j := by
    intro j _
    rw [Finset.sum_smul, Fin.sum_univ_eq_sum_range (fun i => ((ζ ^ i)⁻¹) ^ j • A ^ j) m]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    rw [inv_pow, inv_pow, ← pow_mul, ← pow_mul, Nat.mul_comm]
  rw [Finset.sum_congr rfl hterm, Finset.sum_eq_single 0]
  · simp only [pow_zero, inv_one, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_one, smul_smul, inv_mul_cancel₀ hm, one_smul]
  · intro j hj hj0
    have hjm : j < m := Finset.mem_range.1 hj
    have hx : ((ζ ^ j)⁻¹) ^ m = 1 := by
      rw [inv_pow, ← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow, inv_one]
    have hx1 : (ζ ^ j)⁻¹ ≠ 1 := fun e => hζ.pow_ne_one_of_pos_of_lt hj0 hjm (inv_eq_one.1 e)
    rw [geom_sum_eq_zero_of_pow_eq_one hx hx1, zero_smul]
  · intro h
    exact absurd (Finset.mem_range.2 (Nat.pos_of_ne_zero hm0)) h

theorem eigenprojection_mul_eigenprojection_fin {A : Matrix ι ι K} {m : ℕ} (hm : (m : K) ≠ 0)
    (hA : A ^ m = 1) {ζ : K} (hζ : IsPrimitiveRoot ζ m) (i l : Fin m) :
    eigenprojection A m (ζ ^ (i : ℕ)) * eigenprojection A m (ζ ^ (l : ℕ)) =
      if i = l then eigenprojection A m (ζ ^ (i : ℕ)) else 0 := by
  have hp : ∀ i : ℕ, (ζ ^ i) ^ m = 1 := fun i => by
    rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
  rw [eigenprojection_mul_eigenprojection hm hA (hp i) (hp l)]
  by_cases h : i = l
  · rw [ite_eq_left (by rw [h]), ite_eq_left h, h]
  · rw [ite_eq_right (fun e => h (Fin.ext (hζ.pow_inj i.2 l.2 e))), ite_eq_right h]

theorem rank_le_sum_rank_mul {n : ℕ} (P : Fin n → Matrix ι ι K) (hP : ∑ i, P i = 1)
    (M : Matrix ι ι K) : M.rank ≤ ∑ i, (M * P i).rank := by
  have e : M = ∑ i, M * P i := by rw [← Finset.mul_sum, hP, Matrix.mul_one]
  conv_lhs => rw [e]
  exact rank_sum_le _ _

omit [DecidableEq ι] in
theorem sum_rank_mul_le {n : ℕ} (P : Fin n → Matrix ι ι K)
    (hPP : ∀ i l, P i * P l = if i = l then P i else 0) (N : Matrix ι ι K)
    (hN : ∀ i, N * P i = P i * N) : ∑ i, (N * P i).rank ≤ N.rank := by
  classical
  choose S T hST using fun i => exists_mul_mul_eq_one (N * P i)
  let S' : Matrix (Σ i, Fin (N * P i).rank) ι K := Matrix.of fun a x => (S a.1 * P a.1) a.2 x
  let T' : Matrix ι (Σ i, Fin (N * P i).rank) K := Matrix.of fun x b => (P b.1 * T b.1) x b.2
  have key : S' * N * T' = 1 := by
    ext ⟨i, a⟩ ⟨l, b⟩
    have e : (S' * N * T') ⟨i, a⟩ ⟨l, b⟩ = (S i * P i * N * (P l * T l)) a b := rfl
    have hmid : P i * N * P l = N * (P i * P l) := by
      rw [← hN i, Matrix.mul_assoc]
    have e2 : S i * P i * N * (P l * T l) = S i * (N * (P i * P l)) * T l := by
      rw [show S i * P i * N * (P l * T l) = S i * (P i * N * P l) * T l by
        simp only [Matrix.mul_assoc], hmid]
    rw [e, e2, hPP]
    by_cases hil : i = l
    · subst hil
      rw [ite_eq_left rfl, hST i]
      by_cases hab : a = b
      · subst hab
        simp
      · rw [Matrix.one_apply_ne hab, Matrix.one_apply_ne]
        intro h
        exact hab (eq_of_heq (Sigma.mk.inj h).2)
    · rw [ite_eq_right hil]
      simp only [Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_apply]
      rw [Matrix.one_apply_ne (fun h => hil (congrArg Sigma.fst h))]
  have h := card_le_rank_of_mul_mul_eq_one N S' T' key
  rw [Fintype.card_sigma] at h
  simpa using h

end B0163
