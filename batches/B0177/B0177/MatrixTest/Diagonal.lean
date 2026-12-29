module

public import B0177.MatrixTest.Shift
public import B0177.Length.Example

@[expose] public noncomputable section

namespace B0177

open Matrix PPFormula

universe u

namespace MatrixTest

variable {R : Type u} [Ring R] {p : ℕ}

theorem dyadic_commute {b : ℕ} (hb : b ≤ 1) :
    (level R p + 1) * dyadic R p b = dyadic R p b * level R p := by
  ext i j
  rw [level, ← diagonal_one, diagonal_add, diagonal_mul, mul_diagonal]
  simp only [dyadic, Matrix.of_apply]
  split
  next h =>
    rw [mul_one, one_mul, ← Nat.cast_add_one]
    have := log_two_eq_succ hb h
    have := log_two_le_of_lt (p := p) i.2
    congr 1
    omega
  next => rw [mul_zero, zero_mul]

variable {M : Type*} [AddCommGroup M] [Module R M]

theorem dyadic_apply {b : ℕ} (x : Fin (size p) → M) {i j : Fin (size p)}
    (h : (i : ℕ) + 1 = 2 * ((j : ℕ) + 1) + b) : smulVec (dyadic R p b) x i = x j := by
  simp only [smulVec_apply, dyadic, Matrix.of_apply]
  rw [Finset.sum_eq_single j]
  · rw [ite_eq_left h, one_smul]
  · intro l _ hl
    have : (l : ℕ) ≠ j := fun e => hl (Fin.ext e)
    rw [ite_eq_right (by omega), zero_smul]
  · exact fun hn => (hn (Finset.mem_univ _)).elim

theorem dyadic_zero {b : ℕ} (x : Fin (size p) → M) {i : Fin (size p)}
    (h : ∀ j : ℕ, (i : ℕ) + 1 ≠ 2 * (j + 1) + b) : smulVec (dyadic R p b) x i = 0 := by
  simp only [smulVec_apply, dyadic, Matrix.of_apply]
  exact Finset.sum_eq_zero fun j _ => by rw [ite_eq_right (h j), zero_smul]

theorem level_apply (x : Fin (size p) → M) (i : Fin (size p)) :
    smulVec (level R p) x i = ((p - Nat.log 2 ((i : ℕ) + 1) : ℕ) : R) • x i := by
  simp [smulVec_apply, level, Matrix.diagonal_apply, ite_smul]

theorem level_zero {x : Fin (size p) → M} (hx : x ∈ (image (level R p)).sol M)
    {i : Fin (size p)} (h : 2 ^ p ≤ (i : ℕ) + 1) : x i = 0 := by
  rw [image, mem_map_sol] at hx
  obtain ⟨y, _, rfl⟩ := hx
  have : p ≤ Nat.log 2 ((i : ℕ) + 1) := Nat.le_log_of_pow_le one_lt_two h
  rw [level_apply, Nat.sub_eq_zero_of_le this, Nat.cast_zero, zero_smul]

theorem joint_kernel :
    (PPFormula.graph (fromCols (dyadic R p 0) (dyadic R p 1))
      ((image (level R p)).prod (image (level R p)))).zeroFiber.Implies (bot _) := by
  refine implies_of_sumElim fun M _ _ x y h => ?_
  rw [mem_kernel_sol, mem_prod_sol, fromCols_smulVec] at h
  rw [mem_bot_sol, sumElim_eq_zero]
  have hz (i : Fin (size p)) : x i = 0 ∧ y i = 0 := by
    by_cases hl : 2 ^ p ≤ (i : ℕ) + 1
    · exact ⟨level_zero h.1.1 hl, level_zero h.1.2 hl⟩
    have hpow : 2 ^ (p + 1) = 2 * 2 ^ p := by rw [pow_succ, mul_comm]
    have h₀ : 2 * (i : ℕ) + 1 < size p := by unfold size; omega
    have h₁ : 2 * (i : ℕ) + 2 < size p := by unfold size; omega
    have e₀ := congrFun h.2 ⟨2 * i + 1, h₀⟩
    have e₁ := congrFun h.2 ⟨2 * i + 2, h₁⟩
    simp only [Pi.add_apply, Pi.zero_apply] at e₀ e₁
    rw [dyadic_apply (j := i) _ (by simp; ring), dyadic_zero _ (fun j => by simp; omega),
      add_zero] at e₀
    rw [dyadic_zero _ (fun j => by simp; omega), dyadic_apply (j := i) _ (by simp; ring),
      zero_add] at e₁
    exact ⟨e₀, e₁⟩
  exact ⟨funext fun i => (hz i).1, funext fun i => (hz i).2⟩

theorem projection (h : 0 < size p) :
    ((kerSmul p).inf (rangeSmul p) : PPFormula R Unit).Implies
      (mapFun (fun _ => (⟨0, h⟩ : Fin (size p))) (intersection (level R p))) := by
  intro M _ _ x hx
  have ex : x = fun _ => x () := funext fun _ => rfl
  rw [ex, mem_inf_sol, mem_kerSmul_sol, mem_rangeSmul_sol] at hx
  obtain ⟨hx, y, hy⟩ := hx
  let i : Fin (size p) := ⟨0, h⟩
  rw [mem_mapFun_sol]
  refine ⟨Pi.single i (x ()), ?_, funext fun _ => Pi.single_eq_same i _⟩
  rw [intersection, image, mem_inf_sol, mem_map_sol, mem_ker_sol]
  refine ⟨⟨Pi.single i y, mem_top_sol _, ?_⟩, ?_⟩
  · ext j
    rw [level_apply]
    by_cases hj : j = i
    · subst j
      simp [i, hy]
    · simp [hj]
  · ext j
    rw [level_apply]
    by_cases hj : j = i
    · subst j
      simp [i, hx]
    · simp [hj]

theorem rankOf_sq_of_test (r : SylvesterRank R) (h : r.SatisfiesMatrixTest (size p)) :
    r.rankOf ((p : R) ^ 2) = r.rankOf (p : R) := by
  have hp : 0 < size p := by
    unfold size
    have : 2 ≤ 2 ^ (p + 1) := Nat.le_self_pow (by omega) 2
    omega
  have he := dim_le_of_implies r (projection hp)
  unfold mapFun at he
  replace he := he.trans (dim_map_le r _ _)
  rw [dim_kerSmul_inf_rangeSmul, dim_intersection] at he
  have hk := dim_le_of_implies r (joint_kernel (p := p))
  rw [dim_bot] at hk
  have hj := dim_eq_kernel_add_map r (fromCols (dyadic R p 0) (dyadic R p 1))
    ((image (level R p)).prod (image (level R p)))
  rw [dim_prod, dim_image, dim_fromCols] at hj
  have hh := h (level R p) (dyadic R p 0) (dyadic R p 1)
  rw [dyadic_commute (by decide : 0 ≤ 1), dyadic_commute le_rfl, sub_self, sub_self,
    r.rank_zero] at hh
  exact le_antisymm (by rw [pow_two]; exact r.rankOf_mul_le _ _) (by linarith)

end MatrixTest

end B0177
