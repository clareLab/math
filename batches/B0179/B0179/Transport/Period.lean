module

public import B0179.Transport.Powers

@[expose] public noncomputable section

namespace B0179

open B0177

open PPFormula Matrix

universe u

namespace PPFormula

open B0177.PPFormula

variable {R : Type u} [Ring R] {n : ℕ} (r : SylvesterRank R) (U Y : RM R n n)

def periodic (P : RM R n n) (h j : ℕ) :=
  ((ker (U ^ h - 1)).inf (ker (1 - P))).inf (ker (Y - U ^ j))

theorem mem_periodic {M : Type*} [AddCommGroup M] [Module R M] (P : RM R n n) (h j : ℕ)
    (x : Fin n → M) : x ∈ (periodic U Y P h j).sol M ↔
      (smulVec (U ^ h) x = x ∧ smulVec P x = x) ∧ smulVec Y x = smulVec (U ^ j) x := by
  simp only [periodic, mem_inf_sol, mem_ker_sol, sub_smulVec, sub_eq_zero, one_smulVec]
  rw [eq_comm (a := x)]

theorem imageDim_period_le (V : PPFormula R (Fin n)) (J : RM R n n) (h : ℕ)
    (hv : V.Implies (ker (U ^ h - 1))) :
    imageDim r V ((U ^ h - 1) * J) ≤ h * r.rank (U * J - J * U) := by
  refine le_trans (imageDim_le_of_eq r V ?_) (SylvesterRank.rank_pow_commutator r U J h)
  intro M _ _ x hx
  have he := hv M hx
  rw [mem_ker_sol, sub_smulVec, sub_eq_zero, one_smulVec] at he
  rw [mul_smulVec, sub_smulVec, one_smulVec, sub_smulVec, mul_smulVec, mul_smulVec, he]

theorem imageDim_increment_le (P J : RM R n n) (h j : ℕ) :
    imageDim r (periodic U Y P h j) ((Y - U ^ (j + 1)) * J) ≤
      r.rank (Y * J - J * U * Y) + (↑j + 1) * r.rank (U * J - J * U) := by
  let V := periodic U Y P h j
  let C := U ^ (j + 1) * J - J * U ^ (j + 1)
  have he := SylvesterRank.rank_pow_commutator r U J (j + 1)
  rw [Nat.cast_add_one] at he
  have hb : r.rank (Y * J - J * U * Y + -C) ≤
      r.rank (Y * J - J * U * Y) + (↑j + 1) * r.rank (U * J - J * U) :=
    (r.rank_add_le _ _).trans (add_le_add le_rfl (by rw [r.rank_neg]; exact he))
  refine le_trans (imageDim_le_of_eq r V ?_) hb
  intro M _ _ x hx
  have hy := ((mem_periodic U Y P h j x).mp hx).2
  unfold C
  simp only [pow_succ' U j, mul_smulVec, sub_smulVec, add_smulVec, neg_smulVec, hy]
  abel

theorem dim_periodic_last (P L : RM R n n) (h : ℕ) :
    (periodic U Y P h h).dim r ≤ r.rank (P - L * (Y - 1) * P) := by
  rw [← imageDim_one]
  refine imageDim_le_of_eq r _ fun M _ _ x hx => ?_
  obtain ⟨⟨hu, hp⟩, hy⟩ := (mem_periodic U Y P h h x).mp hx
  rw [sub_smulVec, mul_smulVec, hp, mul_smulVec, sub_smulVec, hy, hu,
    one_smulVec, sub_self, smulVec_zero, sub_zero]

theorem dim_le_of_parent (V : PPFormula R (Fin n)) (P Q : RM R n n)
    (hV : V.Implies (ker (1 - P))) {b : ℕ} (J L : Fin b → RM R n n) :
    V.dim r ≤ r.rank (P - Q * P) + r.rank (Q - ∑ i, L i * J i) +
      ∑ i, imageDim r V (J i) := by
  let Z := ∑ i, L i * J i
  have he := imageDim_add r V (1 - Z) Z
  rw [sub_add_cancel, imageDim_one] at he
  have hi : imageDim r V (1 - Z) ≤ r.rank (P - Q * P + (Q - Z)) := by
    refine imageDim_le_of_eq r V fun M _ _ x hx => ?_
    have hp := hV M hx
    rw [mem_ker_sol, sub_smulVec, sub_eq_zero, one_smulVec] at hp
    rw [sub_smulVec, add_smulVec, sub_smulVec, sub_smulVec, mul_smulVec, one_smulVec, ← hp]
    abel
  exact he.trans (add_le_add (hi.trans (r.rank_add_le _ _))
    ((imageDim_sum r V _ (fun i => L i * J i)).trans
      (Finset.sum_le_sum fun i _ => imageDim_mul _ _ _ _)))

theorem dim_periodic_step (P Q T : RM R n n) (J L : Fin 2 → RM R n n) (h j : ℕ)
    (hj : j < h) {δ : ℝ}
    (hp : r.rank (P - Q * P) ≤ δ) (hl : r.rank (Q - ∑ i, L i * J i) ≤ δ)
    (ht : ∀ i, r.rank ((1 - T) * J i) ≤ 2 * δ)
    (hu : ∀ i, r.rank (U * J i - J i * U) ≤ δ)
    (hy : ∀ i, r.rank (Y * J i - J i * U * Y) ≤ δ) :
    (periodic U Y P h j).dim r ≤ 2 * (periodic U Y T h (j + 1)).dim r +
      (4 * h + 8) * δ := by
  let V := periodic U Y P h j
  let W := periodic U Y T h (j + 1)
  have hb (i : Fin 2) : imageDim r V (J i) ≤ W.dim r + (2 * h + 3) * δ := by
    have h₁ := imageDim_period_le r U V (J i) h
      (implies_trans (inf_implies_left _ _) (inf_implies_left _ _))
    have h₂ := imageDim_increment_le r U Y P (J i) h j
    have h₃ := imageDim_le_rank r V ((1 - T) * J i)
    have h₄ := imageDim_le_of_constraints r V (J i) (U ^ h - 1) (1 - T) (Y - U ^ (j + 1))
    have hk : (j : ℝ) + 1 ≤ h := by exact_mod_cast hj
    change imageDim r V _ ≤ W.dim r + _ + _ + _ at h₄
    change imageDim r V _ ≤ _ at h₂
    linarith [ht i, hy i, mul_le_mul_of_nonneg_left (hu i) (Nat.cast_nonneg h),
      mul_le_mul hk (hu i) (r.rank_nonneg _) (Nat.cast_nonneg h)]
  have he := dim_le_of_parent r V P Q
    (implies_trans (inf_implies_left _ _) (inf_implies_right _ _)) J L
  simp only [Fin.sum_univ_two] at he hl
  change V.dim r ≤ 2 * W.dim r + _
  linarith [hb 0, hb 1]

end PPFormula

end B0179
