module

public import B0167.Permanent.Block

@[expose] public section

namespace B0167

open Finset

noncomputable section

variable {n : ℕ}

def IsRatioBounded (W : Matrix (Fin n) (Fin n) ℝ) (L : ℝ) : Prop :=
  (∀ i j, 0 < W i j) ∧ ∀ i j k l, W i j ≤ L * W k l

theorem IsRatioBounded.one_le {W : Matrix (Fin n) (Fin n) ℝ} {L : ℝ} (hW : IsRatioBounded W L)
    (i : Fin n) : 1 ≤ L := by
  have h := hW.2 i i i i
  have hp := hW.1 i i
  by_contra hL
  push Not at hL
  have : L * W i i < 1 * W i i := mul_lt_mul_of_pos_right hL hp
  linarith

theorem prod_eq_mul_mul_prod_erase (f : Fin n → ℝ) {a b : Fin n} (hab : a ≠ b) :
    ∏ i, f i = f a * f b * ∏ i ∈ (univ.erase a).erase b, f i := by
  rw [← Finset.mul_prod_erase univ f (mem_univ a),
    ← Finset.mul_prod_erase (univ.erase a) f (mem_erase.2 ⟨hab.symm, mem_univ b⟩), mul_assoc]

theorem permWeight_le_mul_permWeight_mul_swap {W : Matrix (Fin n) (Fin n) ℝ} {L : ℝ}
    (hW : IsRatioBounded W L) {R C : Finset (Fin n)} (σ : Equiv.Perm (Fin n)) (a b : Fin n)
    (hab : (∀ i, i ∈ R ↔ σ i ∈ C) → a ∈ R ∧ b ∈ R) :
    permWeight (blockMatrix W R C) σ ≤
      L ^ 2 * permWeight (blockMatrix W R C) (σ * Equiv.swap a b) := by
  have hnn := blockMatrix_nonneg (fun i j => (hW.1 i j).le) R C
  have hL := hW.one_le a
  by_cases h0 : permWeight (blockMatrix W R C) σ = 0
  · rw [h0]
    exact mul_nonneg (by positivity) (permWeight_nonneg hnn _)
  have hσ := mem_iff_of_permWeight_blockMatrix_ne_zero h0
  obtain ⟨ha, hb⟩ := hab hσ
  by_cases heq : a = b
  · rw [heq, Equiv.swap_self, ← Equiv.Perm.one_def, mul_one]
    have : 1 ≤ L ^ 2 := one_le_pow₀ hL
    have hp := permWeight_nonneg hnn σ
    nlinarith
  have hM : ∀ i, i ∈ R → ∀ j, j ∈ C → blockMatrix W R C i j = W i j := by
    intro i hi j hj
    simp only [blockMatrix, ite_eq_left hi, ite_eq_left hj]
  unfold permWeight
  rw [prod_eq_mul_mul_prod_erase _ heq, prod_eq_mul_mul_prod_erase _ heq]
  have hrest : ∏ i ∈ (univ.erase a).erase b, blockMatrix W R C i ((σ * Equiv.swap a b) i) =
      ∏ i ∈ (univ.erase a).erase b, blockMatrix W R C i (σ i) := by
    refine Finset.prod_congr rfl fun i hi => ?_
    have hib : i ≠ b := (mem_erase.1 hi).1
    have hia : i ≠ a := (mem_erase.1 (mem_erase.1 hi).2).1
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hia hib]
  rw [hrest]
  simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
  rw [hM a ha _ ((hσ a).1 ha), hM b hb _ ((hσ b).1 hb), hM a ha _ ((hσ b).1 hb),
    hM b hb _ ((hσ a).1 ha)]
  have hP : 0 ≤ ∏ i ∈ (univ.erase a).erase b, blockMatrix W R C i (σ i) :=
    Finset.prod_nonneg fun i _ => hnn i (σ i)
  have h1 := hW.2 a (σ a) a (σ b)
  have h2 := hW.2 b (σ b) b (σ a)
  have h3 := hW.1 a (σ a)
  have h4 := hW.1 b (σ b)
  have h5 := hW.1 a (σ b)
  have h6 := hW.1 b (σ a)
  have h12 : W a (σ a) * W b (σ b) ≤ L ^ 2 * (W a (σ b) * W b (σ a)) := by
    calc W a (σ a) * W b (σ b) ≤ (L * W a (σ b)) * (L * W b (σ a)) :=
          mul_le_mul h1 h2 h4.le (by nlinarith)
      _ = L ^ 2 * (W a (σ b) * W b (σ a)) := by ring
  calc W a (σ a) * W b (σ b) * ∏ i ∈ (univ.erase a).erase b, blockMatrix W R C i (σ i)
      ≤ L ^ 2 * (W a (σ b) * W b (σ a)) *
          ∏ i ∈ (univ.erase a).erase b, blockMatrix W R C i (σ i) :=
        mul_le_mul_of_nonneg_right h12 hP
    _ = _ := by ring

theorem rowMarginal_block_le_row {W : Matrix (Fin n) (Fin n) ℝ} {L : ℝ}
    (hW : IsRatioBounded W L) {R C : Finset (Fin n)} {r r' : Fin n} (hr : r ∈ R)
    (hr' : r' ∈ R) (c : Fin n) :
    rowMarginal (permanentLaw (blockMatrix W R C)) r' c ≤
      L ^ 2 * rowMarginal (permanentLaw (blockMatrix W R C)) r c := by
  have hnn := blockMatrix_nonneg (fun i j => (hW.1 i j).le) R C
  rw [rowMarginal_permanentLaw, rowMarginal_permanentLaw, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (Finset.sum_nonneg fun τ _ => permWeight_nonneg hnn τ)
  have hre : (∑ σ, if σ r = c then permWeight (blockMatrix W R C) σ else 0) =
      ∑ σ, if (σ * Equiv.swap r r') r = c then
        permWeight (blockMatrix W R C) (σ * Equiv.swap r r') else 0 :=
    (Equiv.sum_comp (Equiv.mulRight (Equiv.swap r r'))
      (fun σ => if σ r = c then permWeight (blockMatrix W R C) σ else 0)).symm
  rw [hre, Finset.mul_sum]
  refine Finset.sum_le_sum fun σ _ => ?_
  simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left]
  split_ifs
  · exact permWeight_le_mul_permWeight_mul_swap hW σ r r' fun _ => ⟨hr, hr'⟩
  · rw [mul_zero]

theorem rowMarginal_block_le_column {W : Matrix (Fin n) (Fin n) ℝ} {L : ℝ}
    (hW : IsRatioBounded W L) {R C : Finset (Fin n)} {c c' : Fin n} (hc : c ∈ C)
    (hc' : c' ∈ C) (r : Fin n) :
    rowMarginal (permanentLaw (blockMatrix W R C)) r c' ≤
      L ^ 2 * rowMarginal (permanentLaw (blockMatrix W R C)) r c := by
  have hnn := blockMatrix_nonneg (fun i j => (hW.1 i j).le) R C
  rw [rowMarginal_permanentLaw, rowMarginal_permanentLaw, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (Finset.sum_nonneg fun τ _ => permWeight_nonneg hnn τ)
  have hre : (∑ σ, if σ r = c then permWeight (blockMatrix W R C) σ else 0) =
      ∑ σ, if (Equiv.swap c c' * σ) r = c then
        permWeight (blockMatrix W R C) (Equiv.swap c c' * σ) else 0 :=
    (Equiv.sum_comp (Equiv.mulLeft (Equiv.swap c c'))
      (fun σ => if σ r = c then permWeight (blockMatrix W R C) σ else 0)).symm
  rw [hre, Finset.mul_sum]
  refine Finset.sum_le_sum fun σ _ => ?_
  by_cases hσ : σ r = c'
  · have h1 : (Equiv.swap c c' * σ) r = c := by
      rw [Equiv.Perm.mul_apply, hσ, Equiv.swap_apply_right]
    rw [ite_eq_left hσ, ite_eq_left h1, Equiv.swap_mul_eq_mul_swap]
    refine permWeight_le_mul_permWeight_mul_swap hW σ _ _ fun hS => ⟨?_, ?_⟩
    · exact (hS _).2 (by rw [perm_apply_inv_self]; exact hc)
    · exact (hS _).2 (by rw [perm_apply_inv_self]; exact hc')
  · rw [ite_eq_right hσ]
    exact mul_nonneg (sq_nonneg L) (by split_ifs <;> first | exact le_rfl |
      exact permWeight_nonneg hnn _)

theorem sum_ite_apply_eq_of_mem {ν : Equiv.Perm (Fin n) → ℝ} {R : Finset (Fin n)} (c : Fin n)
    (σ : Equiv.Perm (Fin n)) (h : σ⁻¹ c ∈ R) :
    ∑ r ∈ R, (if σ r = c then ν σ else 0) = ν σ := by
  rw [Finset.sum_eq_single_of_mem (σ⁻¹ c) h, ite_eq_left (perm_apply_inv_self σ c)]
  intro b _ hb
  rw [ite_eq_right]
  intro h'
  exact hb (by rw [← h', perm_inv_apply_self])

theorem sum_rowMarginal_block_column {W : Matrix (Fin n) (Fin n) ℝ} (hW : ∀ i j, 0 < W i j)
    {R C : Finset (Fin n)} (hRC : R.card = C.card) {c : Fin n} (hc : c ∈ C) :
    ∑ r ∈ R, rowMarginal (permanentLaw (blockMatrix W R C)) r c = 1 := by
  have hnn := blockMatrix_nonneg (fun i j => (hW i j).le) R C
  have hZ := (sum_permWeight_blockMatrix_pos hW hRC).ne'
  have hlaw := isLaw_permanentLaw_of_ne hnn hZ
  unfold rowMarginal
  rw [Finset.sum_comm, ← hlaw.2]
  refine Finset.sum_congr rfl fun σ _ => ?_
  by_cases h0 : permanentLaw (blockMatrix W R C) σ = 0
  · rw [h0]
    exact Finset.sum_eq_zero fun r _ => by split_ifs <;> rfl
  have hw : permWeight (blockMatrix W R C) σ ≠ 0 := fun h => h0 (by
    unfold permanentLaw
    rw [show (∏ i, blockMatrix W R C i (σ i)) = permWeight (blockMatrix W R C) σ from rfl, h,
      zero_div])
  have hσ := mem_iff_of_permWeight_blockMatrix_ne_zero hw
  exact sum_ite_apply_eq_of_mem c σ ((hσ _).2 (by rw [perm_apply_inv_self]; exact hc))

theorem sum_rowMarginal_block_row {W : Matrix (Fin n) (Fin n) ℝ} (hW : ∀ i j, 0 < W i j)
    {R C : Finset (Fin n)} (hRC : R.card = C.card) {r : Fin n} (hr : r ∈ R) :
    ∑ c ∈ C, rowMarginal (permanentLaw (blockMatrix W R C)) r c = 1 := by
  have hnn := blockMatrix_nonneg (fun i j => (hW i j).le) R C
  have hZ := (sum_permWeight_blockMatrix_pos hW hRC).ne'
  have hlaw := isLaw_permanentLaw_of_ne hnn hZ
  unfold rowMarginal
  rw [Finset.sum_comm, ← hlaw.2]
  refine Finset.sum_congr rfl fun σ _ => ?_
  by_cases h0 : permanentLaw (blockMatrix W R C) σ = 0
  · rw [h0]
    exact Finset.sum_eq_zero fun r _ => by split_ifs <;> rfl
  have hw : permWeight (blockMatrix W R C) σ ≠ 0 := fun h => h0 (by
    unfold permanentLaw
    rw [show (∏ i, blockMatrix W R C i (σ i)) = permWeight (blockMatrix W R C) σ from rfl, h,
      zero_div])
  have hσ := mem_iff_of_permWeight_blockMatrix_ne_zero hw
  rw [Finset.sum_eq_single_of_mem (σ r) ((hσ r).1 hr), ite_eq_left rfl]
  intro b _ hb
  rw [ite_eq_right fun h => hb h.symm]

theorem one_le_card_mul_rowMarginal_row {W : Matrix (Fin n) (Fin n) ℝ} {L : ℝ}
    (hW : IsRatioBounded W L) {R C : Finset (Fin n)} (hRC : R.card = C.card) {r c : Fin n}
    (hr : r ∈ R) (hc : c ∈ C) :
    1 ≤ R.card * L ^ 2 * rowMarginal (permanentLaw (blockMatrix W R C)) r c := by
  rw [← sum_rowMarginal_block_column hW.1 hRC hc, mul_assoc, ← nsmul_eq_mul,
    ← Finset.sum_const]
  exact Finset.sum_le_sum fun r' hr' => rowMarginal_block_le_row hW hr hr' c

theorem one_le_card_mul_rowMarginal_column {W : Matrix (Fin n) (Fin n) ℝ} {L : ℝ}
    (hW : IsRatioBounded W L) {R C : Finset (Fin n)} (hRC : R.card = C.card) {r c : Fin n}
    (hr : r ∈ R) (hc : c ∈ C) :
    1 ≤ C.card * L ^ 2 * rowMarginal (permanentLaw (blockMatrix W R C)) r c := by
  rw [← sum_rowMarginal_block_row hW.1 hRC hr, mul_assoc, ← nsmul_eq_mul,
    ← Finset.sum_const]
  exact Finset.sum_le_sum fun c' hc' => rowMarginal_block_le_column hW hc hc' r

end

end B0167
