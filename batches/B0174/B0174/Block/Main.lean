module

public import B0174.Block.Gibbs
public import B0174.Block.Leverage
public import B0174.Block.Minimax
public import B0174.Block.Scaling

@[expose] public section

namespace B0174

open Matrix Module Statements Submodule Finset

noncomputable section

variable {s m w : ℕ}

def blockScaling (t : Fin s → ℝ) : Matrix (Fin s × Fin m) (Fin s × Fin m) ℂ :=
  diagonal fun k => (Real.exp (t k.1 / 2) : ℂ)

theorem blockScaling_neg_mul (t : Fin s → ℝ) :
    blockScaling (m := m) (-t) * blockScaling t = 1 := by
  rw [blockScaling, blockScaling, diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext k
  simp only [Pi.neg_apply, neg_div, ← Complex.ofReal_mul, ← Real.exp_add, neg_add_cancel,
    Real.exp_zero, Complex.ofReal_one]

theorem isUnit_det_blockScaling (t : Fin s → ℝ) : IsUnit (blockScaling (m := m) t).det := by
  have h := congrArg det (blockScaling_neg_mul (m := m) t)
  rw [det_mul, det_one] at h
  refine isUnit_iff_ne_zero.mpr fun h0 => ?_
  rw [h0, mul_zero] at h
  exact zero_ne_one h

theorem blockScaling_injective (t : Fin s → ℝ) :
    Function.Injective (blockScaling (m := m) t).mulVecLin := by
  intro u v h
  have h1 := congrArg (fun z => blockScaling (m := m) (-t) *ᵥ z) h
  simpa [Matrix.mulVec_mulVec, blockScaling_neg_mul] using h1

theorem blockScaling_mul_comm (t : Fin s → ℝ) (B : Matrix (Fin s × Fin m) (Fin s × Fin m) ℂ)
    (hB : ∀ i j a b, i ≠ j → B (i, a) (j, b) = 0) :
    blockScaling t * B = B * blockScaling t := by
  ext ⟨i, a⟩ ⟨j, b⟩
  rw [blockScaling, diagonal_mul, mul_diagonal]
  by_cases h : i = j
  · subst h
    dsimp only
    ring
  · rw [hB i j a b h, mul_zero, zero_mul]

theorem submatrix_diagonal_mul {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ι → ℂ)
    (M : Matrix ι (Fin w) ℂ) (e : Fin w ↪ ι) :
    (diagonal d * M).submatrix e id = diagonal (fun a => d (e a)) * M.submatrix e id := by
  ext a b
  simp [diagonal_mul]

def minorNormSq (M : Matrix (Fin s × Fin m) (Fin w) ℂ) (e : Fin w ↪ Fin s × Fin m) : ℝ :=
  Complex.normSq (M.submatrix e id).det

def rowCountVec (e : Fin w ↪ Fin s × Fin m) : Fin s → ℝ :=
  countVec (univ.map e)

theorem countVec_map_apply (e : Fin w ↪ Fin s × Fin m) (i : Fin s) :
    countVec (univ.map e) i = ((univ.filter fun a => (e a).1 = i).card : ℝ) := by
  have h := sum_countVec e {i}
  simp only [sum_singleton, mem_singleton] at h
  exact h

theorem sum_comp_eq_sum_mul_countVec (e : Fin w ↪ Fin s × Fin m) (f : Fin s → ℝ) :
    ∑ a, f (e a).1 = ∑ i, f i * countVec (univ.map e) i := by
  calc ∑ a, f (e a).1 = ∑ i, ∑ a ∈ univ.filter (fun a => (e a).1 = i), f (e a).1 :=
        (Finset.sum_fiberwise univ (fun a => (e a).1) (fun a => f (e a).1)).symm
    _ = ∑ i, f i * countVec (univ.map e) i := by
        refine sum_congr rfl fun i _ => ?_
        rw [countVec_map_apply, sum_congr rfl fun a ha => congrArg f (mem_filter.mp ha).2,
          sum_const, nsmul_eq_mul, mul_comm]

theorem normSq_det_submatrix_blockScaling_mul (t : Fin s → ℝ)
    (M : Matrix (Fin s × Fin m) (Fin w) ℂ) (e : Fin w ↪ Fin s × Fin m) :
    Complex.normSq ((blockScaling t * M).submatrix e id).det =
      gibbsWeight (minorNormSq M) rowCountVec t e := by
  have hd : ((blockScaling t * M).submatrix e id).det =
      (∏ a, (Real.exp (t (e a).1 / 2) : ℂ)) * (M.submatrix e id).det := by
    rw [blockScaling, submatrix_diagonal_mul, det_mul, det_diagonal]
  have h1 : ∏ a, Complex.normSq (Real.exp (t (e a).1 / 2) : ℂ) =
      Real.exp (∑ i, t i * countVec (univ.map e) i) := by
    rw [← sum_comp_eq_sum_mul_countVec, Real.exp_sum]
    refine prod_congr rfl fun a _ => ?_
    rw [Complex.normSq_ofReal, ← Real.exp_add, add_halves]
  rw [hd, Complex.normSq_mul, map_prod, h1]
  simp only [gibbsWeight, minorNormSq, rowCountVec]
  ring

theorem card_filter_mem_range (e : Fin w ↪ Fin s × Fin m) (i : Fin s) :
    (univ.filter fun a : Fin m => ((i, a) : Fin s × Fin m) ∈ Set.range e).card =
      (univ.filter fun b => (e b).1 = i).card := by
  symm
  refine Finset.card_bij (fun b _ => (e b).2) ?_ ?_ ?_
  · intro b hb
    simp only [mem_filter, mem_univ, true_and] at hb ⊢
    exact ⟨b, Prod.ext hb rfl⟩
  · intro b₁ hb₁ b₂ hb₂ h
    simp only [mem_filter, mem_univ, true_and] at hb₁ hb₂
    exact e.injective (Prod.ext (hb₁.trans hb₂.symm) h)
  · intro a ha
    simp only [mem_filter, mem_univ, true_and] at ha
    obtain ⟨b, hb⟩ := ha
    exact ⟨b, by simp [hb], by simp [hb]⟩

theorem sum_projOnto_block (t : Fin s → ℝ) (M : Matrix (Fin s × Fin m) (Fin w) ℂ)
    (hM : M.rank = w) (i : Fin s) :
    ∑ a, projOnto (blockScaling t * M) (i, a) (i, a) =
      (gibbsMean (minorNormSq M) rowCountVec t i : ℂ) := by
  set c : (Fin w ↪ Fin s × Fin m) → ℝ := minorNormSq M with hc
  set v : (Fin w ↪ Fin s × Fin m) → Fin s → ℝ := rowCountVec with hv
  set N := blockScaling t * M with hNdef
  have hN : N.rank = w := by
    rw [hNdef, rank_mul_eq_right_of_isUnit_det _ _ (isUnit_det_blockScaling t), hM]
  have hg : ∀ e : Fin w ↪ Fin s × Fin m, Complex.normSq (N.submatrix e id).det =
      gibbsWeight c v t e := fun e =>
    normSq_det_submatrix_blockScaling_mul t M e
  have hZ : (w.factorial : ℂ) * (Nᴴ * N).det = ((∑ e, gibbsWeight c v t e : ℝ) : ℂ) := by
    rw [factorial_mul_det_gram, Complex.ofReal_sum]
    exact sum_congr rfl fun e _ => by rw [hg e]
  have hZ0 : ((∑ e, gibbsWeight c v t e : ℝ) : ℂ) ≠ 0 := by
    rw [← hZ]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero w))
      (isUnit_det_gram N (by rw [hN, Fintype.card_fin])).ne_zero
  have hk : ∀ k, projOnto N k k = (∑ e : Fin w ↪ Fin s × Fin m,
      if k ∈ Set.range e then (gibbsWeight c v t e : ℂ)
      else 0) / ((∑ e, gibbsWeight c v t e : ℝ) : ℂ) := by
    intro k
    rw [eq_div_iff hZ0, mul_comm, ← hZ, leverage N hN k]
    exact sum_congr rfl fun e _ => by rw [hg e]
  simp only [hk, ← sum_div]
  rw [sum_comm]
  unfold gibbsMean
  rw [Complex.ofReal_div]
  congr 1
  rw [Complex.ofReal_sum]
  refine sum_congr rfl fun e _ => ?_
  rw [← Finset.sum_filter, sum_const, nsmul_eq_mul, card_filter_mem_range]
  simp only [hv, rowCountVec, countVec_map_apply]
  push_cast
  ring

theorem range_blockScaling_mul (t : Fin s → ℝ) (M : Matrix (Fin s × Fin m) (Fin w) ℂ) :
    LinearMap.range (blockScaling t * M).mulVecLin =
      (LinearMap.range M.mulVecLin).map (blockScaling t).mulVecLin := by
  rw [Matrix.mulVecLin_mul, LinearMap.range_comp]

theorem gibbsMean_bound (hm : 0 < m) (C c₀ : ℝ) (hC : 0 ≤ C)
    (𝓑 : Finset (Matrix (Fin s × Fin m) (Fin s × Fin m) ℂ))
    (h𝓑 : ∀ B ∈ 𝓑, B ∈ unitary _ ∧ ∀ i j a b, i ≠ j → B (i, a) (j, b) = 0)
    (hgap : ∀ P : Matrix (Fin s × Fin m) (Fin s × Fin m) ℂ, Pᴴ = P → P * P = P →
      hsSq (P - ∑ i, ((∑ a, P (i, a) (i, a)) / m) • blockProj i) ≤
        C * ∑ B ∈ 𝓑, hsSq (B * P - P * B) + c₀)
    (M : Matrix (Fin s × Fin m) (Fin w) ℂ) (hM : M.rank = w) (t : Fin s → ℝ) :
    (w : ℝ) - ∑ i, gibbsMean (minorNormSq M)
        rowCountVec t i ^ 2 / m ≤
      2 * C * ∑ B ∈ 𝓑, (expansion (toLin' B) (LinearMap.range M.mulVecLin) : ℝ) + c₀ := by
  have hN : (blockScaling t * M).rank = Fintype.card (Fin w) := by
    rw [rank_mul_eq_right_of_isUnit_det _ _ (isUnit_det_blockScaling t), hM, Fintype.card_fin]
  have hP := projOnto_conjTranspose (blockScaling t * M)
  have hP2 := projOnto_mul_self (blockScaling t * M) hN
  have h := hgap _ hP hP2
  rw [hsSq_sub_blockScalar hm] at h
  have hhs : hsSq (projOnto (blockScaling t * M)) = w := by
    rw [hsSq_eq_re_trace, hP, hP2, trace_projOnto _ hN, Fintype.card_fin]
    simp
  have hsq : ∀ i, Complex.normSq (∑ a, projOnto (blockScaling t * M) (i, a) (i, a)) =
      gibbsMean (minorNormSq M)
        rowCountVec t i ^ 2 := fun i => by
    rw [sum_projOnto_block t M hM i, Complex.normSq_ofReal, sq]
  simp only [hsq, hhs] at h
  have hcomm : ∀ B ∈ 𝓑, hsSq (B * projOnto (blockScaling t * M) -
      projOnto (blockScaling t * M) * B) ≤
        2 * (expansion (toLin' B) (LinearMap.range M.mulVecLin) : ℝ) := by
    intro B hB
    obtain ⟨hu, hblock⟩ := h𝓑 B hB
    have hB1 : Bᴴ * B = 1 := by
      have := Unitary.star_mul_self_of_mem hu
      rwa [Matrix.star_eq_conjTranspose] at this
    have hB2 : B * Bᴴ = 1 := by
      have := Unitary.mul_star_self_of_mem hu
      rwa [Matrix.star_eq_conjTranspose] at this
    have h1 := hsSq_comm_le B _ hB1 hB2 hP hP2
    have hBD : (blockScaling t).mulVecLin * B.mulVecLin = B.mulVecLin * (blockScaling t).mulVecLin
        := by
      have := congrArg Matrix.mulVecLin (blockScaling_mul_comm t B hblock)
      rw [Matrix.mulVecLin_mul, Matrix.mulVecLin_mul] at this
      rw [Module.End.mul_eq_comp, Module.End.mul_eq_comp]
      exact this
    rw [range_projOnto _ hN, range_blockScaling_mul,
      expansion_map_of_comm _ _ (blockScaling_injective t) hBD, ← Matrix.toLin'_apply' B] at h1
    exact h1
  have h2 : ∑ B ∈ 𝓑, hsSq (B * projOnto (blockScaling t * M) -
      projOnto (blockScaling t * M) * B) ≤
        2 * ∑ B ∈ 𝓑, (expansion (toLin' B) (LinearMap.range M.mulVecLin) : ℝ) := by
    rw [mul_sum]
    exact sum_le_sum hcomm
  have h3 := mul_le_mul_of_nonneg_left h2 hC
  linarith

theorem convexHull_validCounts_eq_sum (M : Matrix (Fin s × Fin m) (Fin w) ℂ) (x : Fin s → ℝ)
    (hx : x ∈ convexHull ℝ (validCounts M)) :
    ∃ β : (Fin w ↪ Fin s × Fin m) → ℝ, (∀ e, 0 ≤ β e) ∧ ∑ e, β e = 1 ∧
      (∀ e, β e ≠ 0 → (M.submatrix e id).det ≠ 0) ∧ x = ∑ e, β e • countVec (univ.map e) := by
  classical
  set H : Set (Fin s → ℝ) := {x | ∃ β : (Fin w ↪ Fin s × Fin m) → ℝ, (∀ e, 0 ≤ β e) ∧
    ∑ e, β e = 1 ∧ (∀ e, β e ≠ 0 → (M.submatrix e id).det ≠ 0) ∧
      x = ∑ e, β e • countVec (univ.map e)} with hH
  suffices hsub : convexHull ℝ (validCounts M) ⊆ H from hsub hx
  refine convexHull_min ?_ ?_
  · rintro _ ⟨e₀, he₀, rfl⟩
    refine ⟨fun e => if e = e₀ then 1 else 0, fun e => by dsimp only; split_ifs <;> norm_num,
      by simp, ?_, by simp⟩
    intro e he
    by_cases h : e = e₀
    · rw [h]
      exact he₀
    · simp [h] at he
  · intro x hx y hy a b ha hb hab
    obtain ⟨β₁, h1, s1, z1, x1⟩ := hx
    obtain ⟨β₂, h2, s2, z2, x2⟩ := hy
    refine ⟨fun e => a * β₁ e + b * β₂ e, fun e => ?_, ?_, ?_, ?_⟩
    · exact add_nonneg (mul_nonneg ha (h1 e)) (mul_nonneg hb (h2 e))
    · show ∑ e, (a * β₁ e + b * β₂ e) = 1
      rw [sum_add_distrib, ← mul_sum, ← mul_sum, s1, s2, mul_one, mul_one, hab]
    · intro e he
      by_contra hd
      have e1 : β₁ e = 0 := by
        by_contra h
        exact z1 e h hd
      have e2 : β₂ e = 0 := by
        by_contra h
        exact z2 e h hd
      apply he
      show a * β₁ e + b * β₂ e = 0
      rw [e1, e2, mul_zero, mul_zero, add_zero]
    · show a • x + b • y = ∑ e, (a * β₁ e + b * β₂ e) • countVec (univ.map e)
      rw [x1, x2, smul_sum, smul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun e _ => ?_
      rw [add_smul, smul_smul, smul_smul]

theorem hull_bound (hm : 0 < m) (C c₀ : ℝ) (hC : 0 ≤ C)
    (𝓑 : Finset (Matrix (Fin s × Fin m) (Fin s × Fin m) ℂ))
    (h𝓑 : ∀ B ∈ 𝓑, B ∈ unitary _ ∧ ∀ i j a b, i ≠ j → B (i, a) (j, b) = 0)
    (hgap : ∀ P : Matrix (Fin s × Fin m) (Fin s × Fin m) ℂ, Pᴴ = P → P * P = P →
      hsSq (P - ∑ i, ((∑ a, P (i, a) (i, a)) / m) • blockProj i) ≤
        C * ∑ B ∈ 𝓑, hsSq (B * P - P * B) + c₀)
    (M : Matrix (Fin s × Fin m) (Fin w) ℂ) (hM : M.rank = w) (x : Fin s → ℝ)
    (hx : x ∈ convexHull ℝ (validCounts M)) :
    (w : ℝ) - ∑ i, x i ^ 2 / m ≤
      2 * C * ∑ B ∈ 𝓑, (expansion (toLin' B) (LinearMap.range M.mulVecLin) : ℝ) + c₀ := by
  obtain ⟨β, hβ, hβ1, hβc, rfl⟩ := convexHull_validCounts_eq_sum M x hx
  refine le_of_forall_gibbsMean_le (minorNormSq M) (fun e => Complex.normSq_nonneg _)
    rowCountVec β hβ hβ1
    (fun e he => Complex.normSq_pos.mpr (hβc e he)) (fun x => (w : ℝ) - ∑ i, x i ^ 2 / m)
    (by fun_prop) _ fun t => ?_
  exact gibbsMean_bound hm C c₀ hC 𝓑 h𝓑 hgap M hM t

theorem convexHull_validCounts_subset_box (M : Matrix (Fin s × Fin m) (Fin w) ℂ) :
    convexHull ℝ (validCounts M) ⊆ Set.pi Set.univ fun _ => Set.Icc (0 : ℝ) m := by
  refine convexHull_min ?_ (convex_pi fun _ _ => convex_Icc _ _)
  rintro _ ⟨e, -, rfl⟩ i -
  refine ⟨Nat.cast_nonneg _, ?_⟩
  unfold countVec
  have h : ((univ.map e).filter fun k => k.1 = i).card ≤ (univ : Finset (Fin m)).card := by
    refine card_le_card_of_injOn (fun k => k.2) (by intro k _; simp) ?_
    intro k hk l hl h
    rw [mem_coe, mem_filter] at hk hl
    exact Prod.ext (hk.2.trans hl.2.symm) h
  rw [card_univ, Fintype.card_fin] at h
  exact_mod_cast h

theorem min_le_two_mul_sub (hm : (0 : ℝ) < m) (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ m) :
    min x (m - x) ≤ 2 * (x - x ^ 2 / m) := by
  have hq : x ^ 2 / m * m = x ^ 2 := div_mul_cancel₀ _ hm.ne'
  refine le_of_mul_le_mul_right ?_ hm
  have e : 2 * (x - x ^ 2 / m) * m = 2 * x * m - 2 * x ^ 2 := by
    rw [mul_assoc, sub_mul, hq]
    ring
  rw [e]
  rcases le_total (2 * x) m with h | h
  · nlinarith [mul_le_mul_of_nonneg_right (min_le_left x (m - x)) hm.le,
      mul_nonneg h0 (by linarith : (0 : ℝ) ≤ m - 2 * x)]
  · nlinarith [mul_le_mul_of_nonneg_right (min_le_right x (m - x)) hm.le,
      mul_nonneg (by linarith : (0 : ℝ) ≤ 2 * x - m) (by linarith : (0 : ℝ) ≤ m - x)]

theorem blockLemma : BlockLemma := by
  intro s m C c₀ hC hc₀ 𝓑 h𝓑 hgap W
  have hs : 0 ≤ ∑ B ∈ 𝓑, (expansion (toLin' B) W : ℝ) := sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hr : 0 ≤ 4 * C * ∑ B ∈ 𝓑, (expansion (toLin' B) W : ℝ) :=
    mul_nonneg (mul_nonneg (by norm_num) hC) hs
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm
    refine ⟨∅, ?_⟩
    have h1 := Submodule.finrank_le W
    have h2 := Submodule.finrank_le (blockSpan (m := 0) (∅ : Finset (Fin s)))
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin, mul_zero] at h1 h2
    have h0 : symDim W (blockSpan (m := 0) (∅ : Finset (Fin s))) = 0 := by
      unfold symDim
      omega
    rw [h0, Nat.cast_zero]
    linarith
  · have hM := rank_basisMatrix W
    have hW := range_basisMatrix W
    obtain ⟨I₀, hI₀⟩ := Finite.exists_min fun I : Finset (Fin s) =>
      symDim (LinearMap.range (basisMatrix W).mulVecLin) (blockSpan (m := m) I)
    obtain ⟨x, hx, hle⟩ := exists_convexHull_symDim_le (basisMatrix W) hM I₀ hI₀
    refine ⟨I₀, ?_⟩
    have hb := hull_bound hm C c₀ hC 𝓑 h𝓑 hgap (basisMatrix W) hM x hx
    have hbox := convexHull_validCounts_subset_box (basisMatrix W) hx
    obtain ⟨hsum, -⟩ := convexHull_validCounts_subset (basisMatrix W) hM ∅ hx
    have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hmin : ∑ i, min (x i) (m - x i) ≤ 2 * ((finrank ℂ W : ℝ) - ∑ i, x i ^ 2 / m) := by
      rw [← hsum, mul_sub, mul_sum, mul_sum, ← sum_sub_distrib]
      refine sum_le_sum fun i _ => ?_
      have hi := hbox i (Set.mem_univ i)
      rw [← mul_sub]
      exact min_le_two_mul_sub hmR (x i) hi.1 hi.2
    rw [hW] at hle hb
    linarith

theorem blockMinMax : BlockMinMax := by
  intro s m w M hM
  obtain ⟨I₀, hI₀⟩ := Finite.exists_min fun I : Finset (Fin s) =>
    symDim (LinearMap.range M.mulVecLin) (blockSpan (m := m) I)
  have hinf : (⨅ I : Finset (Fin s),
      (symDim (LinearMap.range M.mulVecLin) (blockSpan (m := m) I) : ℝ)) =
        symDim (LinearMap.range M.mulVecLin) (blockSpan (m := m) I₀) :=
    le_antisymm (ciInf_le (Set.finite_range _).bddBelow I₀)
      (le_ciInf fun I => by exact_mod_cast hI₀ I)
  obtain ⟨x, hx, hle⟩ := exists_convexHull_symDim_le M hM I₀ hI₀
  rw [hinf]
  refine ⟨⟨x, hx, le_antisymm (sum_min_le_symDim M hM x hx I₀) hle⟩, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  exact sum_min_le_symDim M hM y hy I₀

end

end B0174
