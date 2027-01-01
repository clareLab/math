module

public import B0077.Entropy.StrongSubadditivity
public import B0077.Spectral.Entropy
public import B0077.States.Rank

@[expose] public section

namespace B0208

open Finset Matrix B0077 Polynomial Filter Topology
open scoped ComplexOrder

section Block

variable {κ o : Type*} [Fintype κ] [DecidableEq κ] [Fintype o] [DecidableEq o]

theorem aeval_blockDiagonal (M : o → Matrix κ κ ℂ) (p : ℝ[X]) :
    aeval (blockDiagonal M) p = blockDiagonal (fun i => aeval (M i) p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, hp, hq, ← blockDiagonal_add]
    rfl
  | monomial k a =>
    calc aeval (blockDiagonal M) (monomial k a) = a • blockDiagonal M ^ k := by
          rw [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_one_mul]
      _ = a • blockDiagonal (M ^ k) := by rw [blockDiagonal_pow]
      _ = blockDiagonal (a • M ^ k) := (blockDiagonal_smul a (M ^ k)).symm
      _ = blockDiagonal (fun i => aeval (M i) (monomial k a)) := by
          congr 1
          funext i
          rw [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_one_mul, Pi.smul_apply,
            Pi.pow_apply]

theorem cfc_blockDiagonal {M : o → Matrix κ κ ℂ} (hM : ∀ i, (M i).IsHermitian)
    (hB : (blockDiagonal M).IsHermitian) (f : ℝ → ℝ) :
    hB.cfc f = blockDiagonal (fun i => (hM i).cfc f) := by
  obtain ⟨p, hp⟩ := exists_polynomial_eval_eq (univ.image hB.eigenvalues ∪
    univ.biUnion fun i => univ.image (hM i).eigenvalues) f
  rw [cfc_eq_aeval _ hB (fun k => mem_union_left _ (mem_image_of_mem _ (mem_univ k))) hp,
    aeval_blockDiagonal]
  congr 1
  funext i
  exact (cfc_eq_aeval _ (hM i) (fun k => mem_union_right _ (mem_biUnion.mpr
    ⟨i, mem_univ _, mem_image_of_mem _ (mem_univ k)⟩)) hp).symm

omit [DecidableEq κ] in
theorem trace_blockDiagonal_eq_sum (M : o → Matrix κ κ ℂ) :
    (blockDiagonal M).trace = ∑ i, (M i).trace := by
  simp only [Matrix.trace, Matrix.diag, Fintype.sum_prod_type, blockDiagonal_apply_eq]
  exact Finset.sum_comm

theorem sum_eigenvalues_blockDiagonal {M : o → Matrix κ κ ℂ} (hM : ∀ i, (M i).IsHermitian)
    (hB : (blockDiagonal M).IsHermitian) (f : ℝ → ℝ) :
    ∑ k, f (hB.eigenvalues k) = ∑ i, ∑ k, f ((hM i).eigenvalues k) := by
  rw [sum_eigenvalues_eq_re_trace, cfc_blockDiagonal hM hB, trace_blockDiagonal_eq_sum,
    Complex.re_sum]
  exact Finset.sum_congr rfl fun i _ => (sum_eigenvalues_eq_re_trace (hM i) f).symm

theorem relativeEntropy_blockDiagonal {M L : o → Matrix κ κ ℂ} (hM : ∀ i, (M i).IsHermitian)
    (hL : ∀ i, (L i).IsHermitian) (hBM : (blockDiagonal M).IsHermitian)
    (hBL : (blockDiagonal L).IsHermitian) :
    relativeEntropy hBM hBL = ∑ i, relativeEntropy (hM i) (hL i) := by
  rw [relativeEntropy_eq, sum_eigenvalues_blockDiagonal hM hBM Real.negMulLog,
    cfc_blockDiagonal hL hBL, ← blockDiagonal_mul, trace_blockDiagonal_eq_sum, Complex.re_sum]
  simp only [relativeEntropy_eq]
  rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib]

omit [Fintype κ] [DecidableEq κ] in
theorem partialTrace_blockDiagonal (M : o → Matrix κ κ ℂ) :
    partialTrace (blockDiagonal M) = ∑ i, M i := by
  ext a b
  simp [partialTrace, blockDiagonal_apply, Matrix.sum_apply]

omit [DecidableEq κ] in
theorem star_dotProduct_blockDiagonal_mulVec (M : o → Matrix κ κ ℂ) (v : κ × o → ℂ) :
    star v ⬝ᵥ (blockDiagonal M *ᵥ v) =
      ∑ i, star (fun a => v (a, i)) ⬝ᵥ (M i *ᵥ fun a => v (a, i)) := by
  simp only [dotProduct, mulVec, Fintype.sum_prod_type, blockDiagonal_apply, Pi.star_apply,
    ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  exact Finset.sum_comm

omit [DecidableEq κ] in
theorem posDef_blockDiagonal {M : o → Matrix κ κ ℂ} (hM : ∀ i, (M i).PosDef) :
    (blockDiagonal M).PosDef := by
  rw [posDef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_blockDiagonal_iff.mpr fun i => (hM i).1, fun v hv => ?_⟩
  rw [star_dotProduct_blockDiagonal_mulVec]
  obtain ⟨⟨a, i⟩, hai⟩ : ∃ p, v p ≠ 0 := by
    by_contra h
    push Not at h
    exact hv (funext h)
  have hvi : (fun b => v (b, i)) ≠ 0 := fun h => hai (congrFun h a)
  refine Finset.sum_pos' (fun j _ => ?_) ⟨i, Finset.mem_univ _, (hM i).dotProduct_mulVec_pos hvi⟩
  exact (hM j).posSemidef.dotProduct_mulVec_nonneg _

end Block

section Regularisation

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

theorem relativeEntropy_congr {X X' Y Y' : Matrix κ κ ℂ} (hX : X.IsHermitian) (hY : Y.IsHermitian)
    (hX' : X'.IsHermitian) (hY' : Y'.IsHermitian) (h₁ : X = X') (h₂ : Y = Y') :
    relativeEntropy hX hY = relativeEntropy hX' hY' := by
  subst h₁
  subst h₂
  rfl

theorem re_trace_mul_cfc_log {X : Matrix κ κ ℂ} (hX : X.IsHermitian) :
    (X * hX.cfc Real.log).trace.re = -∑ k, Real.negMulLog (hX.eigenvalues k) := by
  have h := congrArg (fun A => (Matrix.trace A).re) (cfc_mul_cfc hX (fun x => x) Real.log)
  simp only [cfc_id_eq hX] at h
  rw [h, ← sum_eigenvalues_eq_re_trace]
  simp [Real.negMulLog]

theorem relativeEntropy_self {X : Matrix κ κ ℂ} (hX : X.IsHermitian) :
    relativeEntropy hX hX = 0 := by
  rw [relativeEntropy_eq, re_trace_mul_cfc_log]
  ring

theorem eigenvalues_smul_one {t : ℝ} (h : (t • (1 : Matrix κ κ ℂ)).IsHermitian) (k : κ) :
    h.eigenvalues k = t := by
  have hc : h.cfc (fun x => (x - t) ^ 2) = 0 := by
    have e : (fun x : ℝ => (x - t) ^ 2) = fun x => ((X - C t) ^ 2 : ℝ[X]).eval x := by
      funext x
      simp
    rw [e, cfc_eval]
    simp [Algebra.algebraMap_eq_smul_one]
  have hsum : ∑ j, (h.eigenvalues j - t) ^ 2 = 0 := by
    have := sum_eigenvalues_eq_re_trace h (fun x => (x - t) ^ 2)
    rw [hc] at this
    simpa using this
  have hk := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg _)).mp hsum k
    (Finset.mem_univ _)
  have := pow_eq_zero_iff (two_ne_zero) |>.mp hk
  linarith

theorem le_eigenvalues_add_smul_one {Y : Matrix κ κ ℂ} (hY : Y.PosSemidef) {t : ℝ}
    (h : (Y + t • (1 : Matrix κ κ ℂ)).IsHermitian) (k : κ) : t ≤ h.eigenvalues k := by
  have hsum := sum_eigenvalues_add_smul_one hY.1 t h (fun x => (min (x - t) 0) ^ 2)
  beta_reduce at hsum
  have hz : ∑ j, (min (hY.1.eigenvalues j + t - t) 0) ^ 2 = 0 :=
    Finset.sum_eq_zero fun j _ => by
      rw [add_sub_cancel_right, min_eq_right (hY.eigenvalues_nonneg j)]
      norm_num
  rw [hz] at hsum
  have hk := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg _)).mp hsum k
    (Finset.mem_univ _)
  have h2 := pow_eq_zero_iff (two_ne_zero) |>.mp hk
  linarith [min_eq_right_iff.mp h2]

theorem relativeEntropy_smul_one_le {Y : Matrix κ κ ℂ} (hY : Y.PosSemidef) {t : ℝ} (ht : 0 < t)
    (h₁ : (t • (1 : Matrix κ κ ℂ)).IsHermitian) (h₂ : (Y + t • (1 : Matrix κ κ ℂ)).IsHermitian) :
    relativeEntropy h₁ h₂ ≤ 0 := by
  unfold relativeEntropy
  refine Finset.sum_nonpos fun j _ => Finset.sum_nonpos fun l _ => ?_
  rw [eigenvalues_smul_one h₁ j]
  have hl := le_eigenvalues_add_smul_one hY h₂ l
  have h := sub_nonpos.mpr (Real.log_le_log ht hl)
  exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (eigenOverlap_nonneg h₁ h₂ j l) ht.le) h

theorem relativeEntropy_add_le {X Y : Matrix κ κ ℂ} (hX : X.PosSemidef) (hY : Y.PosSemidef)
    {t : ℝ} (ht : 0 < t) (h₁ : (X + (2 * t) • (1 : Matrix κ κ ℂ)).IsHermitian)
    (h₂ : (X + Y + (2 * t) • (1 : Matrix κ κ ℂ)).IsHermitian) : relativeEntropy h₁ h₂ ≤ 0 := by
  have hXt : (X + t • (1 : Matrix κ κ ℂ)).PosDef := PosDef.posSemidef_add hX (posDef_smul_one ht)
  have hYt : (Y + t • (1 : Matrix κ κ ℂ)).PosDef := PosDef.posSemidef_add hY (posDef_smul_one ht)
  have ht1 : (t • (1 : Matrix κ κ ℂ)).PosDef := posDef_smul_one ht
  have hρ : (blockDiagonal ![X + t • (1 : Matrix κ κ ℂ), t • 1]).PosDef :=
    posDef_blockDiagonal (Fin.forall_fin_two.mpr ⟨hXt, ht1⟩)
  have hσ : (blockDiagonal ![X + t • (1 : Matrix κ κ ℂ), Y + t • 1]).PosDef :=
    posDef_blockDiagonal (Fin.forall_fin_two.mpr ⟨hXt, hYt⟩)
  have e₁ : partialTrace (blockDiagonal ![X + t • (1 : Matrix κ κ ℂ), t • 1]) =
      X + (2 * t) • (1 : Matrix κ κ ℂ) := by
    rw [partialTrace_blockDiagonal, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [two_mul, add_smul]
    abel
  have e₂ : partialTrace (blockDiagonal ![X + t • (1 : Matrix κ κ ℂ), Y + t • 1]) =
      X + Y + (2 * t) • (1 : Matrix κ κ ℂ) := by
    rw [partialTrace_blockDiagonal, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [two_mul, add_smul]
    abel
  have hρ' : (partialTrace (blockDiagonal ![X + t • (1 : Matrix κ κ ℂ), t • 1])).PosDef := by
    rw [e₁]
    exact PosDef.posSemidef_add hX (posDef_smul_one (by positivity))
  have hσ' : (partialTrace (blockDiagonal ![X + t • (1 : Matrix κ κ ℂ), Y + t • 1])).PosDef := by
    rw [e₂]
    exact PosDef.posSemidef_add (hX.add hY) (posDef_smul_one (by positivity))
  have hmono := relativeEntropy_partialTrace_le hρ hσ hρ' hσ'
  have hM : ∀ i, (![X + t • (1 : Matrix κ κ ℂ), t • 1] i).IsHermitian :=
    Fin.forall_fin_two.mpr ⟨hXt.1, ht1.1⟩
  have hL : ∀ i, (![X + t • (1 : Matrix κ κ ℂ), Y + t • 1] i).IsHermitian :=
    Fin.forall_fin_two.mpr ⟨hXt.1, hYt.1⟩
  rw [relativeEntropy_blockDiagonal hM hL, Fin.sum_univ_two] at hmono
  have hb₀ : relativeEntropy (hM 0) (hL 0) = 0 := by
    rw [relativeEntropy_congr (hM 0) (hL 0) hXt.1 hXt.1 rfl rfl]
    exact relativeEntropy_self _
  have hb₁ : relativeEntropy (hM 1) (hL 1) ≤ 0 := by
    rw [relativeEntropy_congr (hM 1) (hL 1) ht1.1 hYt.1 rfl rfl]
    exact relativeEntropy_smul_one_le hY ht _ _
  rw [relativeEntropy_congr h₁ h₂ hρ'.1 hσ'.1 e₁.symm e₂.symm]
  linarith

theorem vonNeumannEntropy_add_le {X Y : Matrix κ κ ℂ} (hX : X.PosSemidef) (hY : Y.PosSemidef) :
    vonNeumannEntropy (X + Y) ≤ vonNeumannEntropy X + vonNeumannEntropy Y := by
  have hXY : (X + Y).PosSemidef := hX.add hY
  rw [vonNeumannEntropy_eq hXY.1, vonNeumannEntropy_eq hX.1, vonNeumannEntropy_eq hY.1,
    ← Finset.sum_div, ← Finset.sum_div, ← Finset.sum_div, ← add_div]
  apply div_le_div_of_nonneg_right _ (Real.log_pos one_lt_two).le
  have key : ∀ t : ℝ, 0 < t → ∑ k, Real.negMulLog (hXY.1.eigenvalues k + 2 * t) ≤
      ∑ k, Real.negMulLog (hX.1.eigenvalues k + 2 * t) +
        ∑ k, Real.negMulLog (hY.1.eigenvalues k + 2 * t) +
        ∑ k, 2 * t * (hXY.1.eigenvalues k + 2 * t) := by
    intro t ht
    have hZ : (X + Y + (2 * t) • (1 : Matrix κ κ ℂ)).IsHermitian :=
      hXY.1.add (isHermitian_smul_one _)
    have hZ' : (Y + X + (2 * t) • (1 : Matrix κ κ ℂ)).IsHermitian :=
      (hY.add hX).1.add (isHermitian_smul_one _)
    have hX2 : (X + (2 * t) • (1 : Matrix κ κ ℂ)).IsHermitian := hX.1.add (isHermitian_smul_one _)
    have hY2 : (Y + (2 * t) • (1 : Matrix κ κ ℂ)).IsHermitian := hY.1.add (isHermitian_smul_one _)
    have a₁ := relativeEntropy_add_le hX hY ht hX2 hZ
    have a₂ := relativeEntropy_add_le hY hX ht hY2 hZ'
    rw [relativeEntropy_congr hY2 hZ' hY2 hZ rfl (by rw [add_comm Y X])] at a₂
    rw [relativeEntropy_eq] at a₁ a₂
    have hsplit : (X + (2 * t) • (1 : Matrix κ κ ℂ)) * hZ.cfc Real.log +
        (Y + (2 * t) • (1 : Matrix κ κ ℂ)) * hZ.cfc Real.log =
        (X + Y + (2 * t) • (1 : Matrix κ κ ℂ)) * hZ.cfc Real.log +
          (2 * t) • hZ.cfc Real.log := by
      simp only [add_mul, smul_mul_assoc, one_mul]
      abel
    have htr := congrArg (fun A => (Matrix.trace A).re) hsplit
    simp only [Matrix.trace_add, Complex.add_re, Matrix.trace_smul, Complex.smul_re,
      smul_eq_mul] at htr
    rw [re_trace_mul_cfc_log hZ, ← sum_eigenvalues_eq_re_trace hZ Real.log] at htr
    have s₁ := sum_eigenvalues_add_smul_one hX.1 (2 * t) hX2 Real.negMulLog
    have s₂ := sum_eigenvalues_add_smul_one hY.1 (2 * t) hY2 Real.negMulLog
    have s₃ := sum_eigenvalues_add_smul_one hXY.1 (2 * t) hZ Real.negMulLog
    have s₄ := sum_eigenvalues_add_smul_one hXY.1 (2 * t) hZ Real.log
    have hlog : ∑ k, 2 * t * Real.log (hXY.1.eigenvalues k + 2 * t) ≤
        ∑ k, 2 * t * (hXY.1.eigenvalues k + 2 * t) :=
      Finset.sum_le_sum fun k _ => by
        have hν : 0 ≤ hXY.1.eigenvalues k := hXY.eigenvalues_nonneg k
        have := Real.log_le_sub_one_of_pos (by linarith : 0 < hXY.1.eigenvalues k + 2 * t)
        nlinarith
    rw [← Finset.mul_sum] at hlog
    rw [s₁] at a₁
    rw [s₂] at a₂
    rw [s₃, s₄] at htr
    linarith
  have hcont : ∀ a : κ → ℝ, Continuous fun t : ℝ => ∑ k, Real.negMulLog (a k + 2 * t) :=
    fun a => by fun_prop
  have hL : Tendsto (fun t : ℝ => ∑ k, Real.negMulLog (hXY.1.eigenvalues k + 2 * t)) (𝓝 0)
      (𝓝 (∑ k, Real.negMulLog (hXY.1.eigenvalues k))) :=
    (hcont hXY.1.eigenvalues).tendsto' 0 _ (by simp)
  have hR : Tendsto (fun t : ℝ => ∑ k, Real.negMulLog (hX.1.eigenvalues k + 2 * t) +
      ∑ k, Real.negMulLog (hY.1.eigenvalues k + 2 * t) +
        ∑ k, 2 * t * (hXY.1.eigenvalues k + 2 * t)) (𝓝 0)
      (𝓝 (∑ k, Real.negMulLog (hX.1.eigenvalues k) + ∑ k, Real.negMulLog (hY.1.eigenvalues k))) :=
    Continuous.tendsto' (by fun_prop) 0 _ (by simp)
  exact le_of_tendsto_of_tendsto (hL.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0)))
    (hR.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0)))
    (eventually_nhdsWithin_of_forall fun t ht => key t ht)

end Regularisation

section Spectra

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

theorem re_trace_eq_sum_eigenvalues {X : Matrix κ κ ℂ} (hX : X.IsHermitian) :
    X.trace.re = ∑ k, hX.eigenvalues k := by
  have h := sum_eigenvalues_eq_re_trace hX (fun x => x)
  rw [cfc_id_eq hX] at h
  exact h.symm

theorem vonNeumannEntropy_eq_of_rank_le_one {Z : Matrix κ κ ℂ} (hZ : Z.IsHermitian)
    (hr : Z.rank ≤ 1) : vonNeumannEntropy Z = Real.negMulLog Z.trace.re / Real.log 2 := by
  rw [vonNeumannEntropy_eq hZ, ← Finset.sum_div, re_trace_eq_sum_eigenvalues hZ]
  congr 1
  rw [hZ.rank_eq_card_non_zero_eigs] at hr
  by_cases h : ∃ k₀, hZ.eigenvalues k₀ ≠ 0
  · obtain ⟨k₀, hk₀⟩ := h
    have hz : ∀ k, k ≠ k₀ → hZ.eigenvalues k = 0 := by
      intro k hk
      by_contra hne
      exact hk (congrArg Subtype.val (Fintype.card_le_one_iff.mp hr ⟨k, hne⟩ ⟨k₀, hk₀⟩))
    rw [Finset.sum_eq_single k₀ (fun k _ hk => by rw [hz k hk, Real.negMulLog_zero])
      (by simp), Finset.sum_eq_single k₀ (fun k _ hk => hz k hk) (by simp)]
  · push Not at h
    simp [h]

theorem sum_eigenvalues_smul {A : Matrix κ κ ℂ} (hA : A.IsHermitian) (w : ℝ)
    (hB : (w • A).IsHermitian) (f : ℝ → ℝ) :
    ∑ k, f (hB.eigenvalues k) = ∑ k, f (w * hA.eigenvalues k) := by
  obtain ⟨p, hp⟩ := exists_polynomial_eval_eq
    (univ.image hB.eigenvalues ∪ univ.image (fun k => w * hA.eigenvalues k)) f
  rw [sum_eigenvalues_eq_re_trace hB, sum_eigenvalues_eq_re_trace hA (fun x => f (w * x)),
    cfc_eq_aeval _ hB (fun k => mem_union_left _ (mem_image_of_mem _ (mem_univ k))) hp,
    cfc_eq_aeval (univ.image hA.eigenvalues) hA (fun k => mem_image_of_mem _ (mem_univ k))
      (p := p.comp (C w * X)) (fun x hx => ?_)]
  · rw [aeval_comp]
    simp [Algebra.algebraMap_eq_smul_one]
  · obtain ⟨k, -, rfl⟩ := mem_image.mp hx
    rw [eval_comp]
    simp only [eval_mul, eval_C, eval_X]
    exact hp _ (mem_union_right _ (mem_image_of_mem (fun k => w * hA.eigenvalues k) (mem_univ k)))

theorem vonNeumannEntropy_smul {A : Matrix κ κ ℂ} (hA : A.IsHermitian) (w : ℝ) :
    vonNeumannEntropy (w • A) =
      w * vonNeumannEntropy A + Real.negMulLog w * A.trace.re / Real.log 2 := by
  have hB : (w • A).IsHermitian := by
    show (w • A)ᴴ = w • A
    rw [conjTranspose_smul, hA.eq, star_trivial]
  rw [vonNeumannEntropy_eq hB, vonNeumannEntropy_eq hA,
    sum_eigenvalues_smul hA w hB (fun x => Real.negMulLog x / Real.log 2),
    re_trace_eq_sum_eigenvalues hA]
  have e : ∀ k, Real.negMulLog (w * hA.eigenvalues k) / Real.log 2 =
      w * (Real.negMulLog (hA.eigenvalues k) / Real.log 2) +
        Real.negMulLog w * hA.eigenvalues k / Real.log 2 := fun k => by
    rw [Real.negMulLog_mul]
    ring
  rw [Finset.sum_congr rfl fun k _ => e k, Finset.sum_add_distrib, Finset.mul_sum,
    Finset.mul_sum, Finset.sum_div]

end Spectra

section Cuts

variable {α β γ : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype γ]
  [DecidableEq γ]

omit [DecidableEq α] [DecidableEq β] in
theorem re_trace_mul_conjTranspose (M : Matrix α β ℂ) :
    (M * Mᴴ).trace.re = frobeniusNorm M ^ 2 := by
  rw [frobeniusNorm_sq_eq_re_trace, Matrix.trace_mul_comm]

omit [DecidableEq β] in
theorem vonNeumannEntropy_mul_conjTranspose_of_rank_le_one {M : Matrix α β ℂ} (hM : M.rank ≤ 1) :
    vonNeumannEntropy (M * Mᴴ) = Real.negMulLog (frobeniusNorm M ^ 2) / Real.log 2 := by
  rw [vonNeumannEntropy_eq_of_rank_le_one (isHermitian_mul_conjTranspose_self M)
    ((rank_mul_le_left _ _).trans hM), re_trace_mul_conjTranspose]

theorem vonNeumannEntropy_isometry_mul (E : Matrix γ α ℂ) (hE : Eᴴ * E = 1) (M : Matrix α β ℂ) :
    vonNeumannEntropy ((E * M) * (E * M)ᴴ) = vonNeumannEntropy (M * Mᴴ) := by
  rw [vonNeumannEntropy_mul_conjTranspose_comm, conjTranspose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc Eᴴ, hE, Matrix.one_mul, ← vonNeumannEntropy_mul_conjTranspose_comm]

theorem vonNeumannEntropy_mul_conjTranspose_add_le (M₁ M₂ M₃ : Matrix α β ℂ)
    (h₁ : M₁ * (M₂ + M₃)ᴴ = 0) (h₂ : M₂ᴴ * M₃ = 0) (r₁ : M₁.rank ≤ 1) (r₂ : M₂.rank ≤ 1) :
    vonNeumannEntropy ((M₁ + M₂ + M₃) * (M₁ + M₂ + M₃)ᴴ) ≤
      Real.negMulLog (frobeniusNorm M₁ ^ 2) / Real.log 2 +
        Real.negMulLog (frobeniusNorm M₂ ^ 2) / Real.log 2 + vonNeumannEntropy (M₃ * M₃ᴴ) := by
  have h₁' : (M₂ + M₃) * M₁ᴴ = 0 := by
    have := congrArg conjTranspose h₁
    rwa [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_zero] at this
  have h₂' : M₃ᴴ * M₂ = 0 := by
    have := congrArg conjTranspose h₂
    rwa [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_zero] at this
  have e₁ : (M₁ + M₂ + M₃) * (M₁ + M₂ + M₃)ᴴ = M₁ * M₁ᴴ + (M₂ + M₃) * (M₂ + M₃)ᴴ := by
    calc (M₁ + M₂ + M₃) * (M₁ + M₂ + M₃)ᴴ = M₁ * M₁ᴴ + M₁ * (M₂ + M₃)ᴴ + (M₂ + M₃) * M₁ᴴ +
        (M₂ + M₃) * (M₂ + M₃)ᴴ := by
          simp only [conjTranspose_add, Matrix.add_mul, Matrix.mul_add]
          abel
      _ = _ := by rw [h₁, h₁', add_zero, add_zero]
  have e₂ : (M₂ + M₃)ᴴ * (M₂ + M₃) = M₂ᴴ * M₂ + M₃ᴴ * M₃ := by
    calc (M₂ + M₃)ᴴ * (M₂ + M₃) = M₂ᴴ * M₂ + M₂ᴴ * M₃ + M₃ᴴ * M₂ + M₃ᴴ * M₃ := by
          simp only [conjTranspose_add, Matrix.add_mul, Matrix.mul_add]
          abel
      _ = _ := by rw [h₂, h₂', add_zero, add_zero]
  rw [e₁]
  calc vonNeumannEntropy (M₁ * M₁ᴴ + (M₂ + M₃) * (M₂ + M₃)ᴴ) ≤
        vonNeumannEntropy (M₁ * M₁ᴴ) + vonNeumannEntropy ((M₂ + M₃) * (M₂ + M₃)ᴴ) :=
        vonNeumannEntropy_add_le (posSemidef_self_mul_conjTranspose M₁)
          (posSemidef_self_mul_conjTranspose (M₂ + M₃))
    _ = vonNeumannEntropy (M₁ * M₁ᴴ) + vonNeumannEntropy (M₂ᴴ * M₂ + M₃ᴴ * M₃) := by
        rw [vonNeumannEntropy_mul_conjTranspose_comm (M₂ + M₃), e₂]
    _ ≤ vonNeumannEntropy (M₁ * M₁ᴴ) +
        (vonNeumannEntropy (M₂ᴴ * M₂) + vonNeumannEntropy (M₃ᴴ * M₃)) :=
        add_le_add le_rfl (vonNeumannEntropy_add_le (posSemidef_conjTranspose_mul_self M₂)
          (posSemidef_conjTranspose_mul_self M₃))
    _ = _ := by
        rw [← vonNeumannEntropy_mul_conjTranspose_comm M₂,
          ← vonNeumannEntropy_mul_conjTranspose_comm M₃,
          vonNeumannEntropy_mul_conjTranspose_of_rank_le_one r₁,
          vonNeumannEntropy_mul_conjTranspose_of_rank_le_one r₂]
        ring

end Cuts

end B0208
