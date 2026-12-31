module

public import B0197.Approximation.SideWeight

@[expose] public section

namespace B0197

open Statements MeasureTheory Filter Topology Set

noncomputable section

variable {l : ℕ}

def rectangleSteps (v w : (Fin l → ℝ) × (Fin l → ℝ)) (R : ℝ) :
    ℕ → (Fin l → ℝ) × (Fin l → ℝ)
  | 0 => R • v
  | 1 => R⁻¹ • w
  | 2 => -(R • v)
  | _ => -(R⁻¹ • w)

theorem stepPoint_rectangleSteps (v w : (Fin l → ℝ) × (Fin l → ℝ)) {R : ℝ} (hR : R ≠ 0)
    (hvw : symp v.1 v.2 w.1 w.2 = 1) :
    stepPoint (rectangleSteps v w R) 4 = ⟨0, 0, 1⟩ := by
  have h : stepPoint (rectangleSteps v w R) 4 = pathProd (loopPath (R • v) (R⁻¹ • w)) := by
    simp only [stepPoint, rectangleSteps, loopPath, pathProd_cons, pathProd_nil, one_mul,
      mul_one, mul_assoc]
  rw [h, pathProd_loopPath, Prod.smul_fst, Prod.smul_snd, Prod.smul_fst, Prod.smul_snd,
    symp_smul, hvw, mul_inv_cancel₀ hR, one_mul]

theorem sum_rectangleSteps (v w : (Fin l → ℝ) × (Fin l → ℝ)) (R : ℝ) :
    ∑ j ∈ Finset.range 4, rectangleSteps v w R j = 0 := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, rectangleSteps]
  abel

theorem heisDist_one_stepPoint_le (hl : 0 < l) (p : ℕ → (Fin l → ℝ) × (Fin l → ℝ)) (j : ℕ) :
    heisDist 1 (stepPoint p j) ≤ ∑ i ∈ Finset.range j, horizNorm (p i) := by
  induction j with
  | zero => simp [stepPoint, heisDist_self]
  | succ j ih =>
    rw [Finset.sum_range_succ]
    exact (heisDist_triangle hl 1 (stepPoint p j) (stepPoint p (j + 1))).trans
      (add_le_add ih (heisDist_mul_horiz_le _ _))

def symplecticPartner (v : (Fin l → ℝ) × (Fin l → ℝ)) : (Fin l → ℝ) × (Fin l → ℝ) :=
  (horizNorm v ^ 2)⁻¹ • (-v.2, v.1)

theorem symp_symplecticPartner {v : (Fin l → ℝ) × (Fin l → ℝ)} (hv : horizNorm v ≠ 0) :
    symp v.1 v.2 (symplecticPartner v).1 (symplecticPartner v).2 = 1 := by
  have h : symp v.1 v.2 (-v.2) v.1 = horizNorm v ^ 2 := by
    rw [horizNorm_sq, symp]
    exact Finset.sum_congr rfl fun i _ => by simp only [Pi.neg_apply]; ring
  have h2 := symp_smul 1 (horizNorm v ^ 2)⁻¹ v.1 v.2 (-v.2) v.1
  simp only [one_smul, one_mul] at h2
  rw [symplecticPartner, Prod.smul_fst, Prod.smul_snd, h2, h, inv_mul_cancel₀ (pow_ne_zero 2 hv)]

theorem horizNorm_symplecticPartner {v : (Fin l → ℝ) × (Fin l → ℝ)} (hv : horizNorm v ≠ 0) :
    horizNorm (symplecticPartner v) = (horizNorm v)⁻¹ := by
  have h : horizNorm ((-v.2, v.1) : (Fin l → ℝ) × (Fin l → ℝ)) = horizNorm v := by
    unfold horizNorm
    congr 1
    exact Finset.sum_congr rfl fun i _ => by simp only [Pi.neg_apply]; ring
  rw [symplecticPartner, horizNorm_smul, h, abs_of_pos (by positivity), sq, mul_inv,
    inv_mul_cancel_right₀ hv]

def horizBasisVec : Fin l ⊕ Fin l → (Fin l → ℝ) × (Fin l → ℝ)
  | Sum.inl i => (Pi.single i 1, 0)
  | Sum.inr i => (0, Pi.single i 1)

def horizCoord (p : (Fin l → ℝ) × (Fin l → ℝ)) : Fin l ⊕ Fin l → ℝ
  | Sum.inl i => p.1 i
  | Sum.inr i => p.2 i

theorem sum_horizCoord_smul (p : (Fin l → ℝ) × (Fin l → ℝ)) :
    ∑ i, horizCoord p i • horizBasisVec i = p := by
  rw [Fintype.sum_sum_type]
  simp only [horizCoord, horizBasisVec, Prod.smul_mk, smul_zero]
  refine Prod.ext ?_ ?_
  · simp only [Prod.fst_add, Prod.fst_sum, Finset.sum_const_zero, add_zero]
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  · simp only [Prod.snd_add, Prod.snd_sum, Finset.sum_const_zero, zero_add]
    ext j
    simp [Finset.sum_apply, Pi.single_apply]

theorem horizNorm_horizBasisVec (i : Fin l ⊕ Fin l) : horizNorm (horizBasisVec i) = 1 := by
  cases i with
  | inl i => simp [horizNorm, horizBasisVec, Pi.single_apply]
  | inr i => simp [horizNorm, horizBasisVec, Pi.single_apply]

theorem horizCoord_add (p q : (Fin l → ℝ) × (Fin l → ℝ)) (i : Fin l ⊕ Fin l) :
    horizCoord (p + q) i = horizCoord p i + horizCoord q i := by
  cases i <;> rfl

theorem horizCoord_smul (c : ℝ) (p : (Fin l → ℝ) × (Fin l → ℝ)) (i : Fin l ⊕ Fin l) :
    horizCoord (c • p) i = c * horizCoord p i := by
  cases i <;> rfl

theorem horizCoord_neg (p : (Fin l → ℝ) × (Fin l → ℝ)) (i : Fin l ⊕ Fin l) :
    horizCoord (-p) i = -horizCoord p i := by
  cases i <;> rfl

theorem horizCoord_zero (i : Fin l ⊕ Fin l) :
    horizCoord (0 : (Fin l → ℝ) × (Fin l → ℝ)) i = 0 := by
  cases i <;> rfl

theorem abs_horizCoord_le (p : (Fin l → ℝ) × (Fin l → ℝ)) (i : Fin l ⊕ Fin l) :
    |horizCoord p i| ≤ horizNorm p := by
  have h : horizCoord p i ^ 2 ≤ horizNorm p ^ 2 := by
    rw [horizNorm_sq]
    cases i with
    | inl i =>
      exact (le_add_of_nonneg_right (sq_nonneg (p.2 i))).trans
        (Finset.single_le_sum (f := fun j => p.1 j ^ 2 + p.2 j ^ 2)
          (fun j _ => by positivity) (Finset.mem_univ i))
    | inr i =>
      exact (le_add_of_nonneg_left (sq_nonneg (p.1 i))).trans
        (Finset.single_le_sum (f := fun j => p.1 j ^ 2 + p.2 j ^ 2)
          (fun j _ => by positivity) (Finset.mem_univ i))
  exact abs_le.2 (abs_le_of_sq_le_sq' h (horizNorm_nonneg p))

theorem integral_sideWeight [Fact (0 < l)] {ζ : Heis l → ℝ} (hζ : Continuous ζ)
    (hζs : HasCompactSupport ζ) (g₀ c : Heis l) {t : ℝ} (ht : 0 < t)
    (p : (Fin l → ℝ) × (Fin l → ℝ)) :
    ∫ g, sideWeight ζ g₀ t c p g = ∫ u, ζ u := by
  have h := integral_swap_side ζ hζ hζs (fun _ => (1 : ℝ)) stronglyMeasurable_const g₀ c ht
    zero_le_one p fun _ _ _ _ => by simp
  simp only [smul_eq_mul, mul_one, intervalIntegral.integral_const, sub_zero, one_mul] at h
  exact h.symm

end

end B0197
