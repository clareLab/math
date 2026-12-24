module

public import B0098.Matrix.Distance

@[expose] public section

namespace B0098

open Matrix Statements
open scoped ComplexOrder MatrixOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem lamMax_eq {M : Matrix ι ι ℂ} (hM : M.IsHermitian) : lamMax M = ⨆ i, hM.eigenvalues i := by
  rw [lamMax, dite_eq_left hM]

theorem eigenvalues_le_lamMax {M : Matrix ι ι ℂ} (hM : M.IsHermitian) (k : ι) :
    hM.eigenvalues k ≤ lamMax M := by
  rw [lamMax_eq hM]
  exact le_ciSup (Set.finite_range _).bddAbove k

theorem lamMax_nonneg {M : Matrix ι ι ℂ} (hM : M.PosSemidef) : 0 ≤ lamMax M := by
  rw [lamMax_eq hM.1]
  rcases isEmpty_or_nonempty ι with h | h
  · rw [Real.iSup_of_isEmpty]
  · exact le_ciSup_of_le (Set.finite_range _).bddAbove (Classical.arbitrary ι)
      (hM.eigenvalues_nonneg _)

theorem lamMax_of_isEmpty [IsEmpty ι] (M : Matrix ι ι ℂ) : lamMax M = 0 := by
  unfold lamMax
  split_ifs
  · exact Real.iSup_of_isEmpty _
  · rfl

theorem nonneg_of_posSemidef_cfc {A : Matrix ι ι ℂ} (hA : A.IsHermitian) {f : ℝ → ℝ}
    (h : (hA.cfc f).PosSemidef) (k : ι) : 0 ≤ f (hA.eigenvalues k) := by
  have h1 := h.conjTranspose_mul_mul_same (hA.eigenvectorUnitary : Matrix ι ι ℂ)
  rw [cfc_eq_conj] at h1
  have e : (hA.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ * ((hA.eigenvectorUnitary : Matrix ι ι ℂ) *
      diagonal (fun k => (f (hA.eigenvalues k) : ℂ)) * (hA.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ) *
      (hA.eigenvectorUnitary : Matrix ι ι ℂ) = diagonal (fun k => (f (hA.eigenvalues k) : ℂ)) := by
    simp only [← Matrix.mul_assoc]
    rw [eigenvectorUnitary_conjTranspose_mul, Matrix.one_mul, Matrix.mul_assoc,
      eigenvectorUnitary_conjTranspose_mul, Matrix.mul_one]
  rw [e] at h1
  exact Complex.zero_le_real.mp (posSemidef_diagonal_iff.mp h1 k)

theorem cfc_const_eq {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (l : ℝ) :
    hA.cfc (fun _ => l) = l • (1 : Matrix ι ι ℂ) := by
  rw [← cfc_const_one hA, ← IsHermitian.cfc_const_mul]
  simp

theorem smul_one_sub_eq_cfc {M : Matrix ι ι ℂ} (hM : M.IsHermitian) (l : ℝ) :
    l • (1 : Matrix ι ι ℂ) - M = hM.cfc (fun x => l - x) := by
  rw [cfc_sub hM (fun _ => l) (fun x => x), cfc_id_eq, cfc_const_eq]

theorem lamMax_le_iff [Nonempty ι] {M : Matrix ι ι ℂ} (hM : M.IsHermitian) (l : ℝ) :
    lamMax M ≤ l ↔ (l • (1 : Matrix ι ι ℂ) - M).PosSemidef := by
  rw [smul_one_sub_eq_cfc hM]
  constructor
  · intro h
    exact posSemidef_cfc hM fun k => sub_nonneg.mpr ((eigenvalues_le_lamMax hM k).trans h)
  · intro h
    rw [lamMax_eq hM]
    exact ciSup_le fun k => sub_nonneg.mp (nonneg_of_posSemidef_cfc hM h k)

theorem lam_max_loewner : LamMaxLoewner := by
  intro ι _ _ _ M l hM
  exact lamMax_le_iff hM.1 l

theorem entropy_value_le_iff {a b : ℝ} (ha : 0 ≤ a) :
    (if a ≤ 0 then ⊤ else ((-Real.log a : ℝ) : EReal)) ≤
      (if b ≤ 0 then ⊤ else ((-Real.log b : ℝ) : EReal)) ↔ b ≤ a := by
  by_cases ha0 : a ≤ 0
  · have e : a = 0 := le_antisymm ha0 ha
    subst e
    by_cases hb0 : b ≤ 0
    · rw [ite_eq_left le_rfl, ite_eq_left hb0]
      exact iff_of_true le_rfl hb0
    · rw [ite_eq_left le_rfl, ite_eq_right hb0]
      exact iff_of_false (not_le.mpr (EReal.coe_lt_top _)) hb0
  · by_cases hb0 : b ≤ 0
    · rw [ite_eq_right ha0, ite_eq_left hb0]
      exact iff_of_true le_top (by linarith [not_le.mp ha0])
    · rw [ite_eq_right ha0, ite_eq_right hb0, EReal.coe_le_coe_iff, neg_le_neg_iff]
      exact Real.log_le_log_iff (not_le.mp hb0) (not_le.mp ha0)

theorem minEntropy_le_iff {M : Matrix ι ι ℂ} (hM : M.PosSemidef) (N : Matrix ι ι ℂ) :
    minEntropy M ≤ minEntropy N ↔ lamMax N ≤ lamMax M :=
  entropy_value_le_iff (lamMax_nonneg hM)

theorem iSup_minEntropy_le_iff {B : Matrix ι ι ℂ → Prop} (hB : ∀ τ, B τ → τ.PosSemidef)
    (σ : Matrix ι ι ℂ) :
    (⨆ (τ : Matrix ι ι ℂ) (_ : B τ), minEntropy τ) ≤ minEntropy σ ↔
      ∀ τ, B τ → lamMax σ ≤ lamMax τ := by
  rw [iSup₂_le_iff]
  exact forall₂_congr fun τ hτ => minEntropy_le_iff (hB τ hτ) σ

theorem smoothing_operator_form : SmoothingOperatorForm := by
  intro ι _ _ ε ρ σ _ hσ
  unfold smoothMinEntropy
  rw [iSup_minEntropy_le_iff (fun τ hτ => hτ.1.1) σ]
  rcases isEmpty_or_nonempty ι with hι | hι
  · constructor
    · intro _ τ _ _ c _
      have e : c • (1 : Matrix ι ι ℂ) - σ = 0 := by
        ext i
        exact isEmptyElim i
      rw [e]
      exact PosSemidef.zero
    · intro _ τ _
      rw [lamMax_of_isEmpty, lamMax_of_isEmpty]
  · constructor
    · intro h τ hτ1 hτ2 c hc
      exact (lamMax_le_iff hσ.1 c).mp ((h τ ⟨hτ1, hτ2⟩).trans ((lamMax_le_iff hτ1.1.1 c).mpr hc))
    · intro h τ hτ
      exact (lamMax_le_iff hσ.1 _).mpr (h τ hτ.1 hτ.2 _ ((lamMax_le_iff hτ.1.1.1 _).mp le_rfl))

theorem entropy_value_base_le_iff {b : ℝ} (hb : 1 < b) (x y : ℝ) :
    (if x ≤ 0 then ⊤ else ((-Real.logb b x : ℝ) : EReal)) ≤
        (if y ≤ 0 then ⊤ else ((-Real.logb b y : ℝ) : EReal)) ↔
      (if x ≤ 0 then ⊤ else ((-Real.log x : ℝ) : EReal)) ≤
        (if y ≤ 0 then ⊤ else ((-Real.log y : ℝ) : EReal)) := by
  have hlb : 0 < Real.log b := Real.log_pos hb
  by_cases hx : x ≤ 0
  · by_cases hy : y ≤ 0
    · rw [ite_eq_left hx, ite_eq_left hy, ite_eq_left hx, ite_eq_left hy]
    · rw [ite_eq_left hx, ite_eq_right hy, ite_eq_left hx, ite_eq_right hy]
      exact iff_of_false (not_le.mpr (EReal.coe_lt_top _)) (not_le.mpr (EReal.coe_lt_top _))
  · by_cases hy : y ≤ 0
    · rw [ite_eq_right hx, ite_eq_left hy, ite_eq_right hx, ite_eq_left hy]
      exact iff_of_true le_top le_top
    · rw [ite_eq_right hx, ite_eq_right hy, ite_eq_right hx, ite_eq_right hy, EReal.coe_le_coe_iff,
        EReal.coe_le_coe_iff, Real.logb, Real.logb, ← neg_div, ← neg_div,
        div_le_div_iff_of_pos_right hlb]

theorem base_independence : BaseIndependence := by
  intro ι _ _ ε b ρ σ hb
  unfold smoothMinEntropyBase smoothMinEntropy
  rw [iSup₂_le_iff, iSup₂_le_iff]
  exact forall₂_congr fun τ _ => entropy_value_base_le_iff hb (lamMax τ) (lamMax σ)

theorem smoothing_ball_inclusion : SmoothingBallInclusion := by
  intro ι _ _ ε ρ hρ
  unfold smoothMinEntropy smoothMinEntropyTrace
  exact iSup₂_mono' fun τ hτ =>
    ⟨τ, ⟨hτ.1, (traceDistance_le_purifiedDistance hρ hτ.1).trans hτ.2⟩, le_rfl⟩

end B0098
