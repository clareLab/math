module

public import B0047.Five.Star
public import B0170.Qubit.InteriorData
public import B0170.Qubit.ProductState

@[expose] public section

namespace B0170

open B0047

def interiorTable (p : Fin 6) (T : Finset (Fin 6)) : ℕ :=
  RByCard (T.card + if p ∈ T then 1 else 0)

theorem interior_decomposition : ∀ (p : Fin 6) (T : Finset (Fin 6)),
    coefficientScale * interiorTable p T =
      ∑ b, basisCoefficients p b * starTable (basisArms b) T + starDecompSum (extraStars p) T := by
  decide +kernel

theorem coordinate_inverse : ∀ s s' : Fin 31,
    ∑ b, coordinateMatrix b s * (starTable (basisArms b) (repSets s') : ℤ) =
      if s = s' then (interiorScale : ℤ) else 0 := by
  decide +kernel

theorem repSets_cover : ∀ T : Finset (Fin 6), T ≠ ∅ → 5 ∉ T → ∃ s, repSets s = T := by
  decide +kernel

theorem coordinate_bound : ∀ (p : Fin 6) (b : Fin 31),
    (∑ s, |coordinateMatrix b s|) * (coefficientScale : ℤ) ≤
      112 * interiorScale * basisCoefficients p b := by
  decide +kernel

theorem starTable_compl (w : Fin 6 → ℕ) (T : Finset (Fin 6)) :
    starTable w Tᶜ = starTable w T := by
  unfold starTable
  rw [compl_compl, min_comm]

theorem starTable_empty (w : Fin 6 → ℕ) : starTable w ∅ = 0 := by
  simp [starTable]

theorem isMinCutTable_starTable (w : Fin 6 → ℕ) :
    IsMinCutTable fun T => (starTable w T : ℝ) := by
  convert isMinCutTable_star (fun a => (w a : ℝ)) (fun a => Nat.cast_nonneg _) using 2 with T
  simp [starTable]

noncomputable def coordinate (δ : Finset (Fin 6) → ℝ) (b : Fin 31) : ℝ :=
  (∑ s, (coordinateMatrix b s : ℝ) * δ (repSets s)) / interiorScale

theorem interiorScale_pos : (0 : ℝ) < interiorScale := by
  norm_num [interiorScale]

theorem coefficientScale_pos : (0 : ℝ) < coefficientScale := by
  norm_num [coefficientScale]

theorem sum_coordinate_mul_rep (δ : Finset (Fin 6) → ℝ) (s' : Fin 31) :
    ∑ b, coordinate δ b * starTable (basisArms b) (repSets s') = δ (repSets s') := by
  have h : ∀ s, ∑ b, (coordinateMatrix b s : ℝ) * δ (repSets s) *
      starTable (basisArms b) (repSets s') =
      δ (repSets s) * (if s = s' then (interiorScale : ℝ) else 0) := by
    intro s
    have h' : (∑ b, (coordinateMatrix b s : ℝ) * (starTable (basisArms b) (repSets s') : ℝ)) =
        if s = s' then (interiorScale : ℝ) else 0 := by
      have := coordinate_inverse s s'
      split_ifs at this ⊢ with hs
      · exact_mod_cast this
      · exact_mod_cast this
    rw [← h', Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    ring
  simp only [coordinate, div_mul_eq_mul_div, ← Finset.sum_div, Finset.sum_mul]
  rw [Finset.sum_comm, Finset.sum_congr rfl fun s _ => h s]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  field_simp [interiorScale_pos.ne']

theorem sum_coordinate_mul (δ : Finset (Fin 6) → ℝ) (hδ : IsSymTable δ) (T : Finset (Fin 6)) :
    ∑ b, coordinate δ b * starTable (basisArms b) T = δ T := by
  by_cases hT : T = ∅
  · subst hT
    simp [starTable_empty, hδ.1]
  by_cases h5 : (5 : Fin 6) ∈ T
  · by_cases hTc : Tᶜ = ∅
    · have hu : T = Finset.univ := by
        rw [← compl_compl T, hTc, Finset.compl_empty]
      subst hu
      have e : ∀ w : Fin 6 → ℕ, starTable w Finset.univ = 0 := fun w => by
        rw [← Finset.compl_empty, starTable_compl, starTable_empty]
      have e2 : δ Finset.univ = 0 := by rw [← Finset.compl_empty, hδ.2, hδ.1]
      simp [e, e2]
    · obtain ⟨s, hs⟩ := repSets_cover Tᶜ hTc (by simpa using h5)
      have e1 : ∀ b, starTable (basisArms b) T = starTable (basisArms b) (repSets s) := by
        intro b
        rw [hs, starTable_compl]
      simp only [e1]
      rw [sum_coordinate_mul_rep, hs, hδ.2]
  · obtain ⟨s, hs⟩ := repSets_cover T hT h5
    rw [← hs]
    exact sum_coordinate_mul_rep δ s

theorem coefficient_nonneg (p : Fin 6) (δ : Finset (Fin 6) → ℝ) (hb : ∀ T, |δ T| ≤ 1 / 112)
    (b : Fin 31) : 0 ≤ (basisCoefficients p b : ℝ) / coefficientScale + coordinate δ b := by
  have hc : |∑ s, (coordinateMatrix b s : ℝ) * δ (repSets s)| ≤
      (∑ s, |(coordinateMatrix b s : ℝ)|) * (1 / 112) := by
    calc |∑ s, (coordinateMatrix b s : ℝ) * δ (repSets s)|
        ≤ ∑ s, |(coordinateMatrix b s : ℝ) * δ (repSets s)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ s, |(coordinateMatrix b s : ℝ)| * |δ (repSets s)| := by simp only [abs_mul]
      _ ≤ ∑ s, |(coordinateMatrix b s : ℝ)| * (1 / 112) :=
          Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hb _) (abs_nonneg _)
      _ = _ := by rw [Finset.sum_mul]
  have hB : (∑ s, |(coordinateMatrix b s : ℝ)|) * coefficientScale ≤
      112 * interiorScale * basisCoefficients p b := by
    have := coordinate_bound p b
    exact_mod_cast this
  have h1 := neg_abs_le (∑ s, (coordinateMatrix b s : ℝ) * δ (repSets s))
  have hD := interiorScale_pos
  have hDl := coefficientScale_pos
  unfold coordinate
  rw [div_add_div _ _ hDl.ne' hD.ne']
  apply div_nonneg _ (by positivity)
  have hX : -((∑ s, |(coordinateMatrix b s : ℝ)|) * (1 / 112)) ≤
      ∑ s, (coordinateMatrix b s : ℝ) * δ (repSets s) := by linarith
  have hY : coefficientScale * -((∑ s, |(coordinateMatrix b s : ℝ)|) * (1 / 112)) ≤
      coefficientScale * ∑ s, (coordinateMatrix b s : ℝ) * δ (repSets s) :=
    mul_le_mul_of_nonneg_left hX hDl.le
  linarith

theorem isMinCutTable_interior (p : Fin 6) (δ : Finset (Fin 6) → ℝ) (hδ : IsSymTable δ)
    (hb : ∀ T, |δ T| ≤ 1 / 112) :
    IsMinCutTable fun T => (interiorTable p T : ℝ) + δ T := by
  have hdec : ∀ T, (interiorTable p T : ℝ) + δ T =
      ∑ b, ((basisCoefficients p b : ℝ) / coefficientScale + coordinate δ b) *
        starTable (basisArms b) T + (starDecompSum (extraStars p) T : ℝ) / coefficientScale := by
    intro T
    have h1 : (coefficientScale : ℝ) * interiorTable p T =
        ∑ b, (basisCoefficients p b : ℝ) * starTable (basisArms b) T +
          starDecompSum (extraStars p) T := by
      exact_mod_cast interior_decomposition p T
    have h2 : (interiorTable p T : ℝ) = (∑ b, (basisCoefficients p b : ℝ) *
        starTable (basisArms b) T + starDecompSum (extraStars p) T) / coefficientScale := by
      rw [eq_div_iff coefficientScale_pos.ne', mul_comm, h1]
    rw [h2, ← sum_coordinate_mul δ hδ T]
    simp only [add_mul, Finset.sum_add_distrib, add_div, Finset.sum_div, div_mul_eq_mul_div]
    ring
  have hfun : (fun T => (interiorTable p T : ℝ) + δ T) =
      (∑ b, ((basisCoefficients p b : ℝ) / coefficientScale + coordinate δ b) •
        fun T => (starTable (basisArms b) T : ℝ)) +
        fun T => (starDecompSum (extraStars p) T : ℝ) / coefficientScale := by
    funext T
    rw [hdec]
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [hfun]
  refine IsMinCutTable.add ?_ (isMinCutTable_starDecompSum _ _ coefficientScale_pos.le)
  refine Finset.sum_induction _ IsMinCutTable (fun _ _ ha hb => ha.add hb) isMinCutTable_zero
    fun b _ => ?_
  exact (isMinCutTable_starTable _).smul (coefficient_nonneg p δ hb b)

end B0170
