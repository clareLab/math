module

public import B0172.Propeller.FewCells
public import Mathlib.Tactic.Module

@[expose] public section

namespace B0172

open MeasureTheory ProbabilityTheory Set Real
open scoped RealInnerProductSpace

variable {n k : ℕ}

theorem ae_mem_scoreCell_of_sum_inner_eq [NeZero k] {A : Fin k → Set (EuclideanSpace ℝ (Fin n))}
    (hA : IsPartition A) (w : Fin k → EuclideanSpace ℝ (Fin n))
    (h : ∑ i, ⟪w i, moment (A i)⟫ =
      ∫ x, maxInner w x ∂stdGaussian (EuclideanSpace ℝ (Fin n))) (i : Fin k) :
    ∀ᵐ x ∂stdGaussian (EuclideanSpace ℝ (Fin n)), x ∈ A i → x ∈ scoreCell w Finset.univ i := by
  have hD : ∀ j, 0 ≤ (∫ x in A j, maxInner w x ∂stdGaussian (EuclideanSpace ℝ (Fin n))) -
      ⟪w j, moment (A j)⟫ := fun j ↦ by
    rw [inner_moment, sub_nonneg]
    exact setIntegral_mono (integrable_inner_stdGaussian (w j)).integrableOn
      (integrable_maxInner w).integrableOn fun x ↦ inner_le_maxInner w x j
  have hsum : ∑ j, ((∫ x in A j, maxInner w x ∂stdGaussian (EuclideanSpace ℝ (Fin n))) -
      ⟪w j, moment (A j)⟫) = 0 := by
    rw [Finset.sum_sub_distrib, sum_setIntegral hA (integrable_maxInner w), h, sub_self]
  have hi := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hD j).1 hsum i (Finset.mem_univ i)
  rw [inner_moment, ← integral_sub (integrable_maxInner w).integrableOn
    (integrable_inner_stdGaussian (w i)).integrableOn] at hi
  have hfi : Integrable (fun x ↦ maxInner w x - ⟪w i, x⟫)
      ((stdGaussian (EuclideanSpace ℝ (Fin n))).restrict (A i)) :=
    ((integrable_maxInner w).sub (integrable_inner_stdGaussian (w i))).integrableOn
  have hf0 : 0 ≤ᵐ[(stdGaussian (EuclideanSpace ℝ (Fin n))).restrict (A i)]
      fun x ↦ maxInner w x - ⟪w i, x⟫ :=
    ae_of_all _ fun x ↦ sub_nonneg.2 (inner_le_maxInner w x i)
  have hz := (integral_eq_zero_iff_of_nonneg_ae hf0 hfi).1 hi
  rw [Filter.EventuallyEq, ae_restrict_iff' (hA.1 i)] at hz
  filter_upwards [hz] with x hx hxA
  have hxi := hx hxA
  simp only [Pi.zero_apply, sub_eq_zero] at hxi
  refine mem_scoreCell.2 fun j _ ↦ ?_
  have h2 := inner_le_maxInner w x j
  linarith

theorem ae_eq_of_ae_subset {A V : Fin k → Set (EuclideanSpace ℝ (Fin n))} (hA : IsPartition A)
    (hV : IsPartition V)
    (h : ∀ i, ∀ᵐ x ∂stdGaussian (EuclideanSpace ℝ (Fin n)), x ∈ A i → x ∈ V i) (i : Fin k) :
    A i =ᵐ[stdGaussian (EuclideanSpace ℝ (Fin n))] V i := by
  rw [Filter.eventuallyEqSet_iff]
  filter_upwards [hA.2, hV.2, ae_all_iff.2 h] with x hxA hxV hx
  refine ⟨hx i, fun hxi ↦ ?_⟩
  obtain ⟨j, hj, _⟩ := hxA
  have hji : j = i := hxV.unique (hx j hj) hxi
  rw [← hji]
  exact hj

theorem scoreCell_smul {w : Fin k → EuclideanSpace ℝ (Fin n)} {c : ℝ} (hc : 0 < c)
    (J : Finset (Fin k)) (m : Fin k) :
    scoreCell (fun j ↦ c • w j) J m = scoreCell w J m := by
  ext x
  simp only [mem_scoreCell, real_inner_smul_left]
  exact forall₂_congr fun j _ ↦
    ⟨fun h ↦ le_of_mul_le_mul_left h hc, fun h ↦ mul_le_mul_of_nonneg_left h hc.le⟩

theorem sum_dist_sq_three {z₀ z₁ z₂ : EuclideanSpace ℝ (Fin n)} (hz : z₀ + z₁ + z₂ = 0) :
    ‖z₀ - z₁‖ ^ 2 + ‖z₁ - z₂‖ ^ 2 + ‖z₂ - z₀‖ ^ 2 = 3 * (‖z₀‖ ^ 2 + ‖z₁‖ ^ 2 + ‖z₂‖ ^ 2) := by
  have h0 : ‖z₀ + z₁ + z₂‖ ^ 2 = 0 := by rw [hz, norm_zero]; norm_num
  rw [norm_add_sq_real, norm_add_sq_real, inner_add_left] at h0
  rw [norm_sub_sq_real, norm_sub_sq_real, norm_sub_sq_real, real_inner_comm z₀ z₂]
  linarith

theorem two_le_of_orthonormal {u v : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (huv : ⟪u, v⟫ = 0) : 2 ≤ n := by
  have hli : LinearIndependent ℝ ![u, v] := by
    rw [LinearIndependent.pair_iff]
    intro s t h
    have h1 : ⟪u, s • u + t • v⟫ = 0 := by rw [h, inner_zero_right]
    have h2 : ⟪v, s • u + t • v⟫ = 0 := by rw [h, inner_zero_right]
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hu, huv] at h1
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hv, real_inner_comm, huv] at h2
    exact ⟨by nlinarith, by nlinarith⟩
  have h := hli.fintype_card_le_finrank
  rwa [Fintype.card_fin, finrank_euclideanSpace_fin] at h

theorem eq_smul_propellerPoint {z : Fin 3 → EuclideanSpace ℝ (Fin n)} {a : ℝ} (ha : 0 < a)
    (hz : z 0 + z 1 + z 2 = 0) (h01 : ‖z 0 - z 1‖ = a) (h12 : ‖z 1 - z 2‖ = a)
    (h20 : ‖z 2 - z 0‖ = a) :
    ∃ u v : EuclideanSpace ℝ (Fin n), ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ ⟪u, v⟫ = 0 ∧
      ∀ j : Fin 3, z j = (a / √3) • propellerPoint u v j := by
  have s0 : ⟪z 0, z 0 + z 1 + z 2⟫ = 0 := by rw [hz, inner_zero_right]
  have s1 : ⟪z 1, z 0 + z 1 + z 2⟫ = 0 := by rw [hz, inner_zero_right]
  have s2 : ⟪z 2, z 0 + z 1 + z 2⟫ = 0 := by rw [hz, inner_zero_right]
  simp only [inner_add_right, real_inner_self_eq_norm_sq] at s0 s1 s2
  rw [real_inner_comm (z 0) (z 1)] at s1
  rw [real_inner_comm (z 0) (z 2), real_inner_comm (z 1) (z 2)] at s2
  have e01 := norm_sub_sq_real (z 0) (z 1)
  have e12 := norm_sub_sq_real (z 1) (z 2)
  have e20 := norm_sub_sq_real (z 2) (z 0)
  rw [real_inner_comm (z 0) (z 2)] at e20
  rw [h01] at e01
  rw [h12] at e12
  rw [h20] at e20
  have hN0 : ‖z 0‖ ^ 2 = a ^ 2 / 3 := by linarith
  have hP01 : ⟪z 0, z 1⟫ = -(a ^ 2 / 6) := by linarith
  have hP02 : ⟪z 0, z 2⟫ = -(a ^ 2 / 6) := by linarith
  have ha0 : a ≠ 0 := ha.ne'
  have h3 : (0 : ℝ) < √3 := by positivity
  have h3' : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3ne : √3 ≠ 0 := h3.ne'
  have hz0 : z 0 = -(z 1 + z 2) := by rw [← sub_eq_zero, sub_neg_eq_add, ← add_assoc, hz]
  refine ⟨(√3 / a) • z 0, a⁻¹ • (z 1 - z 2), ?_, ?_, ?_, ?_⟩
  · refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 ?_
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, div_pow, h3', hN0, one_pow,
      div_mul_div_comm, mul_comm 3 (a ^ 2)]
    exact div_self (mul_ne_zero (pow_ne_zero 2 ha0) three_ne_zero)
  · refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 ?_
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, h12, inv_pow, one_pow]
    exact inv_mul_cancel₀ (pow_ne_zero 2 ha0)
  · rw [real_inner_smul_left, real_inner_smul_right, inner_sub_right, hP01, hP02, sub_self,
      mul_zero, mul_zero]
  · intro j
    fin_cases j
    · change z 0 = (a / √3) • propellerPoint _ _ ((0 : Fin 3) : ℕ)
      rw [propellerPoint_zero]
      match_scalars <;> field_simp <;> ring
    · change z 1 = (a / √3) • propellerPoint _ _ ((1 : Fin 3) : ℕ)
      rw [propellerPoint_one, hz0]
      match_scalars <;> field_simp <;> ring
    · change z 2 = (a / √3) • propellerPoint _ _ ((2 : Fin 3) : ℕ)
      rw [propellerPoint_two, hz0]
      match_scalars <;> field_simp <;> ring

theorem injective_of_three {z : Fin 3 → EuclideanSpace ℝ (Fin n)} (h01 : z 0 ≠ z 1)
    (h12 : z 1 ≠ z 2) (h20 : z 2 ≠ z 0) : Function.Injective z := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all

theorem eq_of_sum_le {p a b c F : ℝ} (hp : 0 < p) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hle : F ≤ p / 2 * (a + b + c)) (hdist : a ^ 2 + b ^ 2 + c ^ 2 = 3 * F)
    (hF : F = 9 * p ^ 2 / 4) : a = b ∧ b = c ∧ a = 3 * p / 2 := by
  subst hF
  have hs : 9 * p / 2 ≤ a + b + c := by
    have h1 : p * (9 * p / 2) ≤ p * (a + b + c) := by linarith
    exact le_of_mul_le_mul_left h1 hp
  have hsq : (a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2 ≤ 0 := by
    nlinarith [mul_le_mul hs hs (by linarith) (by linarith)]
  have hab : a = b := by
    have h1 : (a - b) ^ 2 = 0 :=
      le_antisymm (by nlinarith [sq_nonneg (b - c), sq_nonneg (c - a)]) (sq_nonneg _)
    exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h1)
  have hbc : b = c := by
    have h1 : (b - c) ^ 2 = 0 :=
      le_antisymm (by nlinarith [sq_nonneg (a - b), sq_nonneg (c - a)]) (sq_nonneg _)
    exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h1)
  subst hab hbc
  refine ⟨rfl, rfl, ?_⟩
  nlinarith

theorem three_cells_equality {A : Fin 3 → Set (EuclideanSpace ℝ (Fin n))} (hA : IsPartition A)
    (hF : ∑ i, ‖moment (A i)‖ ^ 2 = 9 / (8 * π)) :
    2 ≤ n ∧ (∀ i, moment (A i) ≠ 0) ∧ ∃ u v : EuclideanSpace ℝ (Fin n),
      ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ ⟪u, v⟫ = 0 ∧
      ∀ i, A i =ᵐ[stdGaussian (EuclideanSpace ℝ (Fin n))]
        propeller u v (Function.Embedding.refl (Fin 3)) i := by
  set z : Fin 3 → EuclideanSpace ℝ (Fin n) := fun i ↦ moment (A i) with hzdef
  have hz : z 0 + z 1 + z 2 = 0 := by
    have := sum_moment hA
    simpa [Fin.sum_univ_three] using this
  have hle : ⟪z 0, z 0⟫ + ⟪z 1, z 1⟫ + ⟪z 2, z 2⟫ ≤
      phi 0 / 2 * (‖z 0 - z 1‖ + ‖z 1 - z 2‖ + ‖z 2 - z 0‖) := by
    have := sum_inner_moment_le hA z
    rw [Fin.sum_univ_three, integral_maxInner_three] at this
    exact this
  simp only [real_inner_self_eq_norm_sq] at hle
  have hF' : ‖z 0‖ ^ 2 + ‖z 1‖ ^ 2 + ‖z 2‖ ^ 2 = 9 / (8 * π) := by
    rw [Fin.sum_univ_three] at hF
    exact hF
  have hdist := sum_dist_sq_three hz
  have hp := phi_pos 0
  have hFp : ‖z 0‖ ^ 2 + ‖z 1‖ ^ 2 + ‖z 2‖ ^ 2 = 9 * phi 0 ^ 2 / 4 := by
    rw [hF', phi_zero_sq]
    ring
  have hn01 := norm_nonneg (z 0 - z 1)
  have hn12 := norm_nonneg (z 1 - z 2)
  have hn20 := norm_nonneg (z 2 - z 0)
  generalize hgen : phi 0 = p at hle hFp hp
  generalize ha : ‖z 0 - z 1‖ = a at hle hdist hn01
  generalize hb : ‖z 1 - z 2‖ = b at hle hdist hn12
  generalize hc : ‖z 2 - z 0‖ = c at hle hdist hn20
  obtain ⟨hab, hbc, hap⟩ := eq_of_sum_le hp hn01 hn12 hn20 hle hdist hFp
  have hb' : ‖z 1 - z 2‖ = a := hb.trans hab.symm
  have hc' : ‖z 2 - z 0‖ = a := hc.trans (hbc.symm.trans hab.symm)
  have hapos : 0 < a := by rw [hap]; linarith
  have hEq : ∑ i, ⟪z i, moment (A i)⟫ =
      ∫ x, maxInner z x ∂stdGaussian (EuclideanSpace ℝ (Fin n)) := by
    refine le_antisymm (sum_inner_moment_le hA z) ?_
    rw [integral_maxInner_three, Fin.sum_univ_three, hgen, ha, hb', hc']
    change p / 2 * (a + a + a) ≤ ⟪z 0, z 0⟫ + ⟪z 1, z 1⟫ + ⟪z 2, z 2⟫
    simp only [real_inner_self_eq_norm_sq]
    rw [hFp, hap]
    exact le_of_eq (by ring)
  have hsub := ae_mem_scoreCell_of_sum_inner_eq hA z hEq
  have hne : ∀ {x y : EuclideanSpace ℝ (Fin n)}, ‖x - y‖ = a → x ≠ y := fun h hxy ↦ by
    rw [hxy, sub_self, norm_zero] at h
    exact hapos.ne h
  have hinj : Function.Injective z := injective_of_three (hne ha) (hne hb') (hne hc')
  have hAV := ae_eq_of_ae_subset hA (isPartition_scoreCell hinj) hsub
  obtain ⟨u, v, hu, hv, huv, hzp⟩ := eq_smul_propellerPoint hapos hz ha hb' hc'
  have hc3 : 0 < a / √3 := div_pos hapos (by positivity)
  have hfun : z = fun j : Fin 3 ↦ (a / √3) • propellerPoint u v j := funext hzp
  refine ⟨two_le_of_orthonormal hu hv huv, fun i h ↦ ?_, u, v, hu, hv, huv, fun i ↦ ?_⟩
  · have h' : z i = 0 := h
    have hni := congrArg norm (hzp i)
    rw [h', norm_zero, norm_smul, norm_propellerPoint hu hv huv, mul_one,
      Real.norm_eq_abs] at hni
    exact (abs_pos.2 hc3.ne').ne hni
  · have hP : propeller u v (Function.Embedding.refl (Fin 3)) i =
        scoreCell (fun j : Fin 3 ↦ propellerPoint u v j) Finset.univ i :=
      propeller_apply_self u v _ i
    have hV : scoreCell z Finset.univ i =
        scoreCell (fun j : Fin 3 ↦ propellerPoint u v j) Finset.univ i := by
      rw [hfun]
      exact scoreCell_smul hc3 _ _
    rw [hP, ← hV]
    exact hAV i

theorem propeller_equality_of_le_three (hk : k ≤ 3)
    {A : Fin k → Set (EuclideanSpace ℝ (Fin n))} (hA : IsPartition A) :
    (∑ i, ‖moment (A i)‖ ^ 2 ≤ 9 / (8 * π)) ∧
      (∑ i, ‖moment (A i)‖ ^ 2 = 9 / (8 * π) →
        2 ≤ n ∧ ∃ (u v : EuclideanSpace ℝ (Fin n)) (σ : Fin 3 ↪ Fin k),
          ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ ⟪u, v⟫ = 0 ∧
          ∀ i, A i =ᵐ[stdGaussian (EuclideanSpace ℝ (Fin n))] propeller u v σ i) := by
  refine ⟨sum_norm_moment_sq_le_of_le_three hk hA, fun hF ↦ ?_⟩
  rcases hk.lt_or_eq with hlt | rfl
  · exfalso
    have hA' := isPartition_extend hA (Fin.castLEEmb hk)
    have hF' : ∑ j, ‖moment (Function.extend (Fin.castLEEmb hk) A (fun _ ↦ ∅) j)‖ ^ 2 =
        9 / (8 * π) :=
      (sum_extend (A := A) (Fin.castLEEmb hk) (fun s ↦ ‖moment s‖ ^ 2)
        norm_moment_empty).trans hF
    obtain ⟨_, hne, _⟩ := three_cells_equality hA' hF'
    apply hne 2
    have h2 : ¬∃ i, Fin.castLEEmb hk i = 2 := by
      rintro ⟨i, hi⟩
      have h := congrArg Fin.val hi
      have hi' := i.isLt
      simp at h
      omega
    rw [Function.extend_apply' _ _ _ h2, moment, Measure.restrict_empty, integral_zero_measure]
  · obtain ⟨hn, _, u, v, hu, hv, huv, h⟩ := three_cells_equality hA hF
    exact ⟨hn, u, v, Function.Embedding.refl _, hu, hv, huv, h⟩

end B0172
