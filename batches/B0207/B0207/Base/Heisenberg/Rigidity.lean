module

public import B0207.Base.Heisenberg.ColumnOperators
public import B0207.Base.Heisenberg.HorizontalTranslate
public import B0207.Base.Operator.Commutator
public import B0207.Base.Operator.ReducingSubspace
public import Mathlib.Analysis.InnerProductSpace.StarOrder

@[expose] public section

namespace B0207

open MeasureTheory Set ComplexConjugate ContinuousLinearMap
open scoped ContDiff ComplexOrder InnerProductSpace

variable {B : Type*} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  {F : ℝ × ℝ × ℝ → StrongDual ℂ B} {u : Fin 2 → B} {κ : ℝ}

theorem norm_vectorFunctional_le_mul (ρ : B →ₚ[ℂ] ℂ) (K : ρ.GNS →L[ℂ] ρ.GNS) :
    ‖vectorFunctional ρ K‖ ≤ ‖gnsCyclicVector ρ‖ * ‖K‖ * ‖toGNS ρ‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun a => ?_
  rw [vectorFunctional_apply]
  calc ‖⟪gnsCyclicVector ρ, K (toGNS ρ a)⟫_ℂ‖ ≤ ‖gnsCyclicVector ρ‖ * ‖K (toGNS ρ a)‖ :=
        norm_inner_le_norm _ _
    _ ≤ ‖gnsCyclicVector ρ‖ * (‖K‖ * (‖toGNS ρ‖ * ‖a‖)) := by
        gcongr
        exact K.le_opNorm_of_le ((toGNS ρ).le_opNorm a)
    _ = ‖gnsCyclicVector ρ‖ * ‖K‖ * ‖toGNS ρ‖ * ‖a‖ := by ring

theorem vectorFunctional_zero (ρ : B →ₚ[ℂ] ℂ) : vectorFunctional ρ 0 = 0 := by
  ext a
  simp [vectorFunctional_apply]

noncomputable def columnAlgebra (hA : ColumnNormAttained F u κ) (hF : Continuous F)
    (hsa : ∀ x b, F x (star b) = conj (F x b)) :
    StarSubalgebra ℂ ((referenceState hA).GNS →L[ℂ] (referenceState hA).GNS) :=
  StarAlgebra.adjoin ℂ {columnRightMul hA hF hsa 0, columnRightMul hA hF hsa 1}

noncomputable def columnCommutator (hA : ColumnNormAttained F u κ) (hF : Continuous F)
    (hsa : ∀ x b, F x (star b) = conj (F x b)) :
    (referenceState hA).GNS →L[ℂ] (referenceState hA).GNS :=
  columnRightMul hA hF hsa 0 * columnRightMul hA hF hsa 1 -
    columnRightMul hA hF hsa 1 * columnRightMul hA hF hsa 0

noncomputable def commutatorProjection (hA : ColumnNormAttained F u κ) (hF : Continuous F)
    (hsa : ∀ x b, F x (star b) = conj (F x b)) :
    (referenceState hA).GNS →L[ℂ] (referenceState hA).GNS :=
  (closedSpanRange (columnAlgebra hA hF hsa) {columnCommutator hA hF hsa}).starProjection

variable (hA : ColumnNormAttained F u κ) (hF : Continuous F)
  (hsa : ∀ x b, F x (star b) = conj (F x b))

theorem isSelfAdjoint_columnRightMul (i : Fin 2) : IsSelfAdjoint (columnRightMul hA hF hsa i) :=
  isSelfAdjoint_gnsRightMul _ _ _

theorem columnRightMul_mem_columnAlgebra (i : Fin 2) :
    columnRightMul hA hF hsa i ∈ columnAlgebra hA hF hsa := by
  refine StarAlgebra.subset_adjoin ℂ _ ?_
  fin_cases i <;> simp

theorem columnCommutator_mem_columnAlgebra :
    columnCommutator hA hF hsa ∈ columnAlgebra hA hF hsa :=
  sub_mem (mul_mem (columnRightMul_mem_columnAlgebra hA hF hsa 0)
    (columnRightMul_mem_columnAlgebra hA hF hsa 1))
    (mul_mem (columnRightMul_mem_columnAlgebra hA hF hsa 1)
      (columnRightMul_mem_columnAlgebra hA hF hsa 0))

theorem star_columnCommutator :
    star (columnCommutator hA hF hsa) =
      columnRightMul hA hF hsa 1 * columnRightMul hA hF hsa 0 -
        columnRightMul hA hF hsa 0 * columnRightMul hA hF hsa 1 := by
  rw [columnCommutator, star_sub, star_mul, star_mul,
    (isSelfAdjoint_columnRightMul hA hF hsa 0).star_eq,
    (isSelfAdjoint_columnRightMul hA hF hsa 1).star_eq]

theorem mem_centralizer_columnAlgebra {T : (referenceState hA).GNS →L[ℂ] (referenceState hA).GNS}
    (h : ∀ i, Commute T (columnRightMul hA hF hsa i))
    (h' : ∀ i, Commute (star T) (columnRightMul hA hF hsa i)) :
    T ∈ Set.centralizer (columnAlgebra hA hF hsa : Set _) := by
  have hle : columnAlgebra hA hF hsa ≤ StarSubalgebra.centralizer ℂ {T} := by
    refine StarAlgebra.adjoin_le fun R hR => ?_
    rw [SetLike.mem_coe, StarSubalgebra.mem_centralizer_iff]
    rintro g rfl
    rcases hR with rfl | rfl
    · exact ⟨(h 0).eq, (h' 0).eq⟩
    · exact ⟨(h 1).eq, (h' 1).eq⟩
  intro m hm
  exact ((StarSubalgebra.mem_centralizer_iff ℂ).1 (hle hm) T rfl).1.symm

theorem columnOperator_mem_centralizer {ψ : ℝ × ℝ × ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) :
    columnOperator hA ψ ∈ Set.centralizer (columnAlgebra hA hF hsa : Set _) := by
  have hs := (isSelfAdjoint_columnOperator hA hF hψ hψc).star_eq
  refine mem_centralizer_columnAlgebra hA hF hsa
    (fun i => commute_columnOperator_columnRightMul hA hF hsa hψ hψc i) fun i => ?_
  rw [hs]
  exact commute_columnOperator_columnRightMul hA hF hsa hψ hψc i

theorem gnsStarAlgHom_mem_centralizer (c : B) :
    (referenceState hA).gnsStarAlgHom c ∈ Set.centralizer (columnAlgebra hA hF hsa : Set _) := by
  refine mem_centralizer_columnAlgebra hA hF hsa (fun i => ?_) fun i => ?_
  · exact (commute_gnsRightMul _ _ _ c).symm
  · rw [← map_star]
    exact (commute_gnsRightMul _ _ _ (star c)).symm

theorem commute_commutatorProjection_columnOperator {ψ : ℝ × ℝ × ℝ → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) :
    Commute (commutatorProjection hA hF hsa) (columnOperator hA ψ) :=
  (commute_starProjection_closedSpanRange_of_mem_centralizer _
    (singleton_subset_iff.2 (columnCommutator_mem_columnAlgebra hA hF hsa))
    (columnOperator_mem_centralizer hA hF hsa hψ hψc)).symm

theorem commute_commutatorProjection_gnsStarAlgHom (c : B) :
    Commute (commutatorProjection hA hF hsa) ((referenceState hA).gnsStarAlgHom c) :=
  (commute_starProjection_closedSpanRange_of_mem_centralizer _
    (singleton_subset_iff.2 (columnCommutator_mem_columnAlgebra hA hF hsa))
    (gnsStarAlgHom_mem_centralizer hA hF hsa c)).symm

theorem commutatorProjection_mul_eq_zero {K : (referenceState hA).GNS →L[ℂ] (referenceState hA).GNS}
    (hK : K ∈ Set.centralizer (columnAlgebra hA hF hsa : Set _))
    (h : columnCommutator hA hF hsa * K = 0) : commutatorProjection hA hF hsa * K = 0 := by
  refine starProjection_mul_eq_zero_of_star_mul _ hK fun c hc => ?_
  rw [mem_singleton_iff.1 hc, star_columnCommutator]
  have e : columnRightMul hA hF hsa 1 * columnRightMul hA hF hsa 0 -
      columnRightMul hA hF hsa 0 * columnRightMul hA hF hsa 1 = -columnCommutator hA hF hsa := by
    rw [columnCommutator, neg_sub]
  rw [e, neg_mul, h, neg_zero]

omit [PartialOrder B] [StarOrderedRing B] in
theorem distributionalDerivative_nilpotent {F : ℝ × ℝ × ℝ → StrongDual ℂ B} (hF : Continuous F)
    {φ : ℝ × ℝ × ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) (v w : ℝ × ℝ) :
    distributionalDerivative w F (leftInvariantField v (leftInvariantField v φ)) =
      (2 : ℝ) • distributionalDerivative v F (leftInvariantField w (leftInvariantField v φ)) -
        distributionalDerivative v F (leftInvariantField v (leftInvariantField w φ)) := by
  have h3 : ContDiff ℝ 3 φ := by
    have h := contDiff_infty.1 hφ 3
    rwa [Nat.cast_ofNat] at h
  have hw := contDiff_leftInvariantField_infty hφ w
  have hv := contDiff_leftInvariantField_infty hφ v
  have ha := contDiff_leftInvariantField_infty hw v
  have hb := contDiff_leftInvariantField_infty hv w
  have hac := hasCompactSupport_leftInvariantField (hasCompactSupport_leftInvariantField hφc w) v
  have hbc := hasCompactSupport_leftInvariantField (hasCompactSupport_leftInvariantField hφc v) w
  have hfun : leftInvariantField v ((-2 : ℝ) • leftInvariantField w (leftInvariantField v φ) +
      leftInvariantField v (leftInvariantField w φ)) =
      fun x => -leftInvariantField w (leftInvariantField v (leftInvariantField v φ)) x := by
    funext x
    have hn := leftInvariantField_nilpotent h3 v w x
    rw [leftInvariantField_add (φ := (-2 : ℝ) • leftInvariantField w (leftInvariantField v φ))
      ((hb.differentiable (by simp)).const_smul (-2 : ℝ)) (ha.differentiable (by simp)),
      leftInvariantField_smul _ (hb.differentiable (by simp))]
    rw [smul_eq_mul] at hn ⊢
    linarith
  have hL := distributionalDerivative_add_right
    (φ := (-2 : ℝ) • leftInvariantField w (leftInvariantField v φ)) v hF
    ((hb.of_le (by exact_mod_cast le_top)).const_smul (-2 : ℝ))
    (hbc.mono (Function.support_const_smul_subset _ _)) (ha.of_le (by exact_mod_cast le_top)) hac
  rw [distributionalDerivative_smul_right v F (-2) (hb.differentiable (by simp))] at hL
  have hR : distributionalDerivative v F ((-2 : ℝ) • leftInvariantField w (leftInvariantField v φ) +
      leftInvariantField v (leftInvariantField w φ)) =
      -distributionalDerivative w F (leftInvariantField v (leftInvariantField v φ)) := by
    rw [distributionalDerivative, hfun, distributionalDerivative]
    simp only [neg_smul, integral_neg, neg_neg]
  rw [hR] at hL
  rw [← neg_neg (distributionalDerivative w F _), hL, neg_add, neg_smul, neg_neg,
    ← sub_eq_add_neg]

theorem commutator_mul_columnOperator_eq_zero (i j : Fin 2) {φ : ℝ × ℝ × ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) :
    (columnRightMul hA hF hsa i * columnRightMul hA hF hsa j -
        columnRightMul hA hF hsa j * columnRightMul hA hF hsa i) *
      columnOperator hA (leftInvariantField (standardBasis i)
        (leftInvariantField (standardBasis i) φ)) = 0 := by
  set X := standardBasis i
  set Y := standardBasis j
  have hX := contDiff_leftInvariantField_infty hφ X
  have hY := contDiff_leftInvariantField_infty hφ Y
  have hXc := hasCompactSupport_leftInvariantField hφc X
  have hYc := hasCompactSupport_leftInvariantField hφc Y
  have ha := contDiff_leftInvariantField_infty hY X
  have hb := contDiff_leftInvariantField_infty hX Y
  have hc := contDiff_leftInvariantField_infty hX X
  have hac := hasCompactSupport_leftInvariantField hYc X
  have hbc := hasCompactSupport_leftInvariantField hXc Y
  have hcc := hasCompactSupport_leftInvariantField hXc X
  set D := (2 : ℂ) • columnOperator hA (leftInvariantField Y (leftInvariantField X φ)) -
    columnOperator hA (leftInvariantField X (leftInvariantField Y φ)) with hD
  have hd := distributionalDerivative_nilpotent hF hφ hφc X Y
  have hπ1 : ∀ c, Commute (columnRightMul hA hF hsa j *
      columnOperator hA (leftInvariantField X (leftInvariantField X φ)))
      ((referenceState hA).gnsStarAlgHom c) := fun c =>
    (commute_gnsRightMul _ _ _ c).mul_left (commute_columnOperator hA hF hc hcc c)
  have hπ2 : ∀ c, Commute (columnRightMul hA hF hsa i * D)
      ((referenceState hA).gnsStarAlgHom c) := fun c =>
    (commute_gnsRightMul _ _ _ c).mul_left
      (((commute_columnOperator hA hF hb hbc c).smul_left (2 : ℂ)).sub_left
        (commute_columnOperator hA hF ha hac c))
  have heq : columnRightMul hA hF hsa j *
      columnOperator hA (leftInvariantField X (leftInvariantField X φ)) =
      columnRightMul hA hF hsa i * D := by
    have h2 : ∀ f : StrongDual ℂ B, (2 : ℂ) • f = (2 : ℝ) • f := fun f => by
      ext x
      simp
    refine eq_of_vectorFunctional_eq hπ1 hπ2 ?_
    rw [vectorFunctional_columnRightMul_mul hA hF hsa hc hcc, hD, mul_sub, mul_smul_comm,
      vectorFunctional_sub, vectorFunctional_smul,
      vectorFunctional_columnRightMul_mul hA hF hsa hb hbc,
      vectorFunctional_columnRightMul_mul hA hF hsa ha hac, h2]
    exact hd
  exact commutator_mul_eq_zero heq (commute_columnOperator_columnRightMul hA hF hsa hc hcc i)
    (((commute_columnOperator_columnRightMul hA hF hsa hb hbc i).smul_left (2 : ℂ)).sub_left
      (commute_columnOperator_columnRightMul hA hF hsa ha hac i))

theorem commutatorProjection_mul_columnOperator_second (i : Fin 2) {φ : ℝ × ℝ × ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) :
    commutatorProjection hA hF hsa * columnOperator hA (leftInvariantField (standardBasis i)
      (leftInvariantField (standardBasis i) φ)) = 0 := by
  have hX := contDiff_leftInvariantField_infty hφ (standardBasis i)
  have hXc := hasCompactSupport_leftInvariantField hφc (standardBasis i)
  refine commutatorProjection_mul_eq_zero hA hF hsa (columnOperator_mem_centralizer hA hF hsa
    (contDiff_leftInvariantField_infty hX _) (hasCompactSupport_leftInvariantField hXc _)) ?_
  fin_cases i
  · exact commutator_mul_columnOperator_eq_zero hA hF hsa 0 1 hφ hφc
  · have h := commutator_mul_columnOperator_eq_zero hA hF hsa 1 0 hφ hφc
    have e : columnCommutator hA hF hsa = -(columnRightMul hA hF hsa 1 *
        columnRightMul hA hF hsa 0 - columnRightMul hA hF hsa 0 * columnRightMul hA hF hsa 1) := by
      rw [columnCommutator, neg_sub]
    rw [e, neg_mul]
    simp only [Fin.mk_one, Fin.isValue] at h ⊢
    rw [h, neg_zero]

theorem norm_vectorFunctional_commutatorProjection_mul_le {ψ : ℝ × ℝ × ℝ → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) (hψ0 : ∀ x, 0 ≤ ψ x) :
    ‖vectorFunctional (referenceState hA)
      (commutatorProjection hA hF hsa * columnOperator hA ψ)‖ ≤ κ * ∫ x, ψ x := by
  set Q := commutatorProjection hA hF hsa
  set S := columnOperator hA ψ
  have hQ : IsStarProjection Q := isStarProjection_starProjection
  have hSQ : S * Q = Q * S := (commute_commutatorProjection_columnOperator hA hF hsa hψ hψc).eq.symm
  have hQQ : Q * Q = Q := hQ.isIdempotentElem.eq
  have hS0 : 0 ≤ S := columnOperator_nonneg hA hF hψ hψc hψ0
  have e1 : Q * S = star Q * S * Q := by
    rw [hQ.isSelfAdjoint.star_eq, mul_assoc Q S Q, hSQ, ← mul_assoc, hQQ]
  have e2 : S - Q * S = star (1 - Q) * S * (1 - Q) := by
    calc S - Q * S = S - S * Q - Q * S + Q * (S * Q) := by rw [hSQ, ← mul_assoc, hQQ]; abel
      _ = (1 - Q) * S * (1 - Q) := by noncomm_ring
      _ = star (1 - Q) * S * (1 - Q) := by rw [star_sub, star_one, hQ.isSelfAdjoint.star_eq]
  have h0 : 0 ≤ Q * S := by
    rw [e1]
    exact star_left_conjugate_nonneg hS0 Q
  have hle : Q * S ≤ S := by
    rw [← sub_nonneg, e2]
    exact star_left_conjugate_nonneg hS0 _
  have hneg : -S ≤ Q * S := (neg_nonpos.2 hS0).trans h0
  have hK : ∀ c, Commute (Q * S) ((referenceState hA).gnsStarAlgHom c) := fun c =>
    (commute_commutatorProjection_gnsStarAlgHom hA hF hsa c).mul_left
      (commute_columnOperator hA hF hψ hψc c)
  have hb := norm_vectorFunctional_le hK (commute_columnOperator hA hF hψ hψc) hneg hle
  have hv : ⟪gnsCyclicVector (referenceState hA), S (gnsCyclicVector (referenceState hA))⟫_ℂ =
      ((κ * ∫ x, ψ x : ℝ) : ℂ) := by
    have h1 : ⟪gnsCyclicVector (referenceState hA), S (gnsCyclicVector (referenceState hA))⟫_ℂ =
        vectorFunctional (referenceState hA) S 1 := rfl
    rw [h1, vectorFunctional_columnOperator hA hF hψ hψc]
    exact hA.apply_one_of_nonneg hψ hψc hψ0
  rw [hv, Complex.ofReal_re] at hb
  exact hb

omit [PartialOrder B] [StarOrderedRing B] in
theorem smul_zero_strongDual (c : ℝ) : c • (0 : StrongDual ℂ B) = 0 := by
  ext x
  simp

omit [PartialOrder B] [StarOrderedRing B] in
theorem coe_smul_strongDual (c : ℝ) (f : StrongDual ℂ B) : (c : ℂ) • f = c • f := by
  ext x
  simp

theorem eq_zero_of_norm_add_smul_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {w z : E} {C : ℝ} (h : ∀ t : ℝ, ‖w + t • z‖ ≤ C) : z = 0 := by
  by_contra hne
  have ha : 0 < ‖z‖ := norm_pos_iff.2 hne
  have hw : ‖w‖ ≤ C := by simpa using h 0
  set t := (C + ‖w‖ + 1) / ‖z‖
  have ht : 0 ≤ t := div_nonneg (by linarith [norm_nonneg w]) ha.le
  have htz : ‖t • z‖ = C + ‖w‖ + 1 := by
    rw [norm_smul, Real.norm_of_nonneg ht, div_mul_cancel₀ _ ha.ne']
  have h3 := norm_sub_le (w + t • z) w
  rw [add_sub_cancel_left, htz] at h3
  linarith [h t]

noncomputable def commutatorFunctional (ψ : ℝ × ℝ × ℝ → ℝ) : StrongDual ℂ B :=
  vectorFunctional (referenceState hA) (commutatorProjection hA hF hsa * columnOperator hA ψ)

theorem commutatorFunctional_smul_add (c : ℝ) (φ ψ : ℝ × ℝ × ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hφc : HasCompactSupport φ) (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) :
    commutatorFunctional hA hF hsa (c • φ + ψ) =
      c • commutatorFunctional hA hF hsa φ + commutatorFunctional hA hF hsa ψ := by
  rw [commutatorFunctional, columnOperator_smul_add hA hF hφ hφc hψ hψc, mul_add, mul_smul_comm,
    vectorFunctional_add, vectorFunctional_smul, coe_smul_strongDual]
  rfl

theorem exists_local_bound_commutatorFunctional {K : Set (ℝ × ℝ × ℝ)} (hK : IsCompact K) :
    ∃ C, ∀ ψ : ℝ × ℝ × ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → ∀ M,
      (∀ x, x ∉ K → ψ x = 0) → (∀ x, |ψ x| ≤ M) → ‖commutatorFunctional hA hF hsa ψ‖ ≤ C * M := by
  obtain ⟨C, hC⟩ := exists_local_bound_columnOperator hA hF hK
  refine ⟨‖gnsCyclicVector (referenceState hA)‖ * C * ‖toGNS (referenceState hA)‖,
    fun ψ h1 h2 M h3 h4 => ?_⟩
  have hQ : ‖commutatorProjection hA hF hsa‖ ≤ 1 :=
    Submodule.starProjection_norm_le _
  have hS := hC ψ h1 h2 M h3 h4
  calc ‖commutatorFunctional hA hF hsa ψ‖ ≤ ‖gnsCyclicVector (referenceState hA)‖ *
        ‖commutatorProjection hA hF hsa * columnOperator hA ψ‖ * ‖toGNS (referenceState hA)‖ :=
        norm_vectorFunctional_le_mul _ _
    _ ≤ ‖gnsCyclicVector (referenceState hA)‖ * (C * M) * ‖toGNS (referenceState hA)‖ := by
        gcongr
        exact (ContinuousLinearMap.opNorm_comp_le (commutatorProjection hA hF hsa)
          (columnOperator hA ψ)).trans ((mul_le_of_le_one_left (norm_nonneg _) hQ).trans hS)
    _ = ‖gnsCyclicVector (referenceState hA)‖ * C * ‖toGNS (referenceState hA)‖ * M := by ring

theorem commutatorFunctional_leftInvariantField_of_nonneg (i : Fin 2) {φ : ℝ × ℝ × ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) (hφ0 : ∀ x, 0 ≤ φ x) :
    commutatorFunctional hA hF hsa (leftInvariantField (standardBasis i) φ) = 0 := by
  have h2 : ∀ ψ : ℝ × ℝ × ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      commutatorFunctional hA hF hsa (leftInvariantField (standardBasis i)
        (leftInvariantField (standardBasis i) ψ)) = 0 := fun ψ h1 h2 => by
    rw [commutatorFunctional, commutatorProjection_mul_columnOperator_second hA hF hsa i h1 h2,
      vectorFunctional_zero]
  have key := map_horizontalTranslate_eq_add (commutatorFunctional hA hF hsa)
    (commutatorFunctional_smul_add hA hF hsa)
    (fun K hK => exists_local_bound_commutatorFunctional hA hF hsa hK) (standardBasis i) h2 hφ hφc
  have hbound : ∀ t : ℝ, ‖commutatorFunctional hA hF hsa φ +
      t • commutatorFunctional hA hF hsa (leftInvariantField (standardBasis i) φ)‖ ≤
        κ * ∫ x, φ x := fun t => by
    rw [← key t]
    have h := norm_vectorFunctional_commutatorProjection_mul_le hA hF hsa
      (contDiff_comp_realHeisenbergMul_right hφ (horizontalPoint (t • standardBasis i)))
      (hasCompactSupport_comp_realHeisenbergMul_right hφc _) (fun x => hφ0 _)
    rwa [integral_realHeisenbergMul_right (horizontalPoint (t • standardBasis i)) φ] at h
  exact eq_zero_of_norm_add_smul_le hbound

theorem commutatorFunctional_leftInvariantField (i : Fin 2) {φ : ℝ × ℝ × ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) :
    commutatorFunctional hA hF hsa (leftInvariantField (standardBasis i) φ) = 0 := by
  obtain ⟨χ, M, hχ, hχc, hχ0, -, hpos⟩ := ColumnNormAttained.exists_nonneg_decomposition hφ hφc
  have hs : ContDiff ℝ ∞ (M • χ + φ) := (hχ.const_smul M).add hφ
  have hsc : HasCompactSupport (M • χ + φ) :=
    (hχc.mono (Function.support_const_smul_subset M χ)).add hφc
  have h1 := commutatorFunctional_leftInvariantField_of_nonneg hA hF hsa i hs hsc hpos
  have h2 := commutatorFunctional_leftInvariantField_of_nonneg hA hF hsa i hχ hχc hχ0
  have hfun : leftInvariantField (standardBasis i) (M • χ + φ) =
      M • leftInvariantField (standardBasis i) χ + leftInvariantField (standardBasis i) φ := by
    funext x
    rw [leftInvariantField_add (φ := M • χ) ((hχ.differentiable (by simp)).const_smul M)
      (hφ.differentiable (by simp)), leftInvariantField_smul _ (hχ.differentiable (by simp))]
    rfl
  rw [hfun, commutatorFunctional_smul_add hA hF hsa _ _ _
    (contDiff_leftInvariantField_infty hχ _) (hasCompactSupport_leftInvariantField hχc _)
    (contDiff_leftInvariantField_infty hφ _) (hasCompactSupport_leftInvariantField hφc _), h2,
    smul_zero_strongDual, zero_add] at h1
  exact h1

theorem commute_commutatorProjection_mul_columnOperator {ψ : ℝ × ℝ × ℝ → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) (c : B) :
    Commute (commutatorProjection hA hF hsa * columnOperator hA ψ)
      ((referenceState hA).gnsStarAlgHom c) :=
  (commute_commutatorProjection_gnsStarAlgHom hA hF hsa c).mul_left
    (commute_columnOperator hA hF hψ hψc c)

theorem commutatorProjection_mul_columnOperator_translate (i : Fin 2) {φ : ℝ × ℝ × ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) (t : ℝ) :
    commutatorProjection hA hF hsa *
        columnOperator hA
          (fun y => φ (realHeisenbergMul y (horizontalPoint (t • standardBasis i)))) =
      commutatorProjection hA hF hsa * columnOperator hA φ := by
  have h2 : ∀ ψ : ℝ × ℝ × ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      commutatorFunctional hA hF hsa (leftInvariantField (standardBasis i)
        (leftInvariantField (standardBasis i) ψ)) = 0 := fun ψ h1 h2 => by
    rw [commutatorFunctional, commutatorProjection_mul_columnOperator_second hA hF hsa i h1 h2,
      vectorFunctional_zero]
  have key := map_horizontalTranslate_eq_add (commutatorFunctional hA hF hsa)
    (commutatorFunctional_smul_add hA hF hsa)
    (fun K hK => exists_local_bound_commutatorFunctional hA hF hsa hK) (standardBasis i) h2 hφ hφc
    t
  rw [commutatorFunctional_leftInvariantField hA hF hsa i hφ hφc, smul_zero, add_zero] at key
  exact eq_of_vectorFunctional_eq
    (commute_commutatorProjection_mul_columnOperator hA hF hsa
      (contDiff_comp_realHeisenbergMul_right hφ _)
      (hasCompactSupport_comp_realHeisenbergMul_right hφc _))
    (commute_commutatorProjection_mul_columnOperator hA hF hsa hφ hφc) key

theorem commutatorProjection_mul_columnOperator_mul_invariant {g h : ℝ × ℝ × ℝ}
    (hg : ∀ ψ : ℝ × ℝ × ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      commutatorProjection hA hF hsa * columnOperator hA (fun y => ψ (realHeisenbergMul y g)) =
        commutatorProjection hA hF hsa * columnOperator hA ψ)
    (hh : ∀ ψ : ℝ × ℝ × ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      commutatorProjection hA hF hsa * columnOperator hA (fun y => ψ (realHeisenbergMul y h)) =
        commutatorProjection hA hF hsa * columnOperator hA ψ)
    (ψ : ℝ × ℝ × ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) :
    commutatorProjection hA hF hsa *
        columnOperator hA (fun y => ψ (realHeisenbergMul y (realHeisenbergMul g h))) =
      commutatorProjection hA hF hsa * columnOperator hA ψ := by
  have e : (fun y => ψ (realHeisenbergMul y (realHeisenbergMul g h))) =
      fun y => (fun z => ψ (realHeisenbergMul z h)) (realHeisenbergMul y g) := by
    funext y
    show ψ (realHeisenbergMul y (realHeisenbergMul g h)) =
      ψ (realHeisenbergMul (realHeisenbergMul y g) h)
    rw [realHeisenbergMul_assoc]
  rw [e, hg _ (contDiff_comp_realHeisenbergMul_right hψ h)
    (hasCompactSupport_comp_realHeisenbergMul_right hψc h), hh ψ hψ hψc]

theorem realHeisenbergMul_axes (g : ℝ × ℝ × ℝ) :
    realHeisenbergMul (horizontalPoint (g.1 • standardBasis 0))
      (realHeisenbergMul (horizontalPoint (g.2.1 • standardBasis 1))
        (realHeisenbergMul (horizontalPoint ((1 : ℝ) • standardBasis 0))
          (realHeisenbergMul (horizontalPoint ((g.2.2 - g.1 * g.2.1 / 2) • standardBasis 1))
            (realHeisenbergMul (horizontalPoint ((-1 : ℝ) • standardBasis 0))
              (horizontalPoint (-(g.2.2 - g.1 * g.2.1 / 2) • standardBasis 1)))))) = g := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
    simp [realHeisenbergMul, horizontalPoint, standardBasis]

theorem commutatorProjection_mul_columnOperator_comp (g : ℝ × ℝ × ℝ) {ψ : ℝ × ℝ × ℝ → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) :
    commutatorProjection hA hF hsa * columnOperator hA (fun y => ψ (realHeisenbergMul y g)) =
      commutatorProjection hA hF hsa * columnOperator hA ψ := by
  have hax : ∀ (i : Fin 2) (t : ℝ) (φ : ℝ × ℝ × ℝ → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
      commutatorProjection hA hF hsa *
          columnOperator hA
            (fun y => φ (realHeisenbergMul y (horizontalPoint (t • standardBasis i)))) =
        commutatorProjection hA hF hsa * columnOperator hA φ :=
    fun i t φ h1 h2 => commutatorProjection_mul_columnOperator_translate hA hF hsa i h1 h2 t
  have hmul := fun {g h : ℝ × ℝ × ℝ} hg hh =>
    commutatorProjection_mul_columnOperator_mul_invariant hA hF hsa (g := g) (h := h) hg hh
  rw [← realHeisenbergMul_axes g]
  exact hmul (hax 0 _) (hmul (hax 1 _) (hmul (hax 0 _) (hmul (hax 1 _) (hmul (hax 0 _)
    (hax 1 _))))) ψ hψ hψc

end B0207
