module

public import B0182.ShiftSystem.Ergodic
public import B0182.ShiftSystem.Approximation
public import B0182.HostKra.Order
public import B0057.Failure

@[expose] public section

namespace B0182

open MeasureTheory Finset B0057 Filter Topology
open scoped BigOperators Classical ENNReal ComplexConjugate

attribute [local instance] shiftAction

variable {p q a b k : ℕ} [hp : Fact p.Prime] [NeZero q] [TopologicalSpace (ResidueTriple p)]
  [DiscreteTopology (ResidueTriple p)] [MeasurableSpace (ResidueTriple p)]
  [BorelSpace (ResidueTriple p)] [SecondCountableTopology (ResidueTriple p)]

noncomputable def phaseSeq (V : (ℕ →₀ ZMod q) → ResidueTriple p) : (ℕ →₀ ZMod q) → ℂ :=
  fun γ => (AddCircle.toCircle (phase p (V γ)) : ℂ)

omit [NeZero q] [TopologicalSpace (ResidueTriple p)] [DiscreteTopology (ResidueTriple p)]
  [BorelSpace (ResidueTriple p)] [SecondCountableTopology (ResidueTriple p)] in
theorem measurable_phaseSeq [MeasurableSingletonClass (ResidueTriple p)] :
    Measurable (phaseSeq (p := p) (q := q)) :=
  measurable_pi_iff.2 fun γ => (measurable_of_finite fun v : ResidueTriple p =>
    (AddCircle.toCircle (phase p v) : ℂ)).comp (measurable_pi_apply γ)

omit hp [NeZero q] [TopologicalSpace (ResidueTriple p)] [DiscreteTopology (ResidueTriple p)]
  [MeasurableSpace (ResidueTriple p)] [BorelSpace (ResidueTriple p)]
  [SecondCountableTopology (ResidueTriple p)] in
theorem phaseSeq_shift (γ : ℕ →₀ ZMod q) (V : (ℕ →₀ ZMod q) → ResidueTriple p) :
    phaseSeq (γ +ᵥ V) = γ +ᵥ phaseSeq V := rfl

omit hp [NeZero q] [TopologicalSpace (ResidueTriple p)] [DiscreteTopology (ResidueTriple p)]
  [MeasurableSpace (ResidueTriple p)] [BorelSpace (ResidueTriple p)]
  [SecondCountableTopology (ResidueTriple p)] in
theorem restrictionMap_phaseSeq (M : ℕ) (γ : ℕ →₀ ZMod q) (V : (ℕ →₀ ZMod q) → ResidueTriple p) :
    restrictionMap q ℂ M (phaseSeq (γ +ᵥ V)) =
      fun t => (AddCircle.toCircle (phase p (V (coordinateEmbedding q M t + γ))) : ℂ) := rfl

omit hp [TopologicalSpace (ResidueTriple p)] [DiscreteTopology (ResidueTriple p)]
  [BorelSpace (ResidueTriple p)] [SecondCountableTopology (ResidueTriple p)] in
theorem ae_isNonclassicalPoly_shift {μ : Measure ((ℕ →₀ ZMod q) → ResidueTriple p)}
    [VAddInvariantMeasure (ℕ →₀ ZMod q) ((ℕ →₀ ZMod q) → ResidueTriple p) μ]
    {P : ((ℕ →₀ ZMod q) → ResidueTriple p) → UnitAddCircle}
    (hP : ∀ γ : Fin (k + 1) → (ℕ →₀ ZMod q), ∀ᵐ V ∂μ,
      ∑ S : Finset (Fin (k + 1)), ((-1 : ℤ) ^ (k + 1 - S.card)) • P ((∑ i ∈ S, γ i) +ᵥ V) = 0) :
    ∀ᵐ V ∂μ, ∀ n, Statements.IsNonclassicalPoly k
      (fun x : Fin n → ZMod q => P (coordinateEmbedding q n x +ᵥ V)) := by
  have : MeasurableConstVAdd (ℕ →₀ ZMod q) ((ℕ →₀ ZMod q) → ResidueTriple p) :=
    measurableConstVAdd_shift
  refine ae_all_iff.2 fun n => ?_
  simp only [Statements.IsNonclassicalPoly]
  refine ae_all_iff.2 fun h' => ae_all_iff.2 fun x => ?_
  have := (measurePreserving_vadd (coordinateEmbedding q n x) μ).quasiMeasurePreserving.ae
    (hP fun i => coordinateEmbedding q n (h' i))
  filter_upwards [this] with V hV
  unfold Statements.cubeDiff
  refine Eq.trans (Finset.sum_congr rfl fun S _ => ?_) hV
  beta_reduce
  rw [map_add, map_sum, add_comm (coordinateEmbedding q n x), add_vadd]

variable (A : AdmissibleFamily p q a b k)

noncomputable def patternError (M n : ℕ) (V : (ℕ →₀ ZMod q) → ResidueTriple p) : ℝ :=
  ∑ π : Finset (Fin (k + 1)) → (Fin M → ZMod q) → ResidueTriple p,
    |patternDeviation A.family M n (k + 1) π V|

variable {A}

omit [TopologicalSpace (ResidueTriple p)] [DiscreteTopology (ResidueTriple p)]
  [BorelSpace (ResidueTriple p)] [SecondCountableTopology (ResidueTriple p)] in
theorem measurable_patternError [MeasurableSingletonClass (ResidueTriple p)] (M n : ℕ) :
    Measurable (patternError A M n) :=
  Finset.measurable_sum _ fun π _ => continuous_abs.measurable.comp (measurable_patternDeviation π)

omit [TopologicalSpace (ResidueTriple p)] [DiscreteTopology (ResidueTriple p)]
  [MeasurableSpace (ResidueTriple p)] [BorelSpace (ResidueTriple p)]
  [SecondCountableTopology (ResidueTriple p)] in
theorem patternError_nonneg (M n : ℕ) (V : (ℕ →₀ ZMod q) → ResidueTriple p) :
    0 ≤ patternError A M n V :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

omit [TopologicalSpace (ResidueTriple p)] [DiscreteTopology (ResidueTriple p)]
  [MeasurableSpace (ResidueTriple p)] [BorelSpace (ResidueTriple p)]
  [SecondCountableTopology (ResidueTriple p)] in
theorem patternError_le (M n : ℕ) (V : (ℕ →₀ ZMod q) → ResidueTriple p) :
    patternError A M n V ≤
      Fintype.card (Finset (Fin (k + 1)) → (Fin M → ZMod q) → ResidueTriple p) := by
  unfold patternError
  calc _ ≤ ∑ _π : Finset (Fin (k + 1)) → (Fin M → ZMod q) → ResidueTriple p, (1 : ℝ) :=
        Finset.sum_le_sum fun π _ => abs_patternDeviation_le π V
    _ = _ := by simp

omit [TopologicalSpace (ResidueTriple p)] [DiscreteTopology (ResidueTriple p)]
  [MeasurableSpace (ResidueTriple p)] [BorelSpace (ResidueTriple p)]
  [SecondCountableTopology (ResidueTriple p)] in
theorem finite_inequality (hk : 1 ≤ k) (ha : 1 ≤ a) (hb : 1 ≤ b) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : CubeCorrelationBound p k a b C) {M n : ℕ} (hMn : M ≤ n)
    {V : (ℕ →₀ ZMod q) → ResidueTriple p} (hV : V ∈ subshift A.family)
    {P : ((ℕ →₀ ZMod q) → ResidueTriple p) → UnitAddCircle}
    (hP : Statements.IsNonclassicalPoly k
      (fun x : Fin n → ZMod q => P (coordinateEmbedding q n x +ᵥ V)))
    {h : ((ℕ →₀ ZMod q) → ℂ) → ℂ} {F : ((Fin M → ZMod q) → ℂ) → ℂ}
    (hF : ∀ x, h x = F (restrictionMap q ℂ M x)) :
    ‖𝔼 x : Fin n → ZMod q, (AddCircle.toCircle (phase p (V (coordinateEmbedding q n x))) : ℂ) *
        conj (AddCircle.toCircle (P (coordinateEmbedding q n x +ᵥ V)) : ℂ)‖ -
        patternError A M n V * (1 + 2 * C) ≤
      (2 + C * 2 ^ (k + 2)) * 𝔼 x : Fin n → ZMod q,
        ‖(AddCircle.toCircle (P (coordinateEmbedding q n x +ᵥ V)) : ℂ) -
          h (phaseSeq (coordinateEmbedding q n x +ᵥ V))‖ := by
  have hD : ∑ π : Finset (Fin (k + 1)) → (Fin M → ZMod q) → ResidueTriple p,
      |AffineInvariantFamily.patternLaw (basisFamily q M n)
          ((⟨restrictionHom q _ n V, hV n⟩ : A.family.carrier n) :
            (Fin n → ZMod q) → ResidueTriple p) π -
        A.family.cubeLaw (AffineInvariantFamily.restriction (basisFamily q M n)
          ((⟨restrictionHom q _ n V, hV n⟩ : A.family.carrier n) :
            (Fin n → ZMod q) → ResidueTriple p) 0) π| ≤ patternError A M n V := by
    refine le_of_eq (Finset.sum_congr rfl fun π _ => ?_)
    simp only [patternDeviation, restriction_basisFamily hMn]
  have key := A.norm_expect_sub_le_mul_expect_norm hk ha hb hC0 hC
    ⟨restrictionHom q _ n V, hV n⟩ (basisFamily q M n) hD
    (fun x => P (coordinateEmbedding q n x +ᵥ V)) hP F
  refine key.trans (le_of_eq ?_)
  congr 1
  refine Finset.expect_congr rfl fun x _ => ?_
  rw [hF, restrictionMap_phaseSeq]
  congr 3
  funext t
  simp only [restrictionHom_apply]
  rw [← AffineInvariantFamily.combination_apply, map_add, coordinateEmbedding_combination hMn,
    add_comm]

set_option maxHeartbeats 1000000 in
theorem not_isAbramov_map_phaseSeq (hk : 1 ≤ k) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hab : k + 1 ≤ p * a + b) (hba : k + 1 ≤ a + p * b) {ω : (ℕ →₀ ZMod q) → ResidueTriple p}
    (hω : ω ∈ subshift A.family)
    (hgood : ∀ᵐ V ∂cosetMeasure A.family ω, V ∈ subshift A.family ∧
      ∀ (M : ℕ) (π : Finset (Fin (k + 1)) → (Fin M → ZMod q) → ResidueTriple p),
        Tendsto (fun n => patternDeviation A.family M n (k + 1) π V) atTop (𝓝 0)) :
    ¬ Statements.IsAbramov (ℕ →₀ ZMod q)
      (Measure.map (phaseSeq (p := p) (q := q)) (cosetMeasure A.family ω)) k := by
  intro hAb
  set m := cosetMeasure A.family ω with hm
  set μX := Measure.map (phaseSeq (p := p) (q := q)) m with hμX
  have hinv : VAddInvariantMeasure (ℕ →₀ ZMod q) ((ℕ →₀ ZMod q) → ResidueTriple p) m :=
    vaddInvariantMeasure_cosetMeasure hω
  have hmc : MeasurableConstVAdd (ℕ →₀ ZMod q) ((ℕ →₀ ZMod q) → ResidueTriple p) :=
    measurableConstVAdd_shift
  have hmp : MeasurePreserving (phaseSeq (p := p) (q := q)) m μX := ⟨measurable_phaseSeq, rfl⟩
  obtain ⟨C, hC0, hC⟩ := exists_cubeCorrelationBound p k a b hk ha hb hab hba
  set K : ℝ := 2 + C * 2 ^ (k + 2) with hK
  have hKpos : 0 < K := by positivity
  set g : ((ℕ →₀ ZMod q) → ℂ) → ℂ := fun x => if ‖x 0‖ ≤ 1 then x 0 else 0 with hg
  have hgm : Measurable g := Measurable.ite
    (measurableSet_le (measurable_pi_apply 0).norm measurable_const) (measurable_pi_apply 0)
    measurable_const
  have hgb : ∀ x, ‖g x‖ ≤ 1 := by
    intro x
    simp only [hg]
    split_ifs with h
    · exact h
    · simp
  have hgt : ∀ V, g (phaseSeq V) = (AddCircle.toCircle (phase p (V 0)) : ℂ) := by
    intro V
    simp only [hg, phaseSeq, norm_toCircle, le_refl, ↓reduceIte]
  obtain ⟨P, hP, hP0⟩ : ∃ P : ((ℕ →₀ ZMod q) → ℂ) → UnitAddCircle,
      Statements.IsPolynomial (ℕ →₀ ZMod q) μX k P ∧
        ∫ x, g x * conj (AddCircle.toCircle (P x) : ℂ) ∂μX ≠ 0 := by
    by_contra! hcon
    have h1 := ae_eq_zero_of_isAbramov hAb hgm hgb hcon
    have h2 : ∀ᵐ V ∂m, g (phaseSeq V) = 0 := hmp.quasiMeasurePreserving.ae h1
    obtain ⟨V, hV⟩ := h2.exists
    rw [hgt] at hV
    have := norm_toCircle (phase p (V 0))
    rw [hV, norm_zero] at this
    exact zero_ne_one this
  set γ₀ := ‖∫ x, g x * conj (AddCircle.toCircle (P x) : ℂ) ∂μX‖ with hγ₀
  have hγ₀pos : 0 < γ₀ := norm_pos_iff.2 hP0
  obtain ⟨M, h, hhm, hhi, ⟨F, hF⟩, happrox⟩ := exists_restrictionMap_approx (μ := μX)
    (u := fun x => (AddCircle.toCircle (P x) : ℂ)) (measurable_toCircle_comp hP.1)
    (fun x => (norm_toCircle _).le) (η := γ₀ / (4 * K)) (by positivity)
  have hP'poly : ∀ γ : Fin (k + 1) → (ℕ →₀ ZMod q), ∀ᵐ V ∂m,
      ∑ S : Finset (Fin (k + 1)), ((-1 : ℤ) ^ (k + 1 - S.card)) •
        P (phaseSeq ((∑ i ∈ S, γ i) +ᵥ V)) = 0 := fun γ =>
    hmp.quasiMeasurePreserving.ae (hP.2 γ)
  have hfin := ae_isNonclassicalPoly_shift (μ := m) (P := fun V => P (phaseSeq V)) hP'poly
  have hPm : Measurable fun V : (ℕ →₀ ZMod q) → ResidueTriple p => P (phaseSeq V) :=
    hP.1.comp measurable_phaseSeq
  have hphase : ∀ δ : ℕ →₀ ZMod q, Measurable fun V : (ℕ →₀ ZMod q) → ResidueTriple p =>
      (AddCircle.toCircle (phase p (V δ)) : ℂ) := fun δ =>
    measurable_toCircle_comp ((measurable_of_finite (phase p)).comp (measurable_pi_apply δ))
  set aF : ℕ → ((ℕ →₀ ZMod q) → ResidueTriple p) → ℂ := fun n V =>
    𝔼 x : Fin n → ZMod q, (AddCircle.toCircle (phase p (V (coordinateEmbedding q n x))) : ℂ) *
      conj (AddCircle.toCircle (P (phaseSeq (coordinateEmbedding q n x +ᵥ V))) : ℂ) with haF
  set rF : ℕ → ((ℕ →₀ ZMod q) → ResidueTriple p) → ℝ := fun n V =>
    𝔼 x : Fin n → ZMod q,
      ‖(AddCircle.toCircle (P (phaseSeq (coordinateEmbedding q n x +ᵥ V))) : ℂ) -
        h (phaseSeq (coordinateEmbedding q n x +ᵥ V))‖ with hrF
  have hterm : ∀ (n : ℕ) (x : Fin n → ZMod q), Measurable fun V : (ℕ →₀ ZMod q) → ResidueTriple p =>
      (AddCircle.toCircle (phase p (V (coordinateEmbedding q n x))) : ℂ) *
        conj (AddCircle.toCircle (P (phaseSeq (coordinateEmbedding q n x +ᵥ V))) : ℂ) :=
    fun n x => (hphase _).mul (Complex.continuous_conj.measurable.comp
      (measurable_toCircle_comp (hPm.comp (measurable_shift _))))
  have hterm_b : ∀ (n : ℕ) (x : Fin n → ZMod q) (V : (ℕ →₀ ZMod q) → ResidueTriple p),
      ‖(AddCircle.toCircle (phase p (V (coordinateEmbedding q n x))) : ℂ) *
        conj (AddCircle.toCircle (P (phaseSeq (coordinateEmbedding q n x +ᵥ V))) : ℂ)‖ ≤ 1 := by
    intro n x V
    rw [norm_mul, Complex.norm_conj, norm_toCircle, norm_toCircle, mul_one]
  have hrterm : ∀ (n : ℕ) (x : Fin n → ZMod q),
      Measurable fun V : (ℕ →₀ ZMod q) → ResidueTriple p =>
        ‖(AddCircle.toCircle (P (phaseSeq (coordinateEmbedding q n x +ᵥ V))) : ℂ) -
          h (phaseSeq (coordinateEmbedding q n x +ᵥ V))‖ := fun n x =>
    ((measurable_toCircle_comp (hPm.comp (measurable_shift _))).sub
      (hhm.comp (measurable_phaseSeq.comp (measurable_shift _)))).norm
  have hcorr : ∀ n, ∫ V, aF n V ∂m = ∫ x, g x * conj (AddCircle.toCircle (P x) : ℂ) ∂μX := by
    intro n
    simp only [haF]
    rw [integral_expect univ _ fun x _ => integrable_of_bound (hterm n x) (hterm_b n x)]
    have hx : ∀ x : Fin n → ZMod q, ∫ V,
        (AddCircle.toCircle (phase p (V (coordinateEmbedding q n x))) : ℂ) *
          conj (AddCircle.toCircle (P (phaseSeq (coordinateEmbedding q n x +ᵥ V))) : ℂ) ∂m =
        ∫ x, g x * conj (AddCircle.toCircle (P x) : ℂ) ∂μX := by
      intro x
      have e := integral_vadd_eq_self (μ := m)
        (fun V => g (phaseSeq V) * conj (AddCircle.toCircle (P (phaseSeq V)) : ℂ))
        (g := coordinateEmbedding q n x)
      have e' : ∀ V : (ℕ →₀ ZMod q) → ResidueTriple p,
          g (phaseSeq (coordinateEmbedding q n x +ᵥ V)) =
            (AddCircle.toCircle (phase p (V (coordinateEmbedding q n x))) : ℂ) := by
        intro V
        rw [hgt, shift_apply, zero_add]
      simp only [e'] at e
      rw [e, hμX, integral_map (f := fun x => g x * conj (AddCircle.toCircle (P x) : ℂ))
        hmp.measurable.aemeasurable
        (hgm.mul (Complex.continuous_conj.measurable.comp
          (measurable_toCircle_comp hP.1))).aestronglyMeasurable]
    simp_rw [hx]
    exact expect_const univ_nonempty _
  have hdiffX : Integrable (fun x => ‖(AddCircle.toCircle (P x) : ℂ) - h x‖) μX :=
    ((integrable_of_bound (measurable_toCircle_comp hP.1) fun x => (norm_toCircle _).le).sub
      hhi).norm
  have hdiffY : Integrable (fun V => ‖(AddCircle.toCircle (P (phaseSeq V)) : ℂ) -
      h (phaseSeq V)‖) m :=
    (integrable_map_measure hdiffX.aestronglyMeasurable hmp.measurable.aemeasurable).1 hdiffX
  have hdiffσ : ∀ γ : ℕ →₀ ZMod q, Integrable (fun V =>
      ‖(AddCircle.toCircle (P (phaseSeq (γ +ᵥ V))) : ℂ) - h (phaseSeq (γ +ᵥ V))‖) m := fun γ =>
    (measurePreserving_vadd γ m).integrable_comp_of_integrable hdiffY
  have hrint : ∀ n, Integrable (rF n) m := fun n =>
    integrable_expect univ _ fun x _ => hdiffσ _
  have happ' : ∀ n, ∫ V, rF n V ∂m < γ₀ / (4 * K) := by
    intro n
    simp only [hrF]
    rw [integral_expect univ _ fun x _ => hdiffσ _]
    have hx : ∀ x : Fin n → ZMod q, ∫ V,
        ‖(AddCircle.toCircle (P (phaseSeq (coordinateEmbedding q n x +ᵥ V))) : ℂ) -
          h (phaseSeq (coordinateEmbedding q n x +ᵥ V))‖ ∂m =
        ∫ x, ‖(AddCircle.toCircle (P x) : ℂ) - h x‖ ∂μX := by
      intro x
      rw [integral_vadd_eq_self (μ := m) (fun V => ‖(AddCircle.toCircle (P (phaseSeq V)) : ℂ) -
          h (phaseSeq V)‖), hμX, integral_map hmp.measurable.aemeasurable
        hdiffX.aestronglyMeasurable]
    simp_rw [hx]
    rw [expect_const univ_nonempty]
    exact happrox
  have haint : ∀ n, Integrable (fun V => ‖aF n V‖) m := fun n =>
    integrable_of_bound (measurable_expect _ fun x => hterm n x).norm (C := 1) fun V => by
      rw [norm_norm]
      exact (norm_expect_le_expect_norm _ _).trans
        ((expect_le_expect fun x _ => hterm_b n x V).trans (by simp))
  have hpint : ∀ n, Integrable (patternError A M n) m := fun n =>
    integrable_of_bound (measurable_patternError M n) fun V => by
      rw [Real.norm_eq_abs, abs_of_nonneg (patternError_nonneg M n V)]
      exact patternError_le M n V
  have hmain : ∀ n, M ≤ n → γ₀ - (1 + 2 * C) * ∫ V, patternError A M n V ∂m < γ₀ / 4 := by
    intro n hMn
    have hpt : ∀ᵐ V ∂m, ‖aF n V‖ - patternError A M n V * (1 + 2 * C) ≤ K * rF n V := by
      filter_upwards [hgood, hfin] with V hV hVf
      have h1 := finite_inequality (A := A) (P := fun V => P (phaseSeq V)) (h := h) (F := F)
        hk ha hb hC0 hC hMn hV.1 (hVf n) hF
      exact h1
    have hint : ∫ V, (‖aF n V‖ - patternError A M n V * (1 + 2 * C)) ∂m ≤
        ∫ V, K * rF n V ∂m :=
      integral_mono_ae ((haint n).sub ((hpint n).mul_const _)) ((hrint n).const_mul K) hpt
    rw [integral_sub (haint n) ((hpint n).mul_const _), integral_mul_const,
      integral_const_mul] at hint
    have hγle : γ₀ ≤ ∫ V, ‖aF n V‖ ∂m := by
      rw [hγ₀, ← hcorr n]
      exact norm_integral_le_integral_norm _
    have hK4 : K * (γ₀ / (4 * K)) = γ₀ / 4 := by
      rw [mul_div_assoc', mul_comm K γ₀, mul_div_mul_right γ₀ 4 hKpos.ne']
    linarith [mul_lt_mul_of_pos_left (happ' n) hKpos]
  have hlim : Tendsto (fun n => ∫ V, patternError A M n V ∂m) atTop (𝓝 0) := by
    have := tendsto_integral_of_dominated_convergence (f := fun _ => (0 : ℝ))
      (fun _ => (Fintype.card (Finset (Fin (k + 1)) → (Fin M → ZMod q) → ResidueTriple p) : ℝ))
      (fun n => (measurable_patternError (A := A) M n).aestronglyMeasurable)
      (integrable_const _) (fun n => ae_of_all _ fun V => by
        rw [Real.norm_eq_abs, abs_of_nonneg (patternError_nonneg M n V)]
        exact patternError_le M n V) (by
        filter_upwards [hgood] with V hV
        have := tendsto_finsetSum
          (univ : Finset (Finset (Fin (k + 1)) → (Fin M → ZMod q) → ResidueTriple p))
          fun π _ => (hV.2 M π).abs
        simpa [patternError] using this)
    simpa using this
  have hev : ∀ᶠ n in atTop, (1 + 2 * C) * ∫ V, patternError A M n V ∂m < γ₀ / 2 := by
    have h2 : Tendsto (fun n => (1 + 2 * C) * ∫ V, patternError A M n V ∂m) atTop (𝓝 0) := by
      simpa using hlim.const_mul (1 + 2 * C)
    exact h2.eventually (gt_mem_nhds (half_pos hγ₀pos))
  obtain ⟨n, hn1, hn2⟩ := (hev.and (eventually_ge_atTop M)).exists
  have := hmain n hn2
  linarith

end B0182
