module

public import B0182.Correspondence.System
public import B0182.HostKra.Correlation

@[expose] public section

namespace B0182

open Finset MeasureTheory Filter Topology Metric
open scoped BigOperators NNReal ComplexConjugate

attribute [local instance] shiftAction measurableConstVAdd_closedBall

section Perturbation

variable {G : Type*} [AddCommGroup G] {m s t : ℕ} {f : G → ℂ}
  {F F' : ((Fin t → ZMod m) → ℂ) → ℂ} {δ : ℝ}

theorem norm_mul_conj_le_one {a b : ℂ} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) : ‖a * conj b‖ ≤ 1 := by
  rw [norm_mul, Complex.norm_conj]
  calc ‖a‖ * ‖b‖ ≤ 1 * 1 := mul_le_mul ha hb (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

theorem norm_patternCubeProduct_sub_le (hf : ∀ x, ‖f x‖ ≤ 1)
    (hF : ∀ v, (∀ a, ‖v a‖ ≤ 1) → ‖F v‖ ≤ 1) (hF' : ∀ v, (∀ a, ‖v a‖ ≤ 1) → ‖F' v‖ ≤ 1)
    (hδ : ∀ v, (∀ a, ‖v a‖ ≤ 1) → ‖F v - F' v‖ ≤ δ) (h : Fin t → G) (x : G) (y : Fin s → G) :
    ‖patternCubeProduct f F h x y - patternCubeProduct f F' h x y‖ ≤ 2 ^ s * δ := by
  unfold patternCubeProduct
  refine (norm_prod_sub_prod_le_sum _ _ _ (fun ω _ => ?_) fun ω _ => ?_).trans ?_
  · rw [iterate_conj_norm]
    exact hF _ fun a => hf _
  · rw [iterate_conj_norm]
    exact hF' _ fun a => hf _
  · refine (sum_le_sum (g := fun _ => δ) fun ω _ => ?_).trans (le_of_eq ?_)
    · rw [iterate_conj_sub, iterate_conj_norm]
      exact hδ _ fun a => hf _
    · rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
        nsmul_eq_mul]
      push_cast
      ring

variable [Fintype G]

theorem norm_sampledCubeAverage_sub_le [NeZero m] {n : ℕ} (hf : ∀ x, ‖f x‖ ≤ 1)
    (hF : ∀ v, (∀ a, ‖v a‖ ≤ 1) → ‖F v‖ ≤ 1) (hF' : ∀ v, (∀ a, ‖v a‖ ≤ 1) → ‖F' v‖ ≤ 1)
    (hδ : ∀ v, (∀ a, ‖v a‖ ≤ 1) → ‖F v - F' v‖ ≤ δ) (h : Fin t → G) (h' : Fin n → G) :
    ‖sampledCubeAverage s f F h h' - sampledCubeAverage s f F' h h'‖ ≤ 2 ^ s * δ := by
  unfold sampledCubeAverage
  rw [← expect_sub_distrib]
  refine (norm_expect_le_expect_norm _ _).trans
    ((expect_le_expect fun x _ => ?_).trans_eq (Fintype.expect_const _))
  rw [← expect_sub_distrib]
  refine (norm_expect_le_expect_norm _ _).trans
    ((expect_le_expect fun c _ => ?_).trans_eq (Fintype.expect_const _))
  rw [← expect_sub_distrib]
  refine (norm_expect_le_expect_norm _ _).trans
    ((expect_le_expect fun c' _ => ?_).trans_eq (Fintype.expect_const _))
  exact norm_patternCubeProduct_sub_le hf hF hF' hδ h x _

theorem norm_patternCubeAverage_sub_le (hf : ∀ x, ‖f x‖ ≤ 1)
    (hF : ∀ v, (∀ a, ‖v a‖ ≤ 1) → ‖F v‖ ≤ 1) (hF' : ∀ v, (∀ a, ‖v a‖ ≤ 1) → ‖F' v‖ ≤ 1)
    (hδ : ∀ v, (∀ a, ‖v a‖ ≤ 1) → ‖F v - F' v‖ ≤ δ) (h : Fin t → G) :
    ‖patternCubeAverage s f F h - patternCubeAverage s f F' h‖ ≤ 2 ^ s * δ := by
  unfold patternCubeAverage
  rw [← expect_sub_distrib]
  refine (norm_expect_le_expect_norm _ _).trans
    ((expect_le_expect fun x _ => ?_).trans_eq (Fintype.expect_const _))
  rw [← expect_sub_distrib]
  refine (norm_expect_le_expect_norm _ _).trans
    ((expect_le_expect fun y _ => ?_).trans_eq (Fintype.expect_const _))
  exact norm_patternCubeProduct_sub_le hf hF hF' hδ h x y

theorem integral_evalZero_mul_conj_evalTuple [NeZero m] (hG : ∀ g : G, m • g = 0)
    (hseq : ℕ → G) (f : G → closedBall (0 : ℂ) 1) {F : ((Fin t → ZMod m) → ℂ) → ℂ}
    (hFc : Continuous F) (hF : ∀ v, (∀ a, ‖v a‖ ≤ 1) → ‖F v‖ ≤ 1) :
    ∫ ζ, evalZero ζ * conj ((F ∘ evalTuple m t) ζ) ∂empiricalMeasure f (spanHom m hG hseq) =
      𝔼 x : G, (f x : ℂ) *
        conj (F (translatePattern (fun y => (f y : ℂ)) (fun j : Fin t => hseq j) x)) := by
  rw [integral_empiricalMeasure (φ := fun ζ => evalZero ζ * conj ((F ∘ evalTuple m t) ζ)) f _
    (measurable_evalZero.mul (Complex.continuous_conj.measurable.comp
      (hFc.measurable.comp (measurable_evalTuple m t)))) fun ζ =>
      norm_mul_conj_le_one (norm_evalZero_le ζ) (hF _ (norm_evalTuple_le m t ζ))]
  refine expect_congr rfl fun x _ => ?_
  change (f (x + spanHom m hG hseq 0) : ℂ) *
    conj (F (evalTuple m t (orbitPoint f (spanHom m hG hseq) x))) = _
  rw [map_zero, add_zero, evalTuple_orbitPoint]

end Perturbation

section Approximation

variable {m : ℕ} [NeZero m]

theorem sum_extendCoefficients_smul {G : Type*} [AddCommGroup G] (hG : ∀ g : G, m • g = 0)
    {t M : ℕ} (htM : t ≤ M) (h : Fin M → G) (a : Fin t → ZMod m) :
    ∑ i : Fin M, (extendCoefficients M a i).val • h i =
      ∑ i : Fin t, (a i).val • extendSeq h i := by
  have e : ∀ i : Fin M, h i = extendSeq h i := fun i => (extendSeq_of_lt h i.2).symm
  simp only [e]
  rw [← spanHom_coordinateEmbedding hG, coordinateEmbedding_extendCoefficients htM,
    spanHom_coordinateEmbedding]

theorem lipschitzWith_comp_extendCoefficients {t M : ℕ} {L : ℝ≥0}
    {F : ((Fin t → ZMod m) → ℂ) → ℂ} (hF : LipschitzWith L F) :
    LipschitzWith L fun w : EuclideanSpace ℂ (Fin M → ZMod m) =>
      F fun a => w (extendCoefficients M a) := by
  have hρ : LipschitzWith 1 fun w : EuclideanSpace ℂ (Fin M → ZMod m) =>
      fun a : Fin t → ZMod m => w (extendCoefficients M a) :=
    LipschitzWith.of_dist_le_mul fun w w' => by
      rw [NNReal.coe_one, one_mul]
      exact (dist_pi_le_iff dist_nonneg).2 fun a => PiLp.dist_apply_le w w' _
  have hc := hF.comp hρ
  rw [mul_one] at hc
  exact hc

theorem strongInverse_of_inverse_of_stability {k : ℕ} {ι : Type} (G : ι → Type)
    [∀ i, AddCommGroup (G i)] [∀ i, Fintype (G i)] (hG : ∀ i (g : G i), m • g = 0)
    (hstab : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ (H : Type) [AddCommGroup H] [Fintype H],
      (∀ g : H, m • g = 0) → ∀ u : H → ℂ, (∀ x, ‖u x‖ ≤ 1) →
        1 - δ ≤ (B0057.gowersAvg (k + 1) u).re →
          ∃ P : H → UnitAddCircle, Statements.IsNonclassicalPoly k P ∧
            𝔼 x, ‖u x - (AddCircle.toCircle (P x) : ℂ)‖ ≤ ε)
    (hinv : ∀ ν : Measure ((ℕ →₀ ZMod m) → closedBall (0 : ℂ) 1),
      Statements.IsSystem (ℕ →₀ ZMod m) ν → Statements.IsErgodicAction (ℕ →₀ ZMod m) ν →
        0 < Statements.ghkPow (Γ := ℕ →₀ ZMod m) ν (k + 1) evalZero →
          ∃ P : ((ℕ →₀ ZMod m) → closedBall (0 : ℂ) 1) → UnitAddCircle,
            Statements.IsPolynomial (ℕ →₀ ZMod m) ν k P ∧
              ∫ ζ, evalZero ζ * conj (AddCircle.toCircle (P ζ) : ℂ) ∂ν ≠ 0) :
    Statements.StrongInverse m k G := by
  by_contra hSI
  obtain ⟨η, ε, net, a, i, f, M, h, ν, hη, hε, -, hε1, hM, hnetc, -, hnet, -, hdec, hsamp,
    hlim, hinvν, hsys, herg, hsemi⟩ := exists_limit_of_not_strongInverse G hG hSI
  have := vaddInvariantMeasure_of_map_eq hinvν
  obtain ⟨P, hP, hc⟩ := hinv ν hsys herg (lt_of_lt_of_le (Real.rpow_pos_of_pos hη _) hsemi)
  set c := ∫ ζ, evalZero ζ * conj (AddCircle.toCircle (P ζ) : ℂ)
    ∂(ν : Measure ((ℕ →₀ ZMod m) → closedBall (0 : ℂ) 1)) with hcdef
  have hc0 : 0 < ‖c‖ := norm_pos_iff.2 hc
  obtain ⟨j0, hj0⟩ := exists_nat_gt (4 / ‖c‖)
  have hj0pos : (0 : ℝ) < j0 := lt_trans (by positivity) hj0
  have hj01 : 1 ≤ j0 := Nat.one_le_iff_ne_zero.2 fun h0 => by simp [h0] at hj0pos
  have hcj : 4 / (j0 : ℝ) < ‖c‖ := by
    rw [div_lt_iff₀ hj0pos]
    rw [div_lt_iff₀ hc0] at hj0
    linarith
  have hεj0 : ε j0 ≤ 1 / j0 :=
    (hε1 j0).trans (one_div_le_one_div_of_le hj0pos (by linarith))
  obtain ⟨δ0, hδ0, hstab'⟩ := hstab (ε j0) (hε j0)
  set C : ℝ := 3 * 2 ^ (k + 1) + 2 with hC
  have hCpos : 0 < C := by positivity
  set δ : ℝ := min (1 / (4 * j0)) (δ0 / C) with hδdef
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  have hδ1 : δ ≤ 1 / (4 * j0) := min_le_left _ _
  have hδ2 : C * δ ≤ δ0 := by
    have := min_le_right (1 / (4 * (j0 : ℝ))) (δ0 / C)
    rw [le_div_iff₀ hCpos] at this
    linarith
  have hVm : Measurable fun ζ : (ℕ →₀ ZMod m) → closedBall (0 : ℂ) 1 =>
      (AddCircle.toCircle (P ζ) : ℂ) := measurable_toCircle_comp hP.1
  have hV1 : ∀ ζ : (ℕ →₀ ZMod m) → closedBall (0 : ℂ) 1,
      ‖(AddCircle.toCircle (P ζ) : ℂ)‖ ≤ 1 := fun ζ => (B0057.norm_toCircle _).le
  obtain ⟨t0, L, F0, hF0, hF01, happ⟩ :=
    exists_lipschitzWith_evalTuple_approx (ν : Measure ((ℕ →₀ ZMod m) → closedBall (0 : ℂ) 1))
      hVm hV1 hδ
  obtain ⟨t, ht⟩ := exists_nat_gt (max (max (t0 : ℝ) (L : ℝ)) (1 / δ))
  have hδt : 1 / δ < t := (le_max_right _ _).trans_lt ht
  have htpos : (0 : ℝ) < t := lt_of_le_of_lt (by positivity) hδt
  have ht1 : 1 ≤ t := Nat.one_le_iff_ne_zero.2 fun h0 => by simp [h0] at htpos
  have ht0 : t0 ≤ t := by
    have : (t0 : ℝ) < t := ((le_max_left _ _).trans (le_max_left _ _)).trans_lt ht
    exact_mod_cast this.le
  have hLt : L * 1 ≤ (t : ℝ≥0) := by
    have : (L : ℝ) < t := ((le_max_right _ _).trans (le_max_left _ _)).trans_lt ht
    rw [mul_one]
    exact_mod_cast this.le
  have htδ : 1 / (t : ℝ) ≤ δ := by
    rw [div_le_iff₀ htpos]
    rw [div_lt_iff₀ hδ] at hδt
    linarith
  obtain ⟨F, hFdef⟩ : ∃ F : ((Fin t → ZMod m) → ℂ) → ℂ, F = F0 ∘ restrictPattern t := ⟨_, rfl⟩
  have hFl : LipschitzWith (t : ℝ≥0) F := by
    rw [hFdef]
    exact (hF0.comp (lipschitzWith_restrictPattern t0 t)).weaken hLt
  have hF1 : ∀ v, ‖F v‖ ≤ 1 := fun v => by
    rw [hFdef]
    exact hF01 _
  have hFK : ∀ v, (∀ a, ‖v a‖ ≤ 1) → ‖F v‖ ≤ 1 := fun v _ => hF1 v
  have hFc : Continuous F := hFl.continuous
  have hg : ∀ ζ, (F ∘ evalTuple m t) ζ = F0 (evalTuple m t0 ζ) := fun ζ => by
    rw [hFdef]
    exact congrArg F0 (evalTuple_eq_restrictPattern ht0 ζ).symm
  have hgc : Continuous (F ∘ evalTuple m t) := hFc.comp (continuous_evalTuple m t)
  have hgm : Measurable (F ∘ evalTuple m t) := hgc.measurable
  have hg1 : ∀ ζ, ‖(F ∘ evalTuple m t) ζ‖ ≤ 1 := fun ζ => hF1 _
  have happ' : ∫ ζ, ‖(AddCircle.toCircle (P ζ) : ℂ) - (F ∘ evalTuple m t) ζ‖
      ∂(ν : Measure ((ℕ →₀ ZMod m) → closedBall (0 : ℂ) 1)) < δ := by
    simp only [hg]
    exact happ
  obtain ⟨F', hF'mem, hF'close⟩ := hnet t ht1 F hFl hF1
  obtain ⟨-, hF'K⟩ := hnetc t F' hF'mem
  let : Fintype (supportedBelow m (t + a t)) :=
    @Fintype.ofFinite _ (finite_supportedBelow m (t + a t))
  have hcubeV : 1 ≤ Statements.cubeAverage (ν : Measure ((ℕ →₀ ZMod m) → closedBall (0 : ℂ) 1))
      (supportedBelow m (t + a t)) (k + 1) fun ζ => (AddCircle.toCircle (P ζ) : ℂ) := by
    have key := norm_integral_mul_conj_pow_le_cubeAverage
      (μ := (ν : Measure ((ℕ →₀ ZMod m) → closedBall (0 : ℂ) 1))) (supportedBelow m (t + a t))
      hVm hV1 hP
    have e : (fun ζ : (ℕ →₀ ZMod m) → closedBall (0 : ℂ) 1 =>
        (AddCircle.toCircle (P ζ) : ℂ) * conj (AddCircle.toCircle (P ζ) : ℂ)) = fun _ => 1 :=
      funext fun ζ => by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, B0057.norm_toCircle]
        simp
    rw [e] at key
    simpa using key
  have hcubeg : 1 - 2 ^ (k + 1) * δ ≤
      Statements.cubeAverage (ν : Measure ((ℕ →₀ ZMod m) → closedBall (0 : ℂ) 1))
        (supportedBelow m (t + a t)) (k + 1) (F ∘ evalTuple m t) := by
    have key := abs_cubeAverage_sub_le
      (μ := (ν : Measure ((ℕ →₀ ZMod m) → closedBall (0 : ℂ) 1))) (supportedBelow m (t + a t))
      (s := k + 1) hVm hgm hV1 hg1
    have h2 : 2 ^ (k + 1) * ∫ ζ, ‖(AddCircle.toCircle (P ζ) : ℂ) - (F ∘ evalTuple m t) ζ‖
        ∂(ν : Measure ((ℕ →₀ ZMod m) → closedBall (0 : ℂ) 1)) ≤ 2 ^ (k + 1) * δ :=
      mul_le_mul_of_nonneg_left happ'.le (by positivity)
    linarith [(abs_le.1 key).2]
  have hconj : Continuous fun ζ => evalZero ζ * conj ((F ∘ evalTuple m t) ζ) :=
    continuous_evalZero.mul (Complex.continuous_conj.comp hgc)
  have hconj1 : ∀ ζ, ‖evalZero ζ * conj ((F ∘ evalTuple m t) ζ)‖ ≤ 1 := fun ζ =>
    norm_mul_conj_le_one (norm_evalZero_le ζ) (hg1 ζ)
  have hcorrν : ‖c‖ - δ ≤ ‖∫ ζ, evalZero ζ * conj ((F ∘ evalTuple m t) ζ)
      ∂(ν : Measure ((ℕ →₀ ZMod m) → closedBall (0 : ℂ) 1))‖ := by
    have hm1 : Measurable fun ζ : (ℕ →₀ ZMod m) → closedBall (0 : ℂ) 1 =>
        evalZero ζ * conj (AddCircle.toCircle (P ζ) : ℂ) :=
      measurable_evalZero.mul (Complex.continuous_conj.measurable.comp hVm)
    have i1 : Integrable (fun ζ : (ℕ →₀ ZMod m) → closedBall (0 : ℂ) 1 =>
        evalZero ζ * conj (AddCircle.toCircle (P ζ) : ℂ))
        (ν : Measure ((ℕ →₀ ZMod m) → closedBall (0 : ℂ) 1)) :=
      integrable_of_bound hm1 fun ζ => norm_mul_conj_le_one (norm_evalZero_le ζ) (hV1 ζ)
    have i2 : Integrable (fun ζ => evalZero ζ * conj ((F ∘ evalTuple m t) ζ))
        (ν : Measure ((ℕ →₀ ZMod m) → closedBall (0 : ℂ) 1)) :=
      integrable_of_bound hconj.measurable hconj1
    have i3 : Integrable (fun ζ => ‖(AddCircle.toCircle (P ζ) : ℂ) - (F ∘ evalTuple m t) ζ‖)
        (ν : Measure ((ℕ →₀ ZMod m) → closedBall (0 : ℂ) 1)) :=
      (integrable_of_bound (C := 2) (hVm.sub hgm) fun ζ =>
        (norm_sub_le _ _).trans ((add_le_add (hV1 ζ) (hg1 ζ)).trans (by norm_num))).norm
    have hd : ‖c - ∫ ζ, evalZero ζ * conj ((F ∘ evalTuple m t) ζ)
        ∂(ν : Measure ((ℕ →₀ ZMod m) → closedBall (0 : ℂ) 1))‖ < δ := by
      rw [hcdef, ← integral_sub i1 i2]
      refine (norm_integral_le_integral_norm _).trans_lt (lt_of_le_of_lt ?_ happ')
      refine integral_mono (i1.sub i2).norm i3 fun ζ => ?_
      simp only
      rw [← mul_sub, norm_mul, ← map_sub, Complex.norm_conj]
      exact mul_le_of_le_one_left (norm_nonneg _) (norm_evalZero_le ζ)
    have := norm_sub_norm_le c (∫ ζ, evalZero ζ * conj ((F ∘ evalTuple m t) ζ)
      ∂(ν : Measure ((ℕ →₀ ZMod m) → closedBall (0 : ℂ) 1)))
    linarith
  have hlimC := tendsto_cubeAverage_of_continuous hlim (supportedBelow m (t + a t)) (k + 1) hgc hg1
  have hlimI := (tendsto_integral_of_continuous hlim hconj hconj1).norm
  obtain ⟨j, hj1, hj2, hj3⟩ := ((hlimC.eventually (Ioi_mem_nhds (sub_lt_self _ hδ))).and
    ((hlimI.eventually (Ioi_mem_nhds (sub_lt_self _ hδ))).and
      (eventually_ge_atTop (t + a t + j0)))).exists
  have hMj : t + a t + j0 ≤ M j := hj3.trans (hM.id_le j)
  have hf1 : ∀ x, ‖(f j x : ℂ)‖ ≤ 1 := fun x => mem_closedBall_zero_iff.1 (f j x).2
  have e1 : Statements.cubeAverage (empiricalProbability (f j)
      (spanHom m (hG (i j)) (extendSeq (h j))) :
        Measure ((ℕ →₀ ZMod m) → closedBall (0 : ℂ) 1)) (supportedBelow m (t + a t)) (k + 1)
        (F ∘ evalTuple m t) =
      (sampledCubeAverage (k + 1) (fun y => (f j y : ℂ)) F
        (fun i : Fin t => extendSeq (h j) i) fun i : Fin (a t) => extendSeq (h j) (t + i)).re :=
    cubeAverage_evalTuple_add (hG (i j)) (extendSeq (h j)) (f j) (a t) (k + 1) hFc hFK
  have hs1 := samplingError_le_of_isSampling (hsamp j) (s := k + 1)
    (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) ht1 le_rfl (by omega) hF'mem
  have hd1 := norm_sampledCubeAverage_sub_le (s := k + 1) hf1 hFK hF'K hF'close
    (fun i : Fin t => extendSeq (h j) i) fun i : Fin (a t) => extendSeq (h j) (t + i)
  have hd2 := norm_patternCubeAverage_sub_le (s := k + 1) hf1 hFK hF'K hF'close
    fun i : Fin t => extendSeq (h j) i
  set S := sampledCubeAverage (k + 1) (fun y => (f j y : ℂ)) F
    (fun i : Fin t => extendSeq (h j) i) fun i : Fin (a t) => extendSeq (h j) (t + i)
  set S' := sampledCubeAverage (k + 1) (fun y => (f j y : ℂ)) F'
    (fun i : Fin t => extendSeq (h j) i) fun i : Fin (a t) => extendSeq (h j) (t + i)
  set Q := patternCubeAverage (k + 1) (fun y => (f j y : ℂ)) F fun i : Fin t => extendSeq (h j) i
  set Q' := patternCubeAverage (k + 1) (fun y => (f j y : ℂ)) F' fun i : Fin t => extendSeq (h j) i
  have hSQ : ‖S - Q‖ ≤ 2 ^ (k + 1) * (1 / t) + 1 / t + 2 ^ (k + 1) * (1 / t) := by
    have e : S - Q = (S - S') + (S' - Q') + (Q' - Q) := by ring
    rw [e]
    refine norm_add₃_le.trans ?_
    rw [norm_sub_rev Q' Q]
    linarith
  have hreQ : Q.re ≥ S.re - ‖S - Q‖ := by
    have := (le_abs_self _).trans (Complex.abs_re_le_norm (S - Q))
    rw [Complex.sub_re] at this
    linarith
  have hpow : 2 ^ (k + 1) * (1 / (t : ℝ)) ≤ 2 ^ (k + 1) * δ :=
    mul_le_mul_of_nonneg_left htδ (by positivity)
  have hQ : 1 - δ0 ≤ (B0057.gowersAvg (k + 1) fun x =>
      F (translatePattern (fun y => (f j y : ℂ)) (fun i : Fin t => extendSeq (h j) i) x)).re := by
    change 1 - δ0 ≤ Q.re
    have hS : 1 - 2 ^ (k + 1) * δ - δ < S.re := by
      rw [← e1]
      linarith
    nlinarith
  obtain ⟨Pj, hPj, hPjc⟩ := hstab' (G (i j)) (hG (i j)) _ (fun x => hF1 _) hQ
  have hI := integral_evalZero_mul_conj_evalTuple (hG (i j)) (extendSeq (h j)) (f j) hFc hFK
  have hcorr : 1 / (j0 : ℝ) ≤ ‖𝔼 x, (f j x : ℂ) * conj (AddCircle.toCircle (Pj x) : ℂ)‖ := by
    have hj2' : ‖∫ ζ, evalZero ζ * conj ((F ∘ evalTuple m t) ζ)
        ∂(ν : Measure ((ℕ →₀ ZMod m) → closedBall (0 : ℂ) 1))‖ - δ <
        ‖𝔼 x : G (i j), (f j x : ℂ) * conj (F (translatePattern (fun y => (f j y : ℂ))
          (fun i : Fin t => extendSeq (h j) i) x))‖ := by
      rw [← hI]
      exact hj2
    have hdiff : ‖𝔼 x : G (i j), (f j x : ℂ) * conj (F (translatePattern (fun y => (f j y : ℂ))
          (fun i : Fin t => extendSeq (h j) i) x)) -
        𝔼 x, (f j x : ℂ) * conj (AddCircle.toCircle (Pj x) : ℂ)‖ ≤ ε j0 := by
      rw [← expect_sub_distrib]
      refine (norm_expect_le_expect_norm _ _).trans (le_trans (expect_le_expect fun x _ => ?_)
        hPjc)
      rw [← mul_sub, norm_mul, ← map_sub, Complex.norm_conj]
      exact mul_le_of_le_one_left (norm_nonneg _) (hf1 x)
    have := norm_sub_norm_le (𝔼 x : G (i j), (f j x : ℂ) * conj (F (translatePattern
      (fun y => (f j y : ℂ)) (fun i : Fin t => extendSeq (h j) i) x)))
      (𝔼 x, (f j x : ℂ) * conj (AddCircle.toCircle (Pj x) : ℂ))
    have h4 : 4 * (j0 : ℝ) * δ ≤ 1 := by
      rw [le_div_iff₀ (by positivity)] at hδ1
      linarith
    have h5 : 1 / (j0 : ℝ) * 4 < ‖c‖ := by
      rw [one_div_mul_eq_div]
      exact hcj
    have h6 : (j0 : ℝ) * (1 / (j0 : ℝ)) = 1 := by
      rw [mul_one_div_cancel hj0pos.ne']
    nlinarith
  apply hdec j
  refine ⟨j0, hj01, by omega, Pj, hPj, fun w => F fun a => w (extendCoefficients (M j) a),
    (lipschitzWith_comp_extendCoefficients hFl).weaken (by exact_mod_cast (by omega : t ≤ M j)),
    hcorr, ?_⟩
  refine le_trans (le_of_eq (expect_congr rfl fun x _ => ?_)) hPjc
  rw [norm_sub_rev]
  have hval : (F fun a => (f j (x + ∑ i, (extendCoefficients (M j) a i).val • h j i) : ℂ)) =
      F (translatePattern (fun y => (f j y : ℂ)) (fun i : Fin t => extendSeq (h j) i) x) := by
    congr 1
    funext b
    rw [sum_extendCoefficients_smul (hG (i j)) (by omega : t ≤ M j)]
    rfl
  exact congrArg (fun z => ‖z - (AddCircle.toCircle (Pj x) : ℂ)‖) hval

end Approximation

end B0182
