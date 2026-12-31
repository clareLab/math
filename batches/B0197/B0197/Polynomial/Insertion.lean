module

public import B0197.Polynomial.FieldBound
public import B0197.Profile.Insertion

@[expose] public section

namespace B0197

open Statements MeasureTheory Filter Topology Metric

noncomputable section

variable {k : ℕ}

theorem exists_eval_bound {σ : Type*} [Fintype σ] (P : MvPolynomial σ ℝ) {A : ℝ} (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y : σ → ℝ, (∀ i, |x i| ≤ A) → (∀ i, |y i| ≤ A) →
      |MvPolynomial.eval x P| ≤ C ∧
        |MvPolynomial.eval x P - MvPolynomial.eval y P| ≤ C * ∑ i, |x i - y i| := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    refine ⟨|a|, abs_nonneg a, fun x y _ _ => ⟨le_of_eq (by rw [MvPolynomial.eval_C]), ?_⟩⟩
    rw [MvPolynomial.eval_C, MvPolynomial.eval_C, sub_self, abs_zero]
    exact mul_nonneg (abs_nonneg a) (Finset.sum_nonneg fun i _ => abs_nonneg _)
  | add p q hp hq =>
    obtain ⟨Cp, hCp0, hCp⟩ := hp
    obtain ⟨Cq, hCq0, hCq⟩ := hq
    refine ⟨Cp + Cq, add_nonneg hCp0 hCq0, fun x y hx hy => ?_⟩
    obtain ⟨h1, h2⟩ := hCp x y hx hy
    obtain ⟨h3, h4⟩ := hCq x y hx hy
    simp only [map_add]
    refine ⟨(abs_add_le _ _).trans (by linarith), ?_⟩
    have h5 := abs_add_le (MvPolynomial.eval x p - MvPolynomial.eval y p)
      (MvPolynomial.eval x q - MvPolynomial.eval y q)
    rw [show MvPolynomial.eval x p + MvPolynomial.eval x q -
      (MvPolynomial.eval y p + MvPolynomial.eval y q) =
      (MvPolynomial.eval x p - MvPolynomial.eval y p) +
        (MvPolynomial.eval x q - MvPolynomial.eval y q) by ring]
    have e := add_mul Cp Cq (∑ i, |x i - y i|)
    linarith
  | mul_X p n hp =>
    obtain ⟨Cp, hCp0, hCp⟩ := hp
    refine ⟨Cp * (A + 1), by positivity, fun x y hx hy => ?_⟩
    obtain ⟨h1, h2⟩ := hCp x y hx hy
    simp only [map_mul, MvPolynomial.eval_X]
    have hS : |x n - y n| ≤ ∑ i, |x i - y i| :=
      Finset.single_le_sum (f := fun i => |x i - y i|) (fun i _ => abs_nonneg _)
        (Finset.mem_univ n)
    have hS0 : 0 ≤ ∑ i, |x i - y i| := Finset.sum_nonneg fun i _ => abs_nonneg _
    refine ⟨?_, ?_⟩
    · rw [abs_mul]
      calc |MvPolynomial.eval x p| * |x n| ≤ Cp * A :=
            mul_le_mul h1 (hx n) (abs_nonneg _) hCp0
        _ ≤ Cp * (A + 1) := mul_le_mul_of_nonneg_left (by linarith) hCp0
    · rw [show MvPolynomial.eval x p * x n - MvPolynomial.eval y p * y n =
        MvPolynomial.eval x p * (x n - y n) + y n * (MvPolynomial.eval x p -
          MvPolynomial.eval y p) by ring]
      calc |MvPolynomial.eval x p * (x n - y n) + y n * (MvPolynomial.eval x p -
            MvPolynomial.eval y p)| ≤
            |MvPolynomial.eval x p| * |x n - y n| +
              |y n| * |MvPolynomial.eval x p - MvPolynomial.eval y p| := by
            rw [← abs_mul, ← abs_mul]
            exact abs_add_le _ _
        _ ≤ Cp * ∑ i, |x i - y i| + A * (Cp * ∑ i, |x i - y i|) :=
            add_le_add (mul_le_mul h1 hS (abs_nonneg _) hCp0)
              (mul_le_mul (hy n) h2 (abs_nonneg _) hA)
        _ = Cp * (A + 1) * ∑ i, |x i - y i| := by ring

theorem norm_gradientField_le_one (hk : 0 < k) {a : Test k} (ha : a ∈ testBall k) (x : Heis k) :
    ‖gradientField hk a x‖ ≤ 1 := by
  obtain ⟨M, hM0, h1, h2⟩ := (testBall_iff_gradient hk a).1 ha
  exact (h2 x).trans (by linarith [Real.sqrt_nonneg (testNormSq a)])

theorem abs_fieldCoordinates_le (hk : 0 < k) {N : ℕ} {b : Fin N → Test k}
    (hb : ∀ q, b q ∈ testBall k) (x : Heis k) (i : FieldIndex k N) :
    |fieldCoordinates hk b x i| ≤ 1 := by
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [(horizontalBasis k).orthonormal.1 i.2, mul_one]
  exact norm_gradientField_le_one hk (hb i.1) x

theorem IsComparable.symm [Fact (0 < k)] {c c' : ℕ → Heis k × ℤ} (h : IsComparable c c') :
    IsComparable c' c := by
  obtain ⟨⟨a₀, ha⟩, q₀, hq⟩ := h
  refine ⟨⟨-a₀, fun n => ?_⟩, dilation ((2 : ℝ) ^ a₀) q₀⁻¹, ?_⟩
  · have := ha n
    simp only [scaleGap] at this ⊢
    linarith
  · have h1 : Tendsto (fun n => dilation ((2 : ℝ) ^ a₀) (relativeCenter c c' n)⁻¹) atTop
        (𝓝 (dilation ((2 : ℝ) ^ a₀) q₀⁻¹)) :=
      (((continuous_dilation _).comp continuous_inv_heis).tendsto q₀).comp hq
    refine h1.congr fun n => ?_
    show _ = relativeCenter c' c n
    rw [relativeCenter_swap c c' n, ha n]

theorem auxiliaryEnergy_coordinateMap_symm (hk : 0 < k) (J : Finset ℤ) (x : Heis k) (m : ℤ)
    (L : StrongDual ℝ (HorizontalFields k)) :
    auxiliaryEnergy hk J (pushforward (coordinateMap x m).symm L) =
      auxiliaryEnergy hk (J.map (addRightEmbedding m)) L := by
  have h := auxiliaryEnergy_coordinateMap hk (J.map (addRightEmbedding m)) x m
    (pushforward (coordinateMap x m).symm L)
  have e1 : pushforward (coordinateMap x m) (pushforward (coordinateMap x m).symm L) = L := by
    rw [pushforward_pushforward]
    exact ContinuousLinearMap.ext fun G => congrArg L (ZeroAtInftyContinuousMap.ext fun y => by
      show G ((coordinateMap x m) ((coordinateMap x m).symm y)) = G y
      rw [Homeomorph.apply_symm_apply])
  have e2 : (J.map (addRightEmbedding m)).map (addRightEmbedding (-m)) = J := by
    ext i
    simp
  rw [e1, e2] at h
  exact h.symm

variable [Fact (0 < k)]

theorem tendsto_apply_polynomial_field (hk : 0 < k)
    {Λ : ℕ → StrongDual ℝ (HorizontalFields k)} {M : ℝ} (hM : ∀ n, ‖Λ n‖ ≤ M)
    (hE : EnergyVanishes hk Λ) {N : ℕ} (b : Fin N → ℕ → Test k)
    (hb : ∀ q n, b q n ∈ testBall k) (a : ℕ → Test k) (ha : ∀ n, a n ∈ testBall k)
    (P : MvPolynomial (FieldIndex k N) ℝ) (H : ℕ → HorizontalFields k)
    (hH : ∀ n x, H n x =
      MvPolynomial.eval (fieldCoordinates hk (fun q => b q n) x) P • gradientField hk (a n) x)
    (hlist : ∀ q s r, IsProfile Λ (listedSystem (b q) s r) 0) :
    Tendsto (fun n => Λ n (H n)) atTop (𝓝 0) := by
  obtain ⟨C, hC0, hC⟩ := exists_polynomial_field_bound hk P
  have hsupp : ∀ n, (∀ q, (b q n).support ⊆
      (Finset.univ.biUnion fun q => (b q n).support) ∪ (a n).support) ∧
      (a n).support ⊆ (Finset.univ.biUnion fun q => (b q n).support) ∪ (a n).support :=
    fun n => ⟨fun q => (Finset.subset_biUnion_of_mem (fun q => (b q n).support)
      (Finset.mem_univ q)).trans Finset.subset_union_left, Finset.subset_union_right⟩
  refine tendsto_apply_of_insertion hk hM hE hC0 (fun n L E hLE => ?_)
    (fun φ c L hφ hL hL0 => ?_)
  · have h := hC (fun q => b q n) (fun q => hb q n) (a n) (ha n) _ (hsupp n).1 (hsupp n).2
      (H n) (hH n) L
    exact h.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hLE _)) hC0)
  have hnc : ∀ (q : Fin N) (s r : ℕ) (ψ : ℕ → ℕ), StrictMono ψ →
      ¬ IsComparable (c ∘ ψ) (listedSystem (b q ∘ φ) s r ∘ ψ) := by
    intro q s r ψ hψ hcomp
    refine hL0 (eq_zero_of_comparable (ρ := (Λ ∘ φ) ∘ ψ) (fun n => hM _) hcomp.symm
      (fun G => ?_) (hL.comp hψ))
    have h := (hlist q s r G).comp (hφ.comp hψ).tendsto_atTop
    rw [zero_apply] at h
    exact h
  obtain ⟨ψ, hψ, hflat⟩ := exists_subseq_forall_mem Finset.univ
    (fun q ψ => ∃ κ : HorizontalSpace k, ∀ R : ℝ, 0 < R →
      Tendsto (fun n => ∫ y in closedBall (1 : Heis k) R,
        ‖gradientField hk (b q (φ (ψ n))) ((coordinateMap (c (ψ n)).1 (c (ψ n)).2).symm y) - κ‖)
        atTop (𝓝 0))
    (fun q ψ₀ hψ₀ => by
      obtain ⟨ψ', κ, hψ', hκ⟩ := exists_subseq_tendsto_flat hk (b := b q ∘ φ ∘ ψ₀)
        (fun n => hb q _) (c := c ∘ ψ₀)
        (fun s r ψ'' hψ'' => hnc q s r (ψ₀ ∘ ψ'') (hψ₀.comp hψ''))
      exact ⟨ψ', hψ', κ, hκ⟩)
    (fun q ψ₀ ψ' hψ' h => by
      obtain ⟨κ, hκ⟩ := h
      exact ⟨κ, fun R hR => (hκ R hR).comp hψ'.tendsto_atTop⟩)
  choose κ hκ using fun q => hflat q (Finset.mem_univ q)
  refine ⟨ψ, hψ, ?_⟩
  set Aκ : ℝ := 1 + ∑ q, ‖κ q‖
  have hAκ : 0 ≤ Aκ := by positivity
  obtain ⟨CL, hCL0, hCL⟩ := exists_eval_bound P hAκ
  set κc : FieldIndex k N → ℝ := fun i => inner ℝ (κ i.1) (horizontalBasis k i.2)
  have hκc : ∀ i, |κc i| ≤ Aκ := fun i => by
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [(horizontalBasis k).orthonormal.1 i.2, mul_one]
    have := Finset.single_le_sum (f := fun q => ‖κ q‖) (fun q _ => norm_nonneg _)
      (Finset.mem_univ i.1)
    simp only [Aκ]
    linarith
  set κt := MvPolynomial.eval κc P
  obtain ⟨C', hC'0, hC'⟩ := exists_polynomial_field_bound hk (P - MvPolynomial.C κt)
  set T : ℕ → Heis k ≃ₜ Heis k := fun n => coordinateMap (c (ψ n)).1 (c (ψ n)).2
  set Y : ℕ → HorizontalFields k := fun n =>
    pullback (T n).symm (H (φ (ψ n)) - κt • gradientField hk (a (φ (ψ n))))
  have hcoord : ∀ n x i, |fieldCoordinates hk (fun q => b q (φ (ψ n))) x i| ≤ Aκ := fun n x i =>
    (abs_fieldCoordinates_le hk (fun q => hb q _) x i).trans
      (le_add_of_nonneg_right (Finset.sum_nonneg fun q _ => norm_nonneg _))
  have hY : ∀ n y, Y n y = (MvPolynomial.eval (fieldCoordinates hk (fun q => b q (φ (ψ n)))
      ((T n).symm y)) P - κt) • gradientField hk (a (φ (ψ n))) ((T n).symm y) := fun n y => by
    simp only [Y, pullback_apply, sub_apply, smul_apply, hH, sub_smul]
  have hYle : ∀ n y, ‖Y n y‖ ≤ CL * ∑ i : FieldIndex k N,
      ‖gradientField hk (b i.1 (φ (ψ n))) ((T n).symm y) - κ i.1‖ := fun n y => by
    rw [hY, norm_smul, Real.norm_eq_abs]
    have h1 := norm_gradientField_le_one hk (ha (φ (ψ n))) ((T n).symm y)
    have h2 := (hCL _ κc (hcoord n ((T n).symm y)) hκc).2
    have h3 : ∑ i, |fieldCoordinates hk (fun q => b q (φ (ψ n))) ((T n).symm y) i - κc i| ≤
        ∑ i : FieldIndex k N, ‖gradientField hk (b i.1 (φ (ψ n))) ((T n).symm y) - κ i.1‖ :=
      Finset.sum_le_sum fun i _ => by
        simp only [fieldCoordinates, κc]
        rw [← inner_sub_left]
        refine (abs_real_inner_le_norm _ _).trans ?_
        rw [(horizontalBasis k).orthonormal.1 i.2, mul_one]
    calc |MvPolynomial.eval (fieldCoordinates hk (fun q => b q (φ (ψ n))) ((T n).symm y)) P -
          κt| * ‖gradientField hk (a (φ (ψ n))) ((T n).symm y)‖ ≤
          |MvPolynomial.eval (fieldCoordinates hk (fun q => b q (φ (ψ n))) ((T n).symm y)) P -
            κt| * 1 := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
      _ ≤ CL * ∑ i, |fieldCoordinates hk (fun q => b q (φ (ψ n))) ((T n).symm y) i - κc i| := by
          rw [mul_one]
          exact h2
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 hCL0
  refine ⟨κt, C', CL + |κt|, Y, fun n => a (φ (ψ n)), hC'0, fun n => ?_, fun n y => ?_,
    fun R => ?_, fun n L E hLE => ?_⟩
  · ext x
    simp only [Function.comp_apply, add_apply, Y, T, pullback_apply, Homeomorph.symm_apply_apply,
      sub_apply, sub_add_cancel]
  · rw [hY, norm_smul, Real.norm_eq_abs]
    have h1 := norm_gradientField_le_one hk (ha (φ (ψ n))) ((T n).symm y)
    have h2 := (hCL _ κc (hcoord n ((T n).symm y)) hκc).1
    calc |MvPolynomial.eval (fieldCoordinates hk (fun q => b q (φ (ψ n))) ((T n).symm y)) P -
          κt| * ‖gradientField hk (a (φ (ψ n))) ((T n).symm y)‖ ≤ (CL + |κt|) * 1 :=
          mul_le_mul ((abs_sub _ _).trans (add_le_add h2 le_rfl)) h1 (norm_nonneg _)
            (by positivity)
      _ = CL + |κt| := mul_one _
  · set R' := max R 1
    have hR' : 0 < R' := lt_of_lt_of_le one_pos (le_max_right _ _)
    have hcY : ∀ n, Continuous fun y => ‖Y n y‖ := fun n => (Y n).continuous.norm
    have hcF : ∀ n (i : FieldIndex k N), Continuous fun y =>
        ‖gradientField hk (b i.1 (φ (ψ n))) ((T n).symm y) - κ i.1‖ := fun n i =>
      (((gradientField hk (b i.1 (φ (ψ n)))).continuous.comp (T n).symm.continuous).sub
        continuous_const).norm
    have hup : Tendsto (fun n => CL * ∑ i : FieldIndex k N, ∫ y in closedBall (1 : Heis k) R',
        ‖gradientField hk (b i.1 (φ (ψ n))) ((T n).symm y) - κ i.1‖) atTop (𝓝 0) := by
      have h := (tendsto_finsetSum Finset.univ fun (i : FieldIndex k N) _ =>
        hκ i.1 R' hR').const_mul CL
      simp only [Finset.sum_const_zero, mul_zero] at h
      exact h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
      (fun n => integral_nonneg fun y => norm_nonneg _) fun n => ?_
    have hsub : closedBall (1 : Heis k) R ⊆ closedBall (1 : Heis k) R' :=
      closedBall_subset_closedBall (le_max_left _ _)
    have hint : ∀ i : FieldIndex k N, IntegrableOn (fun y =>
        ‖gradientField hk (b i.1 (φ (ψ n))) ((T n).symm y) - κ i.1‖)
        (closedBall (1 : Heis k) R') volume := fun i =>
      (hcF n i).continuousOn.integrableOn_compact (isCompact_closedBall _ _)
    calc ∫ y in closedBall (1 : Heis k) R, ‖Y n y‖ ≤ ∫ y in closedBall (1 : Heis k) R', ‖Y n y‖ :=
          setIntegral_mono_set ((hcY n).continuousOn.integrableOn_compact
            (isCompact_closedBall _ _)) (ae_of_all _ fun y => norm_nonneg _)
            (Eventually.of_forall hsub)
      _ ≤ ∫ y in closedBall (1 : Heis k) R', CL * ∑ i : FieldIndex k N,
            ‖gradientField hk (b i.1 (φ (ψ n))) ((T n).symm y) - κ i.1‖ :=
          setIntegral_mono_on ((hcY n).continuousOn.integrableOn_compact
            (isCompact_closedBall _ _)) ((integrable_finsetSum _ fun i _ => hint i).const_mul CL)
            measurableSet_closedBall fun y _ => hYle n y
      _ = CL * ∑ i : FieldIndex k N, ∫ y in closedBall (1 : Heis k) R',
            ‖gradientField hk (b i.1 (φ (ψ n))) ((T n).symm y) - κ i.1‖ := by
          rw [integral_const_mul, integral_finsetSum _ fun i _ => hint i]
  · set J := (Finset.univ.biUnion fun q => (b q (φ (ψ n))).support) ∪ (a (φ (ψ n))).support
    set G' := H (φ (ψ n)) - κt • gradientField hk (a (φ (ψ n)))
    have hG' : ∀ x, G' x = MvPolynomial.eval (fieldCoordinates hk (fun q => b q (φ (ψ n))) x)
        (P - MvPolynomial.C κt) • gradientField hk (a (φ (ψ n))) x := fun x => by
      simp only [G', sub_apply, smul_apply, hH, map_sub, MvPolynomial.eval_C, sub_smul]
    have h1 := hC' (fun q => b q (φ (ψ n))) (fun q => hb q _) (a (φ (ψ n))) (ha _) J
      (hsupp (φ (ψ n))).1 (hsupp (φ (ψ n))).2 G' hG' (pushforward (T n).symm L)
    rw [auxiliaryEnergy_coordinateMap_symm] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hLE _)) hC'0)

end

end B0197
