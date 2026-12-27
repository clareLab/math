module

public import B0077.Measurement.Basis
public import B0077.ProductBasis.Entropy

@[expose] public section

namespace B0077

open Matrix Real

section Vectors

variable {κ : Type*} [Fintype κ]

theorem eq_zero_of_re_star_dotProduct_self {y : κ → ℂ} (h : (star y ⬝ᵥ y).re = 0) : y = 0 := by
  rw [star_dotProduct_self_eq, Complex.ofReal_re] at h
  funext x
  have hx := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => sq_nonneg ‖y x‖)).mp h x
    (Finset.mem_univ x)
  simpa using hx

theorem star_normalizedVector_dotProduct {y : κ → ℂ} (h : (star y ⬝ᵥ y).re ≠ 0) :
    star (normalizedVector y) ⬝ᵥ normalizedVector y = 1 := by
  have e := star_dotProduct_self_eq_re y
  have h0 := re_star_dotProduct_self_nonneg y
  rw [normalizedVector, star_smul, smul_dotProduct, dotProduct_smul]
  generalize (star y ⬝ᵥ y).re = r at e h h0 ⊢
  rw [e, star_ofReal, smul_eq_mul, smul_eq_mul]
  have h1 := inv_sqrt_mul_inv_sqrt_mul (lt_of_le_of_ne h0 (Ne.symm h))
  exact_mod_cast h1

theorem smul_normalizedVector {y : κ → ℂ} (h : (star y ⬝ᵥ y).re ≠ 0) :
    ((Real.sqrt (star y ⬝ᵥ y).re : ℝ) : ℂ) • normalizedVector y = y := by
  have hs : Real.sqrt (star y ⬝ᵥ y).re ≠ 0 :=
    Real.sqrt_ne_zero'.mpr (lt_of_le_of_ne (re_star_dotProduct_self_nonneg y) (Ne.symm h))
  rw [normalizedVector, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hs, Complex.ofReal_one,
    one_smul]

theorem norm_sq_dotProduct_eq (w y : κ → ℂ) (h : (star y ⬝ᵥ y).re ≠ 0) :
    ‖w ⬝ᵥ y‖ ^ 2 = (star y ⬝ᵥ y).re * ‖w ⬝ᵥ normalizedVector y‖ ^ 2 := by
  calc ‖w ⬝ᵥ y‖ ^ 2 = ‖w ⬝ᵥ (((Real.sqrt (star y ⬝ᵥ y).re : ℝ) : ℂ) • normalizedVector y)‖ ^ 2 := by
        rw [smul_normalizedVector h]
    _ = _ := by
        rw [dotProduct_smul, smul_eq_mul, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
          sq_abs, Real.sq_sqrt (re_star_dotProduct_self_nonneg y)]

theorem sum_negMulLog_mul_eq {Z Y : Type*} [Fintype Z] [Fintype Y] (p : Z → ℝ) (q : Z → Y → ℝ)
    (hq : ∀ z, ∑ y, q z y = 1) :
    ∑ z, ∑ y, negMulLog (p z * q z y) =
      ∑ z, negMulLog (p z) + ∑ z, p z * ∑ y, negMulLog (q z y) := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp only [negMulLog_mul, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hq z,
    one_mul]

end Vectors

theorem averageEntanglementEntropy_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] {D : ι → ℕ}
    (y : (∀ i, Fin (D i)) → ℂ) (hy : star y ⬝ᵥ y = 1) : 0 ≤ averageEntanglementEntropy y :=
  div_nonneg (Finset.sum_nonneg fun A _ => vonNeumannEntropy_nonneg (posSemidef_reducedState y A)
    (by rw [trace_reducedState, hy])) (by positivity)

section Cons

variable {m : ℕ} {D : Fin (m + 1) → ℕ}

theorem dotProduct_productVector_cons (b c : Fin (D 0) → ℂ)
    (v w : ∀ i : Fin m, Fin (D i.succ) → ℂ) :
    star (productVector (D := D) (Fin.cons b v)) ⬝ᵥ productVector (D := D) (Fin.cons c w) =
      (star b ⬝ᵥ c) * (star (productVector v) ⬝ᵥ productVector w) := by
  rw [dotProduct_productVector, dotProduct_productVector, Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]

theorem star_productVector_cons_dotProduct (B : Matrix (Fin (D 0)) (Fin (D 0)) ℂ) (z : Fin (D 0))
    (v : ∀ i : Fin m, Fin (D i.succ) → ℂ) (ψ : (∀ i, Fin (D i)) → ℂ) :
    star (productVector (D := D) (Fin.cons (fun a => B a z) v)) ⬝ᵥ ψ =
      star (productVector v) ⬝ᵥ postMeasurementVector ψ B z := by
  calc _ = ∑ x, ∑ w, star (productVector (D := D) (Fin.cons (fun a => B a z) v) (Fin.cons x w)) *
        ψ (Fin.cons x w) := by
        rw [dotProduct, ← (Fin.consEquiv (fun i => Fin (D i))).sum_comp, Fintype.sum_prod_type]
        rfl
    _ = ∑ x, ∑ w, star (productVector v w) * (star (B x z) * ψ (Fin.cons x w)) := by
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun w _ => ?_
        simp only [productVector, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, star_mul']
        ring
    _ = _ := by
        simp only [dotProduct, postMeasurementVector, Pi.star_apply, Finset.mul_sum]
        exact Finset.sum_comm

theorem orthonormal_cons (B : Matrix (Fin (D 0)) (Fin (D 0)) ℂ) (hB : B * Bᴴ = 1)
    (u : Fin (D 0) → (∀ i : Fin m, Fin (D i.succ)) → ∀ i : Fin m, Fin (D i.succ) → ℂ)
    (hu : ∀ z x y, star (productVector (u z x)) ⬝ᵥ productVector (u z y) =
      if x = y then 1 else 0) (x y : ∀ i, Fin (D i)) :
    star (productVector (D := D) (Fin.cons (fun a => B a (x 0)) (u (x 0) (Fin.tail x)))) ⬝ᵥ
        productVector (D := D) (Fin.cons (fun a => B a (y 0)) (u (y 0) (Fin.tail y))) =
      if x = y then 1 else 0 := by
  rw [dotProduct_productVector_cons]
  have hBB : Bᴴ * B = 1 := mul_eq_one_comm.mp hB
  have hcol : star (fun a => B a (x 0)) ⬝ᵥ (fun a => B a (y 0)) =
      if x 0 = y 0 then 1 else 0 := by
    have h := congrFun (congrFun hBB (x 0)) (y 0)
    simpa [Matrix.mul_apply, Matrix.one_apply, dotProduct] using h
  rw [hcol]
  by_cases h0 : x 0 = y 0
  · rw [ite_eq_left h0, one_mul, h0, hu (y 0)]
    by_cases ht : Fin.tail x = Fin.tail y
    · have hxy : x = y := by
        rw [← Fin.cons_self_tail x, ← Fin.cons_self_tail y, h0, ht]
      rw [ite_eq_left ht, ite_eq_left hxy]
    · have hxy : x ≠ y := fun h => ht (congrArg Fin.tail h)
      rw [ite_eq_right ht, ite_eq_right hxy]
  · have hxy : x ≠ y := fun h => h0 (congrFun h 0)
    rw [ite_eq_right h0, zero_mul, ite_eq_right hxy]

end Cons

theorem exists_productBasis {d : ℕ} (hd : 2 ≤ d) (m : ℕ) :
    ∀ D : Fin m → ℕ, (∀ i, 1 ≤ D i ∧ D i ≤ d) → ∀ ψ : (∀ i, Fin (D i)) → ℂ, star ψ ⬝ᵥ ψ = 1 →
      ∃ u : (∀ i, Fin (D i)) → ∀ i, Fin (D i) → ℂ,
        (∀ x y, star (productVector (u x)) ⬝ᵥ productVector (u y) = if x = y then 1 else 0) ∧
        ∑ x, negMulLog (‖star (productVector (u x)) ⬝ᵥ ψ‖ ^ 2) ≤
          m * truncatedQaryEntropy d (500 * averageEntanglementEntropy ψ / m) := by
  induction m with
  | zero =>
    intro D _ ψ hψ
    have hpv : ∀ v : ∀ i : Fin 0, Fin (D i) → ℂ, productVector v = fun _ => 1 := fun v => by
      funext w
      simp [productVector]
    refine ⟨fun _ i => i.elim0, fun x y => ?_, ?_⟩
    · have hxy : x = y := Subsingleton.elim x y
      subst hxy
      simp [hpv, dotProduct]
    · have h2 : ∑ x, ‖ψ x‖ ^ 2 = 1 := by
        have h1 := star_dotProduct_self_eq ψ
        rw [hψ] at h1
        exact_mod_cast h1.symm
      rw [Fintype.sum_unique] at h2
      have hc : ∀ v : ∀ i : Fin 0, Fin (D i) → ℂ, ‖star (productVector v) ⬝ᵥ ψ‖ ^ 2 = 1 := by
        intro v
        have e : star (productVector v) ⬝ᵥ ψ = ψ default := by
          simp [hpv, dotProduct]
        rw [e, h2]
      simp [hc]
  | succ m ih =>
    intro D hD ψ hψ
    obtain ⟨B, hB, z₁, hz₁⟩ := exists_siteBasis hψ (hD 0).1
    obtain ⟨e₀, he₀⟩ : ∃ e₀ : (∀ i : Fin m, Fin (D i.succ)) → ℂ, star e₀ ⬝ᵥ e₀ = 1 :=
      ⟨Pi.single (fun i => ⟨0, (hD i.succ).1⟩) 1, by simp⟩
    obtain ⟨φ, hφdef⟩ : ∃ φ : Fin (D 0) → (∀ i : Fin m, Fin (D i.succ)) → ℂ, ∀ z,
        φ z = if measurementProbability ψ B z = 0 then e₀ else
          normalizedVector (postMeasurementVector ψ B z) := ⟨_, fun z => rfl⟩
    have hφ : ∀ z, star (φ z) ⬝ᵥ φ z = 1 := fun z => by
      rw [hφdef]
      split_ifs with h
      · exact he₀
      · exact star_normalizedVector_dotProduct h
    choose u hu₁ hu₂ using fun z => ih (fun i => D i.succ) (fun i => hD i.succ) (φ z) (hφ z)
    refine ⟨fun x => Fin.cons (fun a => B a (x 0)) (u (x 0) (Fin.tail x)),
      fun x y => orthonormal_cons B hB u hu₁ x y, ?_⟩
    have hmp0 : ∀ z, 0 ≤ measurementProbability ψ B z := fun z =>
      re_star_dotProduct_self_nonneg _
    have hmp1 : ∑ z, measurementProbability ψ B z = 1 :=
      sum_star_postMeasurementVector_dotProduct ψ hψ B hB
    have hcoef : ∀ z y, ‖star (productVector (D := D) (Fin.cons (fun a => B a z) (u z y))) ⬝ᵥ
        ψ‖ ^ 2 = measurementProbability ψ B z * ‖star (productVector (u z y)) ⬝ᵥ φ z‖ ^ 2 := by
      intro z y
      rw [star_productVector_cons_dotProduct]
      by_cases h : measurementProbability ψ B z = 0
      · rw [eq_zero_of_re_star_dotProduct_self h, h]
        simp
      · rw [hφdef, ite_eq_right h]
        exact norm_sq_dotProduct_eq _ _ h
    have hq : ∀ z, ∑ y, ‖star (productVector (u z y)) ⬝ᵥ φ z‖ ^ 2 = 1 := fun z => by
      have h := sum_norm_sq_inner_eq (fun y => productVector (u z y)) (hu₁ z) (φ z)
      rw [hφ z] at h
      exact_mod_cast h
    have hE0 : ∀ z, 0 ≤ averageEntanglementEntropy (φ z) := fun z =>
      averageEntanglementEntropy_nonneg _ (hφ z)
    have hS : ∑ z, measurementProbability ψ B z * averageEntanglementEntropy (φ z) =
        ∑ z, measurementProbability ψ B z *
          averageEntanglementEntropy (normalizedVector (postMeasurementVector ψ B z)) := by
      refine Finset.sum_congr rfl fun z _ => ?_
      by_cases h : measurementProbability ψ B z = 0
      · rw [h, zero_mul, zero_mul]
      · rw [hφdef, ite_eq_right h]
    have hS0 : 0 ≤ ∑ z, measurementProbability ψ B z * averageEntanglementEntropy (φ z) :=
      Finset.sum_nonneg fun z _ => mul_nonneg (hmp0 z) (hE0 z)
    have ht0 : 0 ≤ 1 - measurementProbability ψ B z₁ := by
      have h := Finset.single_le_sum (fun z _ => hmp0 z) (Finset.mem_univ z₁)
      linarith
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have hJ := (concaveOn_truncatedQaryEntropy hd).le_map_sum (t := Finset.univ)
      (w := fun z => measurementProbability ψ B z)
      (p := fun z => 500 * averageEntanglementEntropy (φ z) / m) (fun z _ => hmp0 z) hmp1
      (fun z _ => Set.mem_Ici.mpr (div_nonneg (mul_nonneg (by norm_num) (hE0 z)) hm0))
    simp only [smul_eq_mul] at hJ
    have e1 : ∑ z, measurementProbability ψ B z * (500 * averageEntanglementEntropy (φ z) / m) =
        500 * (∑ z, measurementProbability ψ B z * averageEntanglementEntropy (φ z)) / m := by
      rw [Finset.mul_sum, Finset.sum_div]
      exact Finset.sum_congr rfl fun z _ => by ring
    rw [e1] at hJ
    have hEψ := averageEntanglementEntropy_nonneg ψ hψ
    have hcard : Fintype.card (Fin (D 0)) ≤ d := by
      rw [Fintype.card_fin]
      exact (hD 0).2
    calc _ = ∑ z, ∑ y, negMulLog (measurementProbability ψ B z *
          ‖star (productVector (u z y)) ⬝ᵥ φ z‖ ^ 2) := by
          rw [← (Fin.consEquiv (fun i => Fin (D i))).sum_comp, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun y _ => ?_
          rw [← hcoef z y]
          rfl
      _ = ∑ z, negMulLog (measurementProbability ψ B z) + ∑ z, measurementProbability ψ B z *
          ∑ y, negMulLog (‖star (productVector (u z y)) ⬝ᵥ φ z‖ ^ 2) :=
          sum_negMulLog_mul_eq _ _ hq
      _ ≤ truncatedQaryEntropy d (1 - measurementProbability ψ B z₁) +
          ∑ z, measurementProbability ψ B z *
            (m * truncatedQaryEntropy d (500 * averageEntanglementEntropy (φ z) / m)) :=
          add_le_add (sum_negMulLog_le_truncatedQaryEntropy hd hcard _ hmp0 hmp1 z₁)
            (Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hu₂ z) (hmp0 z))
      _ ≤ truncatedQaryEntropy d (1 - measurementProbability ψ B z₁) +
          m * truncatedQaryEntropy d
            (500 * (∑ z, measurementProbability ψ B z * averageEntanglementEntropy (φ z)) / m) := by
          refine add_le_add le_rfl ?_
          have e2 : ∑ z, measurementProbability ψ B z *
              (m * truncatedQaryEntropy d (500 * averageEntanglementEntropy (φ z) / m)) =
              m * ∑ z, measurementProbability ψ B z *
                truncatedQaryEntropy d (500 * averageEntanglementEntropy (φ z) / m) := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun z _ => by ring
          rw [e2]
          exact mul_le_mul_of_nonneg_left hJ hm0
      _ ≤ (m + 1) * truncatedQaryEntropy d ((1 - measurementProbability ψ B z₁ +
          500 * ∑ z, measurementProbability ψ B z * averageEntanglementEntropy (φ z)) / (m + 1)) :=
          add_mul_truncatedQaryEntropy_le hd m ht0 (by linarith)
      _ ≤ (m + 1) * truncatedQaryEntropy d (500 * averageEntanglementEntropy ψ / (m + 1)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          refine monotoneOn_truncatedQaryEntropy hd
            (Set.mem_Ici.mpr (div_nonneg (by linarith) (by positivity)))
            (Set.mem_Ici.mpr (div_nonneg (by linarith) (by positivity))) ?_
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          rw [hS]
          linarith
      _ = _ := by norm_cast

theorem productBasisEntropyBound : Statements.ProductBasisEntropyBound := by
  intro n d _ hd D hD ψ hψ
  obtain ⟨u, hu, hH⟩ := exists_productBasis hd n D hD ψ hψ
  refine ⟨u, hu, ?_⟩
  rw [truncatedQaryEntropy, qaryEntropy_eq] at hH
  push_cast at hH
  generalize min (1 - 1 / (d : ℝ)) (500 * averageEntanglementEntropy ψ / n) = α at hH ⊢
  have hl := Real.log_pos one_lt_two
  rw [shannonEntropy, ← Finset.sum_div, div_le_iff₀ hl, Real.logb]
  have e : (n : ℝ) * (Real.binEntropy α / Real.log 2 +
      α * (Real.log ((d : ℝ) - 1) / Real.log 2)) * Real.log 2 =
        n * (α * Real.log ((d : ℝ) - 1) + Real.binEntropy α) := by
    rw [mul_assoc, add_mul, div_mul_cancel₀ _ hl.ne', mul_assoc α, div_mul_cancel₀ _ hl.ne',
      add_comm]
  rw [e]
  exact hH

end B0077
