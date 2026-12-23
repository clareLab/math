module

public import B0077.Choi.Approximation
public import B0077.ProductBasis.Approximation

@[expose] public section

namespace B0077

open Matrix Finset

variable {n q : ℕ}

theorem disjSum_map_sumCongr (K J : Finset (Fin n)) (σ τ : Equiv.Perm (Fin n)) :
    (K.disjSum J).map (Equiv.sumCongr σ τ).toEmbedding =
      (K.map σ.toEmbedding).disjSum (J.map τ.toEmbedding) := by
  ext x
  cases x <;> simp [Finset.mem_map_equiv]

theorem vonNeumannEntropy_choiVector_permutationOperator_mul (σ : Equiv.Perm (Fin n))
    (A : Matrix (Fin n → Fin q) (Fin n → Fin q) ℂ) (K J : Finset (Fin n)) :
    vonNeumannEntropy (reducedState (D := fun _ => q) (choiVector (permutationOperator σ * A))
      (K.disjSum (J.map σ.toEmbedding))) =
        vonNeumannEntropy (reducedState (D := fun _ => q) (choiVector A) (K.disjSum J)) := by
  rw [choiVector_permutationOperator_mul_eq_comp, vonNeumannEntropy_reducedState_comp,
    Equiv.sumCongr_symm,
    disjSum_map_sumCongr]
  have hK : K.map (Equiv.refl (Fin n)).symm.toEmbedding = K := by
    ext i
    simp
  have hJ : (J.map σ.toEmbedding).map σ.symm.toEmbedding = J := by
    ext i
    simp [Finset.mem_map_equiv]
  rw [hK, hJ]

theorem pairVector_smul (a : ℂ) (A : Matrix (Fin n → Fin q) (Fin n → Fin q) ℂ) :
    pairVector (a • A) = a • pairVector A := by
  funext z
  simp [pairVector, choiVector, mul_div_assoc]

theorem sqrt_pow_eq (x : ℝ) (hx : 0 ≤ x) (n : ℕ) : Real.sqrt x ^ n = Real.sqrt (x ^ n) := by
  rw [show x ^ n = (Real.sqrt x ^ n) ^ 2 by rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt hx],
    Real.sqrt_sq (pow_nonneg (Real.sqrt_nonneg _) n)]

theorem iInf_vonNeumannEntropy_choiVector_le (hq : 0 < q)
    {U : Matrix (Fin n → Fin q) (Fin n → Fin q) ℂ} (hU : U ∈ unitaryGroup (Fin n → Fin q) ℂ)
    (π : Equiv.Perm (Fin n)) {M : ℕ} (c : Fin M → ℂ)
    (V : Fin M → Fin n → Matrix (Fin q) (Fin q) ℂ) (I : Finset (Fin n)) :
    ⨅ J : Finset (Fin n), vonNeumannEntropy (reducedState (D := fun _ => q) (choiVector U)
      (I.disjSum J)) ≤ 1 + Real.logb 2 M + (frobeniusNorm (U - permutationOperator π *
        ∑ a, c a • productOperator (V a)) / Real.sqrt (q ^ n)) ^ 2 * (2 * n * Real.logb 2 q) := by
  set U' := permutationOperator π⁻¹ * U
  have hU' : U' ∈ unitaryGroup (Fin n → Fin q) ℂ :=
    Submonoid.mul_mem _ (permutationOperator_mem_unitaryGroup _) hU
  have hUU' : permutationOperator π * U' = U :=
    permutationOperator_mul_permutationOperator_inv_mul π U
  set Y := ∑ a, c a • productOperator (V a) with hYdef
  have h1 : ⨅ J : Finset (Fin n), vonNeumannEntropy (reducedState (D := fun _ => q)
      (choiVector U) (I.disjSum J)) ≤ vonNeumannEntropy (reducedState (D := fun _ => q)
        (choiVector U) (I.disjSum (I.map π.toEmbedding))) :=
    ciInf_le (Set.finite_range _).bddBelow _
  have h2 := vonNeumannEntropy_choiVector_permutationOperator_mul π U' I I
  rw [hUU'] at h2
  have hf : SchmidtRankLE I (fun w : Fin n → Fin q × Fin q =>
      ∑ a, c a * ∏ i, V a i (w i).1 (w i).2) (M * 1) :=
    SchmidtRankLE.sum fun a =>
      (SchmidtRankLE.prod_apply (fun i (p : Fin q × Fin q) => V a i p.1 p.2)).const_mul (c a)
  have hY : ∀ y x, Y y x = (fun w : Fin n → Fin q × Fin q =>
      ∑ a, c a * ∏ i, V a i (w i).1 (w i).2) (pairConfiguration y x) := fun y x => by
    simp [hYdef, productOperator, pairConfiguration, Matrix.sum_apply]
  have h3 := vonNeumannEntropy_choiVector_le hq U' Y (choiVector_norm hq hU') I hf hY
  have hfr : frobeniusNorm (U' - Y) = frobeniusNorm (U - permutationOperator π * Y) := by
    rw [← frobeniusNorm_permutationOperator_mul π (U' - Y), Matrix.mul_sub, hUU']
  rw [hfr, mul_one] at h3
  rw [h2] at h1
  exact h1.trans h3

theorem exists_unitary_approximation (hq : 2 ≤ q) (hn : 0 < n)
    {U : Matrix (Fin n → Fin q) (Fin n → Fin q) ℂ} (hU : U ∈ unitaryGroup (Fin n → Fin q) ℂ) :
    ∃ (σ : Equiv.Perm (Fin n)) (M : ℕ) (c : Fin M → ℂ)
      (V : Fin M → Fin n → Matrix (Fin q) (Fin q) ℂ) (H : ℝ),
      (∀ a i, V a i ∈ unitaryGroup (Fin q) ℂ) ∧ 0 ≤ H ∧
      H ≤ n * truncatedQaryEntropy (q * q) (500 * (312 * ((∑ I : Finset (Fin n),
        ⨅ J : Finset (Fin n), vonNeumannEntropy (reducedState (D := fun _ => q) (choiVector U)
          (I.disjSum J))) / 2 ^ n)) / n) ∧
      (M : ℝ) ≤ n * Real.exp (n * Real.sqrt (H / n + 1 / n) +
          Real.sqrt (n * q * (n * Real.sqrt (H / n + 1 / n)))) ^ 2 + 2 ∧
      ∑ a, ‖c a‖ ≤ Real.exp (n * Real.sqrt (H / n + 1 / n) +
          Real.sqrt (n * q * (n * Real.sqrt (H / n + 1 / n)))) ∧
      frobeniusNorm (U - permutationOperator σ * ∑ a, c a • productOperator (V a)) /
          Real.sqrt (q ^ n) ≤ Real.sqrt (Real.sqrt (H / n)) + Real.sqrt (1 / n) := by
  have hq0 : 0 < q := by omega
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq0
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨σ, hσ⟩ := exists_perm_vonNeumannEntropy_choiVector_le hq hU
  set e := (∑ I : Finset (Fin n), ⨅ J : Finset (Fin n), vonNeumannEntropy
    (reducedState (D := fun _ => q) (choiVector U) (I.disjSum J))) / 2 ^ n with he
  set U' := permutationOperator σ⁻¹ * U
  have hU' : U' ∈ unitaryGroup (Fin n → Fin q) ℂ :=
    Submonoid.mul_mem _ (permutationOperator_mem_unitaryGroup _) hU
  have hUU' : permutationOperator σ * U' = U :=
    permutationOperator_mul_permutationOperator_inv_mul σ U
  set ψ : (Fin n → Fin (q * q)) → ℂ := pairVector U' with hψdef
  have hψ : star ψ ⬝ᵥ ψ = 1 := by
    have h1 := star_pairVector_dotProduct U' U'
    rw [← star_choiVector_dotProduct, choiVector_norm hq0 hU'] at h1
    exact h1
  have hE : averageEntanglementEntropy (D := fun _ : Fin n => q * q) ψ ≤ 312 * e := by
    rw [hψdef, averageEntanglementEntropy_pairVector]
    have hK : ∀ K : Finset (Fin n), vonNeumannEntropy (reducedState (D := fun _ => q)
        (choiVector U') (K.disjSum K)) ≤ 312 * e := fun K => by
      have h := vonNeumannEntropy_choiVector_permutationOperator_mul σ U' K K
      rw [hUU'] at h
      rw [← h]
      exact hσ K
    calc (∑ K : Finset (Fin n), vonNeumannEntropy (reducedState (D := fun _ => q)
          (choiVector U') (K.disjSum K))) / 2 ^ n
        ≤ (∑ _K : Finset (Fin n), 312 * e) / 2 ^ n :=
          div_le_div_of_nonneg_right (sum_le_sum fun K _ => hK K) (by positivity)
      _ = 312 * e := by
          rw [sum_const, card_univ, Fintype.card_finset, Fintype.card_fin, nsmul_eq_mul]
          push_cast
          field_simp
  have hd : 2 ≤ q * q := by nlinarith
  obtain ⟨v, hv₁, hv₂⟩ := exists_productBasis hd n (fun _ => q * q)
    (fun _ => ⟨by nlinarith, le_rfl⟩) ψ hψ
  set p : (Fin n → Fin (q * q)) → ℝ :=
    fun x => ‖star (productVector (D := fun _ => q * q) (v x)) ⬝ᵥ ψ‖ ^ 2 with hpdef
  set H := ∑ x, Real.negMulLog (p x)
  have hp0 : ∀ x, 0 ≤ p x := fun x => sq_nonneg _
  have hp1 : ∑ x, p x = 1 := by
    have e1 := sum_norm_sq_inner_eq (fun x => productVector (D := fun _ => q * q) (v x)) hv₁ ψ
    rw [hψ] at e1
    exact_mod_cast e1
  have hp1' : ∀ x, p x ≤ 1 := fun x => by
    rw [← hp1]
    exact single_le_sum (fun y _ => hp0 y) (mem_univ x)
  have hH0 : 0 ≤ H := sum_nonneg fun x _ => Real.negMulLog_nonneg (hp0 x) (hp1' x)
  have hE0 := averageEntanglementEntropy_nonneg ψ hψ
  have hHle : H ≤ n * truncatedQaryEntropy (q * q) (500 * (312 * e) / n) := by
    refine hv₂.trans (mul_le_mul_of_nonneg_left ?_ hn'.le)
    have ha : 0 ≤ 500 * averageEntanglementEntropy (D := fun _ : Fin n => q * q) ψ / n := by
      positivity
    have hab : 500 * averageEntanglementEntropy (D := fun _ : Fin n => q * q) ψ / n ≤
        500 * (312 * e) / n := by gcongr
    exact monotoneOn_truncatedQaryEntropy hd ha (ha.trans hab) hab
  set h := (n : ℝ) * Real.sqrt (H / n + 1 / n) with hhdef
  have hh : 0 < h := by
    refine mul_pos hn' (Real.sqrt_pos.mpr ?_)
    have := div_nonneg hH0 hn'.le
    have := one_div_pos.mpr hn'
    linarith
  set L := univ.filter (fun x => Real.exp (-h) ≤ p x) with hLdef
  have hLcard : (L.card : ℝ) ≤ Real.exp h := card_filter_le_exp p hp0 hp1 h
  have htail : ∑ x ∈ univ.filter (fun x => ¬ Real.exp (-h) ≤ p x), p x ≤
      Real.sqrt (H / n) := by
    refine (sum_filter_le_div p hp0 hp1' hh).trans ?_
    rw [div_le_iff₀ hh]
    have ha0 : 0 ≤ H / n := div_nonneg hH0 hn'.le
    have hs1 := Real.mul_self_sqrt ha0
    have hs2 : Real.sqrt (H / n) ≤ Real.sqrt (H / n + 1 / n) :=
      Real.sqrt_le_sqrt (by have := one_div_pos.mpr hn'; linarith)
    have hs3 := mul_le_mul_of_nonneg_left hs2 (Real.sqrt_nonneg (H / n))
    have eH : H = n * (H / n) := by field_simp
    calc H = n * (Real.sqrt (H / n) * Real.sqrt (H / n)) := by rw [hs1]; exact eH
      _ ≤ n * (Real.sqrt (H / n) * Real.sqrt (H / n + 1 / n)) :=
          mul_le_mul_of_nonneg_left hs3 hn'.le
      _ = Real.sqrt (H / n) * h := by rw [hhdef]; ring
  set N : (Fin n → Fin (q * q)) → Fin n → ℝ := fun x i => ∑ a, ‖v x i a‖ ^ 2 with hNdef
  have hN0 : ∀ x i, 0 ≤ N x i := fun x i => sum_nonneg fun a _ => sq_nonneg _
  have hNprod : ∀ x, ∏ i, N x i = 1 := fun x => by
    have h1 : star (productVector (D := fun _ => q * q) (v x)) ⬝ᵥ productVector (v x) = 1 := by
      simpa using hv₁ x x
    rw [star_dotProduct_self_eq] at h1
    have h2 : ∑ z, ‖productVector (D := fun _ => q * q) (v x) z‖ ^ 2 = ∏ i, N x i := by
      simp only [hNdef, productVector, norm_prod, ← Finset.prod_pow]
      exact (Fintype.prod_sum (fun i a => ‖v x i a‖ ^ 2)).symm
    rw [h2] at h1
    exact_mod_cast h1
  have hNpos : ∀ x i, 0 < N x i := fun x i => (hN0 x i).lt_of_ne fun h0 => by
    have := prod_eq_zero (mem_univ i) h0.symm (f := N x)
    rw [hNprod] at this
    exact one_ne_zero this
  set W : (Fin n → Fin (q * q)) → Fin n → Matrix (Fin q) (Fin q) ℂ :=
    fun x i => ((Real.sqrt q / Real.sqrt (N x i) : ℝ) : ℂ) • pairMatrix (v x i) with hWdef
  have hW : ∀ x i, ∑ y, ∑ z, ‖W x i y z‖ ^ 2 = q := fun x i => by
    simp only [hWdef, Matrix.smul_apply, smul_eq_mul, norm_mul, mul_pow, ← Finset.mul_sum,
      sum_norm_sq_pairMatrix, Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow,
      Real.sq_sqrt hq'.le, Real.sq_sqrt (hN0 x i)]
    have := (hNpos x i).ne'
    field_simp
    rfl
  have hu : ∀ x, productVector (D := fun _ => q * q) (v x) = pairVector (productOperator (W x)) :=
    fun x => by
      rw [productVector_eq_pairVector hq0 (v x)]
      have hs1 : ∏ i, Real.sqrt (N x i) = 1 := by
        have h2 : (∏ i, Real.sqrt (N x i)) ^ 2 = 1 := by
          rw [← Finset.prod_pow]
          simp only [Real.sq_sqrt (hN0 x _)]
          exact hNprod x
        have h0 : 0 ≤ ∏ i, Real.sqrt (N x i) := prod_nonneg fun i _ => Real.sqrt_nonneg _
        nlinarith
      have hP : productOperator (W x) = ((Real.sqrt ((q : ℝ) ^ n) : ℝ) : ℂ) •
          productOperator (fun i => pairMatrix (v x i)) := by
        simp only [hWdef]
        rw [productOperator_smul]
        congr 1
        rw [← Complex.ofReal_prod, prod_div_distrib, hs1, div_one, prod_const, card_univ,
          Fintype.card_fin, sqrt_pow_eq _ hq'.le]
      rw [hP, pairVector_smul]
  set c : (Fin n → Fin (q * q)) → ℂ :=
    fun x => star (productVector (D := fun _ => q * q) (v x)) ⬝ᵥ ψ with hcdef
  have hcP : ∀ x, c x = (∑ y, ∑ z, star (productOperator (W x) y z) * U' y z) / (q : ℂ) ^ n :=
    fun x => by
      simp only [hcdef]
      rw [hu x, hψdef, star_pairVector_dotProduct]
  have hfac : ∀ x ∈ L, ∃ (T : ℝ) (V : (Fin n → Fin 2) → Fin n → Matrix (Fin q) (Fin q) ℂ),
      (∀ b i, V b i ∈ unitaryGroup (Fin q) ℂ) ∧ 0 < T ∧
        T ≤ Real.exp (Real.sqrt (n * q * h)) ∧
        productOperator (W x) = ((T / 2 ^ n : ℝ) : ℂ) • ∑ b, productOperator (V b) :=
    fun x hx => exists_productOperator_eq_sum hq0 (hW x) hU' (by
      rw [← hcP x]
      exact (mem_filter.mp hx).2)
  choose! T V hV hT0 hT hPx using hfac
  have hcne : ∀ x ∈ L, c x ≠ 0 := fun x hx h0 => by
    have h1 := (mem_filter.mp hx).2
    have h2 : p x = 0 := by simp only [hpdef]; rw [show star _ ⬝ᵥ ψ = c x from rfl, h0]; simp
    linarith [Real.exp_pos (-h)]
  have hc1 : ∀ x, ‖c x‖ ≤ 1 := fun x => by
    have h1 := hp1' x
    have h0 := norm_nonneg (c x)
    have : ‖c x‖ ^ 2 ≤ 1 := h1
    nlinarith
  obtain ⟨M, c', V', hV', hM, hc', hfrob⟩ :=
    exists_sum_productOperator_approximation hq0 hn L c T V hcne hT0 hV
  set Φ := ∑ x ∈ L, c x • productOperator (W x) with hΦdef
  have hΦ : Φ = ∑ x ∈ L, c x • (((T x / 2 ^ n : ℝ) : ℂ) • ∑ b, productOperator (V x b)) :=
    Finset.sum_congr rfl fun x hx => by rw [hPx x hx]
  rw [← hΦ] at hfrob
  have hsq : Real.sqrt (q ^ n) = Real.sqrt ((q : ℝ) ^ n) := rfl
  have hsqpos : 0 < Real.sqrt ((q : ℝ) ^ n) := Real.sqrt_pos.mpr (by positivity)
  have hres : frobeniusNorm (U' - Φ) / Real.sqrt ((q : ℝ) ^ n) ≤ Real.sqrt (Real.sqrt (H / n)) := by
    have hvec : ψ - ∑ x ∈ L, (star (productVector (D := fun _ => q * q) (v x)) ⬝ᵥ ψ) •
        productVector (D := fun _ => q * q) (v x) = pairVector (U' - Φ) := by
      rw [pairVector_sub, hΦdef, pairVector_sum_smul, hψdef]
      refine congrArg _ (Finset.sum_congr rfl fun x _ => ?_)
      rw [← hu x]
    rw [← euclideanNorm_pairVector, ← hvec]
    have e1 := star_sub_sum_dotProduct (fun x => productVector (D := fun _ => q * q) (v x)) hv₁
      ψ L
    rw [star_dotProduct_self_eq, hψ] at e1
    have e2 : ∀ x, star (star (productVector (D := fun _ => q * q) (v x)) ⬝ᵥ ψ) *
        (star (productVector (D := fun _ => q * q) (v x)) ⬝ᵥ ψ) = ((p x : ℝ) : ℂ) := fun x => by
      rw [star_mul_self_eq]
    simp only [e2] at e1
    have e3 : ∑ w, ‖(ψ - ∑ x ∈ L, (star (productVector (D := fun _ => q * q) (v x)) ⬝ᵥ ψ) •
        productVector (D := fun _ => q * q) (v x)) w‖ ^ 2 = 1 - ∑ x ∈ L, p x := by
      exact_mod_cast e1
    have hs := Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun x => Real.exp (-h) ≤ p x) p
    rw [hp1] at hs
    unfold euclideanNorm
    refine Real.sqrt_le_sqrt ?_
    rw [e3]
    simp only [hLdef] at *
    linarith
  have hS : ∑ x ∈ L, ‖c x‖ * T x ≤ Real.exp (h + Real.sqrt (n * q * h)) := by
    calc ∑ x ∈ L, ‖c x‖ * T x ≤ ∑ _x ∈ L, Real.exp (Real.sqrt (n * q * h)) :=
          sum_le_sum fun x hx => by
            have := hT x hx
            have := hT0 x hx
            nlinarith [hc1 x, norm_nonneg (c x)]
      _ = L.card * Real.exp (Real.sqrt (n * q * h)) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ Real.exp h * Real.exp (Real.sqrt (n * q * h)) :=
          mul_le_mul_of_nonneg_right hLcard (Real.exp_pos _).le
      _ = Real.exp (h + Real.sqrt (n * q * h)) := (Real.exp_add _ _).symm
  have hS0 : 0 ≤ ∑ x ∈ L, ‖c x‖ * T x :=
    sum_nonneg fun x hx => mul_nonneg (norm_nonneg _) (hT0 x hx).le
  refine ⟨σ, M, c', V', H, hV', hH0, hHle, ?_, hc'.trans hS, ?_⟩
  · refine hM.trans ?_
    have := pow_le_pow_left₀ hS0 hS 2
    nlinarith
  · have hsamp : frobeniusNorm (Φ - ∑ a, c' a • productOperator (V' a)) /
        Real.sqrt ((q : ℝ) ^ n) ≤ Real.sqrt (1 / n) := by
      rw [frobeniusNorm_sub_comm, div_le_iff₀ hsqpos, ← Real.sqrt_mul (by positivity)]
      refine Real.le_sqrt_of_sq_le ?_
      calc _ ≤ (q : ℝ) ^ n / n := hfrob
        _ = 1 / n * (q : ℝ) ^ n := by ring
    have htri := frobeniusNorm_sub_le U' Φ (∑ a, c' a • productOperator (V' a))
    have hfr : frobeniusNorm (U - permutationOperator σ * ∑ a, c' a • productOperator (V' a)) =
        frobeniusNorm (U' - ∑ a, c' a • productOperator (V' a)) := by
      rw [← frobeniusNorm_permutationOperator_mul σ (U' - _), Matrix.mul_sub, hUU']
    rw [hfr, hsq]
    calc frobeniusNorm (U' - ∑ a, c' a • productOperator (V' a)) / Real.sqrt ((q : ℝ) ^ n)
        ≤ (frobeniusNorm (U' - Φ) + frobeniusNorm (Φ - ∑ a, c' a • productOperator (V' a))) /
            Real.sqrt ((q : ℝ) ^ n) := div_le_div_of_nonneg_right htri hsqpos.le
      _ = frobeniusNorm (U' - Φ) / Real.sqrt ((q : ℝ) ^ n) +
            frobeniusNorm (Φ - ∑ a, c' a • productOperator (V' a)) / Real.sqrt ((q : ℝ) ^ n) :=
          add_div _ _ _
      _ ≤ _ := add_le_add hres hsamp

end B0077
