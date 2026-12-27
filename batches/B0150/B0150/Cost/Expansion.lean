module

public import B0150.Statements.Main
public import B0077.Choi.ProductApproximation

@[expose] public section

namespace B0150

open B0077 Matrix Finset

theorem exists_productOperator_expansion {n q : ℕ} (hq : 2 ≤ q) (hn : 0 < n)
    {U : Matrix (Fin n → Fin q) (Fin n → Fin q) ℂ} (hU : U ∈ unitaryGroup (Fin n → Fin q) ℂ) :
    ∃ (σ : Equiv.Perm (Fin n)) (U' : Matrix (Fin n → Fin q) (Fin n → Fin q) ℂ) (H : ℝ)
      (W : (Fin n → Fin (q * q)) → Fin n → Matrix (Fin q) (Fin q) ℂ),
      U' ∈ unitaryGroup (Fin n → Fin q) ℂ ∧ permutationOperator σ * U' = U ∧
      0 ≤ H ∧
      H ≤ n * truncatedQaryEntropy (q * q) (500 * (312 * averageLeastChoiEntropy U) / n) ∧
      (∀ x i, ∑ y, ∑ z, ‖W x i y z‖ ^ 2 = q) ∧
      (∀ x, ‖(∑ y, ∑ z, star (productOperator (W x) y z) * U' y z) / (q : ℂ) ^ n‖ ≤ 1) ∧
      ∀ h : ℝ, 0 < h → ∃ L : Finset (Fin n → Fin (q * q)),
        (∀ x ∈ L, Real.exp (-h) ≤
          ‖(∑ y, ∑ z, star (productOperator (W x) y z) * U' y z) / (q : ℂ) ^ n‖ ^ 2) ∧
        (L.card : ℝ) ≤ Real.exp h ∧
        frobeniusNorm (U' - ∑ x ∈ L, ((∑ y, ∑ z, star (productOperator (W x) y z) * U' y z) /
          (q : ℂ) ^ n) • productOperator (W x)) / Real.sqrt ((q : ℝ) ^ n) ≤
            Real.sqrt (H / h) := by
  have hq0 : 0 < q := by omega
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq0
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨σ, hσ⟩ := exists_perm_vonNeumannEntropy_choiVector_le hq hU
  set e := (∑ I : Finset (Fin n), ⨅ J : Finset (Fin n), vonNeumannEntropy
    (reducedState (D := fun _ => q) (choiVector U) (I.disjSum J))) / 2 ^ n with he
  have hee : averageLeastChoiEntropy U = e := rfl
  rw [hee]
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
  have hc1 : ∀ x, ‖c x‖ ≤ 1 := fun x => by
    have h1 : ‖c x‖ ^ 2 ≤ 1 := hp1' x
    nlinarith [norm_nonneg (c x)]
  refine ⟨σ, U', H, W, hU', hUU', hH0, hHle, hW, fun x => by rw [← hcP x]; exact hc1 x,
    fun h hh => ?_⟩
  set L := univ.filter (fun x => Real.exp (-h) ≤ p x) with hLdef
  have hLcard : (L.card : ℝ) ≤ Real.exp h := card_filter_le_exp p hp0 hp1 h
  have htail : ∑ x ∈ univ.filter (fun x => ¬ Real.exp (-h) ≤ p x), p x ≤ H / h :=
    sum_filter_le_div p hp0 hp1' hh
  refine ⟨L, fun x hx => ?_, hLcard, ?_⟩
  · rw [← hcP x]
    exact (mem_filter.mp hx).2
  · have hΦ : ∑ x ∈ L, ((∑ y, ∑ z, star (productOperator (W x) y z) * U' y z) /
        (q : ℂ) ^ n) • productOperator (W x) = ∑ x ∈ L, c x • productOperator (W x) :=
      sum_congr rfl fun x _ => by rw [hcP x]
    rw [hΦ]
    have hvec : ψ - ∑ x ∈ L, (star (productVector (D := fun _ => q * q) (v x)) ⬝ᵥ ψ) •
        productVector (D := fun _ => q * q) (v x) =
          pairVector (U' - ∑ x ∈ L, c x • productOperator (W x)) := by
      rw [pairVector_sub, pairVector_sum_smul, hψdef]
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

end B0150
