module

public import B0156.Spectrum.ClassAverage

@[expose] public section

namespace B0156

open Finset

variable {v : ℕ} (L : Finset (Fin v))

lemma sum_exchangeEnergy_eq_sum_sdiff (s : Fin v → ℝ) {α β : ℝ} (hsL : ∀ i ∈ L, s i = α)
    (hsR : ∀ i ∉ L, s i = β) (ψ : Config v → ℂ) :
    ∑ i ∈ L, ∑ l ∈ Lᶜ, exchangeEnergy s ψ i l =
      ∑ U : Config v, ∑ i ∈ L \ U, ∑ l ∈ Lᶜ \ U,
        Complex.normSq ((α : ℂ) * ψ (insert i U) - (β : ℂ) * ψ (insert l U)) := by
  unfold exchangeEnergy
  calc _ = ∑ i ∈ L, ∑ U : Config v, ∑ l ∈ Lᶜ, (if i ∉ U ∧ l ∉ U then Complex.normSq
        ((s i : ℂ) * ψ (insert i U) - (s l : ℂ) * ψ (insert l U)) else 0) :=
        sum_congr rfl fun i _ => sum_comm
    _ = ∑ U : Config v, ∑ i ∈ L, ∑ l ∈ Lᶜ, (if i ∉ U ∧ l ∉ U then Complex.normSq
        ((s i : ℂ) * ψ (insert i U) - (s l : ℂ) * ψ (insert l U)) else 0) := sum_comm
    _ = _ := sum_congr rfl fun U _ => ?_
  rw [← sum_subset (sdiff_subset (s := L) (t := U)) fun i hi hni => sum_eq_zero fun l _ =>
    ite_eq_right fun h => hni (mem_sdiff.mpr ⟨hi, h.1⟩)]
  refine sum_congr rfl fun i hi => ?_
  obtain ⟨hiL, hiU⟩ := mem_sdiff.mp hi
  rw [← sum_subset (sdiff_subset (s := Lᶜ) (t := U)) fun l hl hnl => ite_eq_right fun h =>
    hnl (mem_sdiff.mpr ⟨hl, h.2⟩)]
  refine sum_congr rfl fun l hl => ?_
  obtain ⟨hlL, hlU⟩ := mem_sdiff.mp hl
  rw [ite_eq_left ⟨hiU, hlU⟩, hsL i hiL, hsR l (mem_compl.mp hlL)]

lemma card_sdiff_of_mem_countClass {j r : ℕ} {U : Config v} (hU : U ∈ countClass L j r) :
    (L \ U).card = L.card - j ∧ (Lᶜ \ U).card = Lᶜ.card - r := by
  obtain ⟨h1, h2⟩ := (mem_countClass L).mp hU
  unfold leftCount at h1
  unfold rightCount at h2
  have c1 := card_inter_add_card_sdiff L U
  have c2 := card_inter_add_card_sdiff Lᶜ U
  have e1 : L ∩ U = U ∩ L := inter_comm _ _
  have e2 : Lᶜ ∩ U = U \ L := by
    ext x
    simp only [mem_inter, mem_compl, mem_sdiff]
    tauto
  rw [e1] at c1
  rw [e2] at c2
  omega

theorem crossEnergy_classMean_le (s : Fin v → ℝ) {α β : ℝ} (hsL : ∀ i ∈ L, s i = α)
    (hsR : ∀ i ∉ L, s i = β) (ψ : Config v → ℂ) :
    ∑ i ∈ L, ∑ l ∈ Lᶜ,
        exchangeEnergy s (fun U => classMean L ψ (leftCount L U) (rightCount L U)) i l ≤
      ∑ i ∈ L, ∑ l ∈ Lᶜ, exchangeEnergy s ψ i l := by
  rw [sum_exchangeEnergy_eq_sum_config L s hsL hsR (classMean L ψ),
    sum_exchangeEnergy_eq_sum_sdiff L s hsL hsR ψ, sum_eq_sum_countClass L,
    sum_eq_sum_countClass L]
  refine sum_le_sum fun q _ => ?_
  obtain ⟨j, r⟩ := q
  dsimp only
  set C := countClass L j r with hC
  set w : ℂ := (α : ℂ) * classMean L ψ (j + 1) r - (β : ℂ) * classMean L ψ j (r + 1) with hw
  set M : ℕ := C.card * ((L.card - j) * (Lᶜ.card - r)) with hM
  have eL : ∀ U ∈ C, (((L.card - leftCount L U) * (Lᶜ.card - rightCount L U) : ℕ) : ℝ) *
      Complex.normSq ((α : ℂ) * classMean L ψ (leftCount L U + 1) (rightCount L U) -
        (β : ℂ) * classMean L ψ (leftCount L U) (rightCount L U + 1)) =
      (((L.card - j) * (Lᶜ.card - r) : ℕ) : ℝ) * Complex.normSq w := fun U hU => by
    rw [((mem_countClass L).mp hU).1, ((mem_countClass L).mp hU).2]
  have hLHS : ∑ U ∈ C, (((L.card - leftCount L U) * (Lᶜ.card - rightCount L U) : ℕ) : ℝ) *
      Complex.normSq ((α : ℂ) * classMean L ψ (leftCount L U + 1) (rightCount L U) -
        (β : ℂ) * classMean L ψ (leftCount L U) (rightCount L U + 1)) =
      (M : ℝ) * Complex.normSq w := by
    rw [sum_congr rfl eL, sum_const, nsmul_eq_mul, hM]
    push_cast
    ring
  rw [hLHS]
  set T := C.sigma (fun U => (L \ U) ×ˢ (Lᶜ \ U)) with hT
  set z : (_ : Config v) × (Fin v × Fin v) → ℂ := fun x =>
    (α : ℂ) * ψ (insert x.2.1 x.1) - (β : ℂ) * ψ (insert x.2.2 x.1) with hz
  have hRHS : ∑ U ∈ C, ∑ i ∈ L \ U, ∑ l ∈ Lᶜ \ U,
      Complex.normSq ((α : ℂ) * ψ (insert i U) - (β : ℂ) * ψ (insert l U)) =
      ∑ x ∈ T, Complex.normSq (z x) := by
    rw [hT, sum_sigma]
    exact sum_congr rfl fun U _ =>
      (sum_product (L \ U) (Lᶜ \ U) (fun y => Complex.normSq (z ⟨U, y⟩))).symm
  rw [hRHS]
  have hcard : ∀ U ∈ C, ((L \ U) ×ˢ (Lᶜ \ U)).card = (L.card - j) * (Lᶜ.card - r) :=
    fun U hU => by
      rw [card_product, (card_sdiff_of_mem_countClass L hU).1,
        (card_sdiff_of_mem_countClass L hU).2]
  have hTc : T.card = M := by
    rw [hT, card_sigma, sum_congr rfl hcard, sum_const, smul_eq_mul, hM]
  have hS1 : ∑ x ∈ T, ψ (insert x.2.1 x.1) =
      ((Lᶜ.card - r : ℕ) : ℂ) * (((j + 1 : ℕ) : ℂ) *
        (((countClass L (j + 1) r).card : ℂ) * classMean L ψ (j + 1) r)) := by
    rw [← sum_countClass_eq_card_mul_classMean, ← sum_insert_left, mul_sum, hT, sum_sigma]
    refine sum_congr rfl fun U hU => ?_
    rw [sum_product]
    simp only [sum_const, (card_sdiff_of_mem_countClass L hU).2, nsmul_eq_mul, mul_sum]
  have hS2 : ∑ x ∈ T, ψ (insert x.2.2 x.1) =
      ((L.card - j : ℕ) : ℂ) * (((r + 1 : ℕ) : ℂ) *
        (((countClass L j (r + 1)).card : ℂ) * classMean L ψ j (r + 1))) := by
    rw [← sum_countClass_eq_card_mul_classMean, ← sum_insert_right, mul_sum, hT, sum_sigma]
    refine sum_congr rfl fun U hU => ?_
    rw [sum_product]
    simp only [sum_const, (card_sdiff_of_mem_countClass L hU).1, nsmul_eq_mul, mul_sum]
  have hN1 : ((j + 1 : ℕ) : ℂ) * ((countClass L (j + 1) r).card : ℂ) =
      (C.card : ℂ) * ((L.card - j : ℕ) : ℂ) := by
    have h := sum_insert_left L (fun _ => (1 : ℂ)) j r
    simp only [sum_const, nsmul_eq_mul, mul_one] at h
    rw [← h, hC]
    rw [sum_congr rfl fun U hU => congrArg (fun n : ℕ => (n : ℂ))
      (card_sdiff_of_mem_countClass L hU).1, sum_const, nsmul_eq_mul]
  have hN2 : ((r + 1 : ℕ) : ℂ) * ((countClass L j (r + 1)).card : ℂ) =
      (C.card : ℂ) * ((Lᶜ.card - r : ℕ) : ℂ) := by
    have h := sum_insert_right L (fun _ => (1 : ℂ)) j r
    simp only [sum_const, nsmul_eq_mul, mul_one] at h
    rw [← h, hC]
    rw [sum_congr rfl fun U hU => congrArg (fun n : ℕ => (n : ℂ))
      (card_sdiff_of_mem_countClass L hU).2, sum_const, nsmul_eq_mul]
  have hsum : ∑ x ∈ T, z x = ((M : ℝ) : ℂ) * w := by
    simp only [hz]
    rw [sum_sub_distrib, ← mul_sum, ← mul_sum, hS1, hS2, hw, hM]
    have e1 : ((j + 1 : ℕ) : ℂ) * (((countClass L (j + 1) r).card : ℂ) *
        classMean L ψ (j + 1) r) = (C.card : ℂ) * ((L.card - j : ℕ) : ℂ) *
          classMean L ψ (j + 1) r := by
      rw [← mul_assoc, hN1]
    have e2 : ((r + 1 : ℕ) : ℂ) * (((countClass L j (r + 1)).card : ℂ) *
        classMean L ψ j (r + 1)) = (C.card : ℂ) * ((Lᶜ.card - r : ℕ) : ℂ) *
          classMean L ψ j (r + 1) := by
      rw [← mul_assoc, hN2]
    rw [e1, e2]
    push_cast
    ring
  have hCS := normSq_sum_le_card_mul T z
  rw [hsum, hTc, Complex.normSq_mul, Complex.normSq_ofReal] at hCS
  have hR0 : 0 ≤ ∑ x ∈ T, Complex.normSq (z x) := sum_nonneg fun x _ => Complex.normSq_nonneg _
  have hw0 : 0 ≤ Complex.normSq w := Complex.normSq_nonneg _
  rcases Nat.eq_zero_or_pos M with h0 | hpos
  · rw [h0, Nat.cast_zero, zero_mul]
    exact hR0
  · have hMr : (0 : ℝ) < M := by exact_mod_cast hpos
    have h1 : (M : ℝ) * ((M : ℝ) * Complex.normSq w) ≤
        (M : ℝ) * ∑ x ∈ T, Complex.normSq (z x) := by
      nlinarith
    exact le_of_mul_le_mul_left h1 hMr

theorem sum_normSq_classMean_le (s : Fin v → ℝ) {α β : ℝ} (hα : 1 ≤ α) (hβ : 1 ≤ β)
    (hsL : ∀ i ∈ L, s i = α) (hsR : ∀ i ∉ L, s i = β) (ψ : Config v → ℂ)
    (horth : ∀ k, ∑ U : Config v, (if U.card = k then
      ((1 / (α ^ leftCount L U * β ^ rightCount L U) : ℝ) : ℂ) * ψ U else 0) = 0) :
    (v : ℝ) * ∑ U : Config v, Complex.normSq (classMean L ψ (leftCount L U) (rightCount L U)) ≤
      ∑ i ∈ L, ∑ l ∈ Lᶜ, exchangeEnergy s ψ i l := by
  refine le_trans (doublySymmetric_bound L s hα hβ hsL hsR (classMean L ψ) fun k => ?_)
    (crossEnergy_classMean_le L s hsL hsR ψ)
  have e : ∀ (U : Config v) (x : ℂ), (if U.card = k then
      ((1 / (α ^ leftCount L U * β ^ rightCount L U) : ℝ) : ℂ) * x else 0) =
      (if leftCount L U + rightCount L U = k then
        ((1 / (α ^ leftCount L U * β ^ rightCount L U) : ℝ) : ℂ) else 0) * x := fun U x => by
    rw [leftCount_add_rightCount]
    split_ifs <;> simp
  have h1 := sum_mul_classMean L
    (fun j r => if j + r = k then ((1 / (α ^ j * β ^ r) : ℝ) : ℂ) else 0) ψ
  beta_reduce at h1
  have hk := horth k
  simp only [e] at hk ⊢
  rw [h1]
  exact hk

end B0156
