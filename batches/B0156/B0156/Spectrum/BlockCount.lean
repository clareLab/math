module

public import B0156.Spectrum.BlockSpectrum

@[expose] public section

namespace B0156

open Matrix Finset
open scoped MatrixOrder ComplexOrder

lemma sum_range_succ_pow_le_pow (a m : ℕ) : ∑ i ∈ range (m + 1), a ^ i ≤ (a + 1) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, pow_succ a m, pow_succ (a + 1) m]
    have h : a ^ m ≤ (a + 1) ^ m := Nat.pow_le_pow_left (Nat.le_succ a) m
    nlinarith [Nat.mul_le_mul_right a h]

lemma sum_range_pow_le_pow (a m : ℕ) : ∑ i ∈ range m, a ^ i ≤ (a + 1) ^ m := by
  have h := sum_range_succ_pow_le_pow a m
  rw [sum_range_succ] at h
  omega

lemma card_filter_card_lt_le (a m : ℕ) :
    (univ.filter fun Y : Config a => Y.card < m).card ≤ (a + 1) ^ m := by
  rw [card_eq_sum_card_fiberwise (f := Finset.card) (t := range m)
    (fun Y hY => mem_range.mpr (mem_filter.mp hY).2)]
  refine le_trans (sum_le_sum fun i _ => ?_) (sum_range_pow_le_pow a m)
  calc ((univ.filter fun Y : Config a => Y.card < m).filter fun Y => Y.card = i).card ≤
        (powersetCard i (univ : Finset (Fin a))).card :=
        card_le_card fun Y hY => mem_powersetCard.mpr ⟨subset_univ _, (mem_filter.mp hY).2⟩
    _ = a.choose i := by rw [card_powersetCard, card_univ, Fintype.card_fin]
    _ ≤ a ^ i := Nat.choose_le_pow a i

theorem card_filter_interchangeEigenvalues_le {a m : ℕ} {t : ℝ} (ht : t < m * a / 2) :
    (univ.filter fun p : Config a => interchangeEigenvalues a p ≤ t).card ≤
      (a + 1) ^ (1 + 2 * m) := by
  by_cases h2m : 2 * m ≤ a + 2
  · have hμ : t < (m : ℝ) * (a + 1 - m) := by
      have h := (Nat.cast_le (α := ℝ)).mpr h2m
      push_cast at h
      have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      nlinarith [mul_nonneg hm0 (by linarith : (0 : ℝ) ≤ a + 2 - 2 * m)]
    calc (univ.filter fun p : Config a => interchangeEigenvalues a p ≤ t).card
        ≤ (a + 1) * (univ.filter fun Y : Config a => Y.card < m).card :=
          card_eigenvalues_interchangeLaplacian_le m hμ
      _ ≤ (a + 1) * (a + 1) ^ m := Nat.mul_le_mul_left _ (card_filter_card_lt_le a m)
      _ = (a + 1) ^ (1 + m) := by ring
      _ ≤ (a + 1) ^ (1 + 2 * m) := Nat.pow_le_pow_right (Nat.succ_pos a) (by omega)
  · calc (univ.filter fun p : Config a => interchangeEigenvalues a p ≤ t).card
        ≤ Fintype.card (Config a) := card_le_univ _
      _ = 2 ^ a := by rw [Fintype.card_finset, Fintype.card_fin]
      _ ≤ (a + 1) ^ a := by
          rcases Nat.eq_zero_or_pos a with h | h
          · subst h
            simp
          · exact Nat.pow_le_pow_left (by omega) a
      _ ≤ (a + 1) ^ (1 + 2 * m) := Nat.pow_le_pow_right (Nat.succ_pos a) (by omega)

theorem card_filter_scaled_interchangeEigenvalues_le {n m : ℕ} {C γ μ : ℝ} (hC : 0 < C)
    (hγ : 0 < γ) (hm : 2 * C * μ / γ < m) :
    (univ.filter fun p : Config n => γ / C * (interchangeEigenvalues n p / n) ≤ μ).card ≤
      (n + 1) ^ (1 + 2 * m) := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    calc (univ.filter fun p : Config 0 => γ / C * (interchangeEigenvalues 0 p / (0 : ℕ)) ≤ μ).card
        ≤ Fintype.card (Config 0) := card_le_univ _
      _ = 1 := by simp
      _ ≤ (0 + 1) ^ (1 + 2 * m) := by simp
  · have hnr : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    refine le_trans (card_le_card fun p hp => ?_)
      (card_filter_interchangeEigenvalues_le (t := C * μ * n / γ) ?_)
    · rw [mem_filter] at hp ⊢
      refine ⟨mem_univ _, ?_⟩
      have h1 := hp.2
      rw [div_mul_div_comm, div_le_iff₀ (mul_pos hC hnr)] at h1
      rw [le_div_iff₀ hγ]
      linarith
    · have h1 := mul_lt_mul_of_pos_right hm (by positivity : (0 : ℝ) < n / 2)
      have e1 : C * μ * n / γ = 2 * C * μ / γ * (n / 2) := by
        field_simp
      have e2 : (m : ℝ) * n / 2 = m * (n / 2) := by ring
      rw [e1, e2]
      exact h1

theorem card_eigenvalues_le_of_comparisonBound {v : ℕ} (L : Finset (Fin v)) {c C γ : ℝ}
    (hCB : ComparisonBound v c C) (hC : 0 < C) (hv : 0 < v) (s : Fin v → ℝ) {α β : ℝ}
    (hα : 1 ≤ α) (hαc : α ≤ c) (hβ : 1 ≤ β) (hβc : β ≤ c)
    (hsL : ∀ i ∈ L, s i = α) (hsR : ∀ i ∉ L, s i = β) {w : Fin v → Fin v → ℝ} (hw : IsWeight w)
    (hγ : 0 < γ) (hconn : ∀ f, γ / v * energy (completeWeight v) f ≤ energy w f)
    {A : Operator v} (hA : A.IsHermitian)
    (hform : ∀ ψ, ∑ x, ∑ y, w x y * exchangeEnergy s ψ x y ≤ 2 * (star ψ ⬝ᵥ (A *ᵥ ψ)).re)
    {μ : ℝ} {m : ℕ} (hm : 2 * C * μ / γ < m) :
    (univ.filter fun U => hA.eigenvalues U ≤ μ).card ≤ (v + 1) ^ (2 + 4 * m) := by
  set cw : Config L.card × Config Lᶜ.card → ℝ := fun k =>
    γ / C * (interchangeEigenvalues L.card k.1 / L.card) +
      γ / C * (interchangeEigenvalues Lᶜ.card k.2 / Lᶜ.card) with hcw
  have hform' : ∀ ψ, ∑ k, cw k * Complex.normSq (interchangeCoefficients L rfl rfl ψ k) ≤
      (star ψ ⬝ᵥ (A *ᵥ ψ)).re := by
    intro ψ
    have h2 := classForm_le_of_comparisonBound L s hCB hv hα hαc hβ hβc hsL hsR hw hγ.le hconn ψ
    have hq := hform ψ
    rw [sum_left_exchangeEnergy_eq L rfl rfl s hsL,
      sum_right_exchangeEnergy_eq L rfl rfl s hsR] at h2
    have hSL : 0 ≤ ∑ p, ∑ q, interchangeEigenvalues L.card p *
        Complex.normSq (interchangeCoefficients L rfl rfl ψ (p, q)) :=
      sum_nonneg fun p _ => sum_nonneg fun q _ =>
        mul_nonneg (interchangeEigenvalues_nonneg p) (Complex.normSq_nonneg _)
    have hSR : 0 ≤ ∑ p, ∑ q, interchangeEigenvalues Lᶜ.card q *
        Complex.normSq (interchangeCoefficients L rfl rfl ψ (p, q)) :=
      sum_nonneg fun p _ => sum_nonneg fun q _ =>
        mul_nonneg (interchangeEigenvalues_nonneg q) (Complex.normSq_nonneg _)
    have e : ∑ k, cw k * Complex.normSq (interchangeCoefficients L rfl rfl ψ k) =
        γ / C * (1 / L.card * ∑ p, ∑ q, interchangeEigenvalues L.card p *
          Complex.normSq (interchangeCoefficients L rfl rfl ψ (p, q)) +
        1 / Lᶜ.card * ∑ p, ∑ q, interchangeEigenvalues Lᶜ.card q *
          Complex.normSq (interchangeCoefficients L rfl rfl ψ (p, q))) := by
      rw [Fintype.sum_prod_type]
      simp only [hcw, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun p _ => sum_congr rfl fun q _ => by ring
    rw [e]
    have hα2 : 1 ≤ α ^ 2 := one_le_pow₀ hα
    have hβ2 : 1 ≤ β ^ 2 := one_le_pow₀ hβ
    have ha' : (0 : ℝ) ≤ 1 / L.card := by positivity
    have hb' : (0 : ℝ) ≤ 1 / Lᶜ.card := by positivity
    have hmono := add_le_add
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (by linarith : (2 : ℝ) ≤ 2 * α ^ 2) hSL) ha')
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (by linarith : (2 : ℝ) ≤ 2 * β ^ 2) hSR) hb')
    rw [div_mul_eq_mul_div, div_le_iff₀ hC]
    nlinarith [mul_le_mul_of_nonneg_left hmono hγ.le]
  have h1 := card_eigenvalues_le_of_isometry hA (interchangeCoefficients L rfl rfl)
    (sum_normSq_interchangeCoefficients L rfl rfl) cw hform' μ
  have h2 : (univ.filter fun k => cw k ≤ μ).card ≤
      (univ.filter fun p : Config L.card =>
        γ / C * (interchangeEigenvalues L.card p / L.card) ≤ μ).card *
      (univ.filter fun q : Config Lᶜ.card =>
        γ / C * (interchangeEigenvalues Lᶜ.card q / Lᶜ.card) ≤ μ).card := by
    rw [← card_product]
    refine card_le_card fun k hk => ?_
    have hk' := (mem_filter.mp hk).2
    have hd : 0 ≤ γ / C * (interchangeEigenvalues L.card k.1 / L.card) :=
      mul_nonneg (div_nonneg hγ.le hC.le)
        (div_nonneg (interchangeEigenvalues_nonneg _) (Nat.cast_nonneg _))
    have he : 0 ≤ γ / C * (interchangeEigenvalues Lᶜ.card k.2 / Lᶜ.card) :=
      mul_nonneg (div_nonneg hγ.le hC.le)
        (div_nonneg (interchangeEigenvalues_nonneg _) (Nat.cast_nonneg _))
    rw [hcw] at hk'
    rw [mem_product, mem_filter, mem_filter]
    exact ⟨⟨mem_univ _, by linarith⟩, ⟨mem_univ _, by linarith⟩⟩
  have hL : L.card ≤ v := by
    have := card_le_univ L
    rwa [Fintype.card_fin] at this
  have hR : Lᶜ.card ≤ v := by
    have := card_le_univ Lᶜ
    rwa [Fintype.card_fin] at this
  calc (univ.filter fun U => hA.eigenvalues U ≤ μ).card ≤ _ := h1.trans h2
    _ ≤ (L.card + 1) ^ (1 + 2 * m) * (Lᶜ.card + 1) ^ (1 + 2 * m) :=
        Nat.mul_le_mul (card_filter_scaled_interchangeEigenvalues_le hC hγ hm)
          (card_filter_scaled_interchangeEigenvalues_le hC hγ hm)
    _ ≤ (v + 1) ^ (1 + 2 * m) * (v + 1) ^ (1 + 2 * m) :=
        Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) (Nat.pow_le_pow_left (by omega) _)
    _ = (v + 1) ^ (2 + 4 * m) := by rw [← pow_add]; ring_nf

end B0156
