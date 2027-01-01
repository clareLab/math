module

public import B0207.Metric.Dyadic
public import B0207.Recovery.L1Transfer

@[expose] public section

namespace B0207

noncomputable section

open B0207 B0207.DiscreteHeisenberg

def CentralLOneMaps (C c : ℝ) (K : Finset (ℝ × ℝ × ℝ)) : Prop :=
  ∃ n : ℕ, ∃ Φ : ℝ × ℝ × ℝ → Fin n → ℝ, ∀ x ∈ K, ∀ y ∈ K,
    lOneNorm (Φ x - Φ y) ≤ C * heisenbergDist x y ∧
      (x.1 = y.1 → x.2.1 = y.2.1 → c * heisenbergDist x y ≤ lOneNorm (Φ x - Φ y))

def LOneMaps (C c : ℝ) (K : Finset (ℝ × ℝ × ℝ)) : Prop :=
  ∃ n : ℕ, ∃ Ψ : ℝ × ℝ × ℝ → Fin n → ℝ, ∀ x ∈ K, ∀ y ∈ K,
    c * heisenbergDist x y ≤ lOneNorm (Ψ x - Ψ y) ∧
      lOneNorm (Ψ x - Ψ y) ≤ C * heisenbergDist x y

def centralCompletion (K : Finset (ℝ × ℝ × ℝ)) : Finset (ℝ × ℝ × ℝ) :=
  K ∪ (K ×ˢ K).image fun p =>
    heisenbergMul p.1 (centralElement (heisenbergMul (heisenbergInv p.1) p.2).2.2)

theorem centralCompletion_dyadic {K : Finset (ℝ × ℝ × ℝ)} (hK : ∀ g ∈ K, g ∈ dyadicPoints) :
    ∀ g ∈ centralCompletion K, g ∈ dyadicPoints := by
  intro g hg
  rcases Finset.mem_union.mp hg with h | h
  · exact hK g h
  · obtain ⟨⟨x, y⟩, hxy, rfl⟩ := Finset.mem_image.mp h
    obtain ⟨hx, hy⟩ := Finset.mem_product.mp hxy
    exact heisenbergMul_mem_dyadicPoints (hK x hx) (centralElement_mem_dyadicPoints
      (heisenbergMul_mem_dyadicPoints (heisenbergInv_mem_dyadicPoints (hK x hx)) (hK y hy)).2.2)

theorem lOneNorm_nonneg {n : ℕ} (v : Fin n → ℝ) : 0 ≤ lOneNorm v :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem lOneNorm_sub_le {n : ℕ} (a b c : Fin n → ℝ) :
    lOneNorm (a - b) ≤ lOneNorm (a - c) + lOneNorm (c - b) := by
  rw [lOneNorm, lOneNorm, lOneNorm, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => by simpa using abs_sub_le (a i) (c i) (b i)

theorem lOneNorm_append {m n : ℕ} (a : Fin m → ℝ) (b : Fin n → ℝ) :
    lOneNorm (Fin.append a b) = lOneNorm a + lOneNorm b := by
  simp [lOneNorm, Fin.sum_univ_add]

theorem fin_append_sub {m n : ℕ} (a a' : Fin m → ℝ) (b b' : Fin n → ℝ) :
    Fin.append a b - Fin.append a' b' = Fin.append (a - a') (b - b') := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp

theorem heisenbergNorm_horizontal_le (u v : ℝ) : heisenbergNorm (u, v, 0) ≤ |u| + |v| := by
  have := heisenbergNorm_le_pathLength (g := (u, v, 0)) [(1, v), (0, u)]
    (by simp [horizontalStep_one_mul_zero])
  simpa [add_comm] using this

theorem lOneMaps_of_centralLOneMaps {C c : ℝ} (hC : 0 ≤ C) (hc : 0 < c)
    {K : Finset (ℝ × ℝ × ℝ)} (h : CentralLOneMaps C c (centralCompletion K)) :
    LOneMaps (2 + C) (min (1 / 2) (c / (2 * (C + 1))) / 10) K := by
  obtain ⟨n, Φ, hΦ⟩ := h
  refine ⟨2 + n, fun g => Fin.append ![g.1, g.2.1] (Φ g), fun g hg h hh => ?_⟩
  have hgK : g ∈ centralCompletion K := Finset.mem_union_left _ hg
  have hhK : h ∈ centralCompletion K := Finset.mem_union_left _ hh
  set k := heisenbergMul (heisenbergInv g) h with hk
  set q := heisenbergMul g (centralElement k.2.2) with hq
  have hqK : q ∈ centralCompletion K :=
    Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(g, h), Finset.mem_product.mpr ⟨hg, hh⟩, rfl⟩)
  have hk1 : k.1 = h.1 - g.1 := by simp [k, heisenbergMul, heisenbergInv]; ring
  have hk2 : k.2.1 = h.2.1 - g.2.1 := by simp [k, heisenbergMul, heisenbergInv]; ring
  set s := |h.1 - g.1| + |h.2.1 - g.2.1|
  set W := Real.sqrt |k.2.2|
  have hnorm : lOneNorm (Fin.append ![g.1, g.2.1] (Φ g) - Fin.append ![h.1, h.2.1] (Φ h)) =
      s + lOneNorm (Φ g - Φ h) := by
    rw [fin_append_sub, lOneNorm_append]
    simp [lOneNorm, s, abs_sub_comm]
  rw [hnorm]
  have hqg1 : g.1 = q.1 := by simp [q, heisenbergMul_centralElement]
  have hqg2 : g.2.1 = q.2.1 := by simp [q, heisenbergMul_centralElement]
  have hdgq : W ≤ heisenbergDist g q := by
    refine le_trans ?_ (homogeneousNorm_le_heisenbergDist g q)
    rw [hq, heisenbergInv_mul_cancel_left]
    exact le_max_of_le_right (le_of_eq rfl)
  have hdqh : heisenbergDist q h ≤ s := by
    have hqh : heisenbergMul (heisenbergInv q) h = (k.1, k.2.1, 0) := by
      rw [hq, heisenbergInv_mul_rev, heisenbergMul_assoc, ← hk]
      simp only [heisenbergInv, centralElement, heisenbergMul, Prod.mk.injEq]
      refine ⟨by ring, by ring, by ring⟩
    rw [heisenbergDist, hqh]
    refine (heisenbergNorm_horizontal_le _ _).trans ?_
    rw [hk1, hk2]
  have hdgh : heisenbergDist g h ≤ 10 * (s + W) := by
    refine (heisenbergDist_le_homogeneousNorm g h).trans ?_
    rw [← hk]
    have h1 : |k.1| ≤ s := by rw [hk1]; simp only [s]; linarith [abs_nonneg (h.2.1 - g.2.1)]
    have h2 : |k.2.1| ≤ s := by rw [hk2]; simp only [s]; linarith [abs_nonneg (h.1 - g.1)]
    have hW : 0 ≤ W := Real.sqrt_nonneg _
    have hs : 0 ≤ s := by positivity
    have : homogeneousNorm k ≤ s + W :=
      max_le (max_le (by linarith) (by linarith)) (by simp only [W]; linarith)
    linarith
  have hsd : s ≤ 2 * heisenbergDist g h := by
    have hm := homogeneousNorm_le_heisenbergDist g h
    rw [← hk] at hm
    have h1 : |k.1| ≤ homogeneousNorm k := le_max_of_le_left (le_max_left _ _)
    have h2 : |k.2.1| ≤ homogeneousNorm k := le_max_of_le_left (le_max_right _ _)
    rw [hk1] at h1; rw [hk2] at h2
    simp only [s]; linarith
  obtain ⟨hup, -⟩ := hΦ g hgK h hhK
  obtain ⟨-, hcen⟩ := hΦ g hgK q hqK
  obtain ⟨hqhup, -⟩ := hΦ q hqK h hhK
  have hcgq := hcen hqg1 hqg2
  have hΦlow : c * W - C * s ≤ lOneNorm (Φ g - Φ h) := by
    have := lOneNorm_sub_le (Φ g) (Φ h) (Φ q)
    have e : lOneNorm (Φ g - Φ q) ≤ lOneNorm (Φ g - Φ h) + lOneNorm (Φ h - Φ q) := by
      simpa using lOneNorm_sub_le (Φ g) (Φ q) (Φ h)
    have e2 : lOneNorm (Φ h - Φ q) = lOneNorm (Φ q - Φ h) := by
      simp only [lOneNorm]; exact Finset.sum_congr rfl fun i _ => abs_sub_comm _ _
    nlinarith [mul_le_mul_of_nonneg_left hdgq hc.le, mul_le_mul_of_nonneg_left hdqh hC]
  have hl0 := lOneNorm_nonneg (Φ g - Φ h)
  have hs0 : 0 ≤ s := by positivity
  have hW0 : 0 ≤ W := Real.sqrt_nonneg _
  constructor
  · set μ := min (1 / 2) (c / (2 * (C + 1)))
    have hμ1 : μ ≤ 1 / 2 := min_le_left _ _
    have hμ2 : μ ≤ c / (2 * (C + 1)) := min_le_right _ _
    have hμ0 : 0 ≤ μ := le_min (by norm_num) (by positivity)
    have hC1 : 0 < 2 * (C + 1) := by positivity
    have key : μ * (s + W) ≤ s + lOneNorm (Φ g - Φ h) := by
      have hb : c / (2 * (C + 1)) * W ≤ (s + lOneNorm (Φ g - Φ h)) - s / 2 := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hC1]
        nlinarith
      nlinarith [mul_le_mul_of_nonneg_right hμ2 hW0, mul_le_mul_of_nonneg_right hμ1 hs0]
    calc μ / 10 * heisenbergDist g h ≤ μ / 10 * (10 * (s + W)) := by gcongr
      _ = μ * (s + W) := by ring
      _ ≤ _ := key
  · nlinarith

def discreteBox (N : ℕ) : Finset (ℝ × ℝ × ℝ) :=
  ((Finset.Icc (-(N : ℤ)) N) ×ˢ (Finset.Icc (-(N : ℤ)) N) ×ˢ
    (Finset.Icc (-(N : ℤ) ^ 2) ((N : ℤ) ^ 2))).image fun t => ofDiscrete ⟨t.1, t.2.1, t.2.2⟩

theorem discreteBox_dyadic (N : ℕ) : ∀ g ∈ discreteBox N, g ∈ dyadicPoints := by
  intro g hg
  obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hg
  exact ofDiscrete_mem_dyadicPoints _

theorem ofDiscrete_mem_discreteBox {N : ℕ} {g : DiscreteHeisenberg} (hg : g ∈ wordBall N) :
    ofDiscrete g ∈ discreteBox N := by
  have h1 := homogeneousNorm_le_heisenbergDist (ofDiscrete 1) (ofDiscrete g)
  have h2 := heisenbergDist_le_wordDist 1 g
  have h3 : (wordDist 1 g : ℝ) ≤ N := by exact_mod_cast hg
  rw [ofDiscrete_one, heisenbergInv_zero, zero_heisenbergMul] at h1
  rw [ofDiscrete_one] at h2
  have hm : homogeneousNorm (ofDiscrete g) ≤ N := h1.trans (h2.trans h3)
  have hp : |(g.p : ℝ)| ≤ N := le_trans (le_max_of_le_left (le_max_left _ _)) hm
  have hq : |(g.q : ℝ)| ≤ N := le_trans (le_max_of_le_left (le_max_right _ _)) hm
  have hr : Real.sqrt |(g.r : ℝ)| ≤ N := le_trans (le_max_right _ _) hm
  rw [Real.sqrt_le_left (Nat.cast_nonneg N)] at hr
  have hp' : |g.p| ≤ N := by exact_mod_cast hp
  have hq' : |g.q| ≤ N := by exact_mod_cast hq
  have hr' : |g.r| ≤ (N : ℤ) ^ 2 := by exact_mod_cast hr
  refine Finset.mem_image.mpr ⟨(g.p, g.q, g.r), ?_, rfl⟩
  simp only [Finset.mem_product, Finset.mem_Icc]
  refine ⟨abs_le.mp hp', abs_le.mp hq', ?_⟩
  have := abs_le.mp hr'
  exact ⟨by linarith [this.1], this.2⟩

theorem not_forall_lOneMaps {C c : ℝ} (hC : 0 ≤ C) (hc : 0 < c) :
    ¬ ∀ K : Finset (ℝ × ℝ × ℝ), (∀ g ∈ K, g ∈ dyadicPoints) → LOneMaps C c K := by
  intro h
  obtain ⟨N, hN⟩ := heisenbergBalls_lOne_distortion_unbounded (12 * C / c)
  obtain ⟨n, Ψ, hΨ⟩ := h (discreteBox N) (discreteBox_dyadic N)
  refine hN n (fun g => Ψ (ofDiscrete g)) ⟨c / 12, by positivity, fun x hx y hy => ?_⟩
  obtain ⟨hlo, hup⟩ := hΨ _ (ofDiscrete_mem_discreteBox hx) _ (ofDiscrete_mem_discreteBox hy)
  have hd1 := heisenbergDist_le_wordDist x y
  have hd2 := wordDist_le_heisenbergDist x y
  simp only
  constructor
  · nlinarith
  · have e : 12 * C / c * (c / 12) = C := by field_simp
    rw [e]
    nlinarith

end

end B0207
