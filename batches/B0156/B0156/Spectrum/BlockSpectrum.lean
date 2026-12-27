module

public import B0156.Comparison.BiasedComparison
public import B0156.Spectrum.CrossEnergy
public import B0156.Spectrum.ProductGap

@[expose] public section

namespace B0156

open Matrix Finset
open scoped MatrixOrder ComplexOrder

section ClassMean

variable {v a b : ℕ} (L : Finset (Fin v)) (ha : L.card = a) (hb : Lᶜ.card = b)

lemma sum_mul_classMean_of_const (F : Config v → ℂ)
    (hF : ∀ U U', leftCount L U = leftCount L U' → rightCount L U = rightCount L U' → F U = F U')
    (ψ : Config v → ℂ) :
    ∑ U, F U * classMean L ψ (leftCount L U) (rightCount L U) = ∑ U, F U * ψ U := by
  classical
  set w : ℕ → ℕ → ℂ := fun j r => if h : (countClass L j r).Nonempty then F h.choose else 0
  have hw : ∀ U, F U = w (leftCount L U) (rightCount L U) := fun U => by
    have hne : (countClass L (leftCount L U) (rightCount L U)).Nonempty :=
      ⟨U, (mem_countClass L).mpr ⟨rfl, rfl⟩⟩
    simp only [w, hne, ↓reduceDIte]
    have hc := (mem_countClass L).mp hne.choose_spec
    exact hF U _ hc.1.symm hc.2.symm
  simp only [hw]
  exact sum_mul_classMean L w ψ

lemma interchangeCoefficients_eq_sum (f : Config v → ℂ) (p : Config a) (q : Config b) :
    interchangeCoefficients L ha hb f (p, q) =
      ∑ U, star (interchangeEigenvectors a (leftPart L ha U) p) *
        star (interchangeEigenvectors b (rightPart L hb U) q) * f U := by
  rw [sum_config_eq_sum_joinConfig L ha hb]
  simp only [leftPart_joinConfig, rightPart_joinConfig]
  rfl

lemma interchangeCoefficients_classMean {p : Config a} {q : Config b}
    (hp : interchangeEigenvalues a p = 0) (hq : interchangeEigenvalues b q = 0)
    (ψ : Config v → ℂ) :
    interchangeCoefficients L ha hb (fun U => classMean L ψ (leftCount L U) (rightCount L U))
      (p, q) = interchangeCoefficients L ha hb ψ (p, q) := by
  have hA : ∀ X Y : Config a, X.card = Y.card →
      interchangeEigenvectors a X p = interchangeEigenvectors a Y p :=
    dependsOnlyOnCard_interchangeEigenvectors hp
  have hB : ∀ X Y : Config b, X.card = Y.card →
      interchangeEigenvectors b X q = interchangeEigenvectors b Y q :=
    dependsOnlyOnCard_interchangeEigenvectors hq
  rw [interchangeCoefficients_eq_sum, interchangeCoefficients_eq_sum]
  refine sum_mul_classMean_of_const L _ (fun U U' h1 h2 => ?_) ψ
  rw [hA (leftPart L ha U) (leftPart L ha U')
      (by rw [card_leftPart L ha hb, card_leftPart L ha hb, h1]),
    hB (rightPart L hb U) (rightPart L hb U')
      (by rw [card_rightPart L ha hb, card_rightPart L ha hb, h2])]

theorem sum_normSq_interchangeCoefficients_kernel_le (ψ : Config v → ℂ) :
    ∑ k ∈ univ.filter (fun k : Config a × Config b =>
        interchangeEigenvalues a k.1 = 0 ∧ interchangeEigenvalues b k.2 = 0),
        Complex.normSq (interchangeCoefficients L ha hb ψ k) ≤
      ∑ U, Complex.normSq (classMean L ψ (leftCount L U) (rightCount L U)) := by
  calc _ = ∑ k ∈ univ.filter (fun k : Config a × Config b =>
        interchangeEigenvalues a k.1 = 0 ∧ interchangeEigenvalues b k.2 = 0),
        Complex.normSq (interchangeCoefficients L ha hb
          (fun U => classMean L ψ (leftCount L U) (rightCount L U)) k) :=
        sum_congr rfl fun k hk => by
          obtain ⟨p, q⟩ := k
          obtain ⟨hp, hq⟩ := (mem_filter.mp hk).2
          rw [interchangeCoefficients_classMean L ha hb hp hq]
    _ ≤ ∑ k, Complex.normSq (interchangeCoefficients L ha hb
          (fun U => classMean L ψ (leftCount L U) (rightCount L U)) k) :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Complex.normSq_nonneg _
    _ = _ := sum_normSq_interchangeCoefficients L ha hb _

include ha hb in
theorem two_mul_sum_normSq_sub_classMean_le (s : Fin v → ℝ) {α β : ℝ} (hα : 1 ≤ α)
    (hβ : 1 ≤ β) (hsL : ∀ i ∈ L, s i = α) (hsR : ∀ i ∉ L, s i = β) (ψ : Config v → ℂ) :
    2 * v * ∑ U, Complex.normSq (ψ U - classMean L ψ (leftCount L U) (rightCount L U)) ≤
      v / a * ∑ i ∈ L, ∑ i' ∈ L, exchangeEnergy s ψ i i' +
        v / b * ∑ i ∈ Lᶜ, ∑ i' ∈ Lᶜ, exchangeEnergy s ψ i i' := by
  set y := interchangeCoefficients L ha hb ψ with hy
  set Z := univ.filter (fun k : Config a × Config b =>
    interchangeEigenvalues a k.1 = 0 ∧ interchangeEigenvalues b k.2 = 0) with hZ
  have hpyth := sum_normSq_eq_classMean_add L ψ
  have hiso := sum_normSq_interchangeCoefficients L ha hb ψ
  have hker := sum_normSq_interchangeCoefficients_kernel_le L ha hb ψ
  rw [← hy, ← hZ] at hker
  rw [← hy] at hiso
  rw [sum_left_exchangeEnergy_eq L ha hb s hsL, sum_right_exchangeEnergy_eq L ha hb s hsR, ← hy]
  have hv0 : (0 : ℝ) ≤ v := Nat.cast_nonneg v
  have hα2 : 1 ≤ α ^ 2 := one_le_pow₀ hα
  have hβ2 : 1 ≤ β ^ 2 := one_le_pow₀ hβ
  have key : ∀ k : Config a × Config b,
      2 * v * (Complex.normSq (y k) - if k ∈ Z then Complex.normSq (y k) else 0) ≤
        v / a * (2 * α ^ 2 * (interchangeEigenvalues a k.1 * Complex.normSq (y k))) +
          v / b * (2 * β ^ 2 * (interchangeEigenvalues b k.2 * Complex.normSq (y k))) := by
    intro k
    have hY := Complex.normSq_nonneg (y k)
    have hd := interchangeEigenvalues_nonneg (m := a) k.1
    have he := interchangeEigenvalues_nonneg (m := b) k.2
    have hT1 : 0 ≤ v / a * (2 * α ^ 2 * (interchangeEigenvalues a k.1 *
        Complex.normSq (y k))) :=
      mul_nonneg (div_nonneg hv0 (Nat.cast_nonneg a)) (mul_nonneg (by positivity)
        (mul_nonneg hd hY))
    have hT2 : 0 ≤ v / b * (2 * β ^ 2 * (interchangeEigenvalues b k.2 *
        Complex.normSq (y k))) :=
      mul_nonneg (div_nonneg hv0 (Nat.cast_nonneg b)) (mul_nonneg (by positivity)
        (mul_nonneg he hY))
    by_cases hk : k ∈ Z
    · rw [ite_eq_left hk, sub_self, mul_zero]
      linarith
    · rw [ite_eq_right hk, sub_zero]
      have hk' : ¬ (interchangeEigenvalues a k.1 = 0 ∧ interchangeEigenvalues b k.2 = 0) :=
        fun h => hk (mem_filter.mpr ⟨mem_univ _, h⟩)
      rcases interchangeEigenvalues_eq_zero_or k.1 with h1 | ⟨ha0, had⟩
      · rcases interchangeEigenvalues_eq_zero_or k.2 with h2 | ⟨hb0, hbe⟩
        · exact absurd ⟨h1, h2⟩ hk'
        · have hb0' : (0 : ℝ) < b := Nat.cast_pos.mpr hb0
          have hD : (v : ℝ) ≤ v / b * interchangeEigenvalues b k.2 := by
            rw [div_mul_eq_mul_div, le_div_iff₀ hb0']
            exact mul_le_mul_of_nonneg_left hbe hv0
          have hD0 : 0 ≤ v / b * interchangeEigenvalues b k.2 := le_trans hv0 hD
          have e : v / b * (2 * β ^ 2 * (interchangeEigenvalues b k.2 * Complex.normSq (y k))) =
              2 * β ^ 2 * (v / b * interchangeEigenvalues b k.2) * Complex.normSq (y k) := by
            ring
          rw [e] at hT2 ⊢
          nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.mpr hβ2) hD0) hY,
            mul_nonneg (sub_nonneg.mpr hD) hY]
      · have ha0' : (0 : ℝ) < a := Nat.cast_pos.mpr ha0
        have hD : (v : ℝ) ≤ v / a * interchangeEigenvalues a k.1 := by
          rw [div_mul_eq_mul_div, le_div_iff₀ ha0']
          exact mul_le_mul_of_nonneg_left had hv0
        have hD0 : 0 ≤ v / a * interchangeEigenvalues a k.1 := le_trans hv0 hD
        have e : v / a * (2 * α ^ 2 * (interchangeEigenvalues a k.1 * Complex.normSq (y k))) =
            2 * α ^ 2 * (v / a * interchangeEigenvalues a k.1) * Complex.normSq (y k) := by
          ring
        rw [e] at hT1 ⊢
        nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.mpr hα2) hD0) hY,
          mul_nonneg (sub_nonneg.mpr hD) hY]
  have hsum := sum_le_sum fun k (_ : k ∈ univ) => key k
  have E1 : ∑ k : Config a × Config b,
      (v / a * (2 * α ^ 2 * (interchangeEigenvalues a k.1 * Complex.normSq (y k))) +
        v / b * (2 * β ^ 2 * (interchangeEigenvalues b k.2 * Complex.normSq (y k)))) =
      v / a * (2 * α ^ 2 * ∑ p, ∑ q, interchangeEigenvalues a p * Complex.normSq (y (p, q))) +
        v / b * (2 * β ^ 2 * ∑ p, ∑ q, interchangeEigenvalues b q *
          Complex.normSq (y (p, q))) := by
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, ← mul_sum, Fintype.sum_prod_type,
      Fintype.sum_prod_type]
  have E2 : ∑ k : Config a × Config b,
      2 * v * (Complex.normSq (y k) - if k ∈ Z then Complex.normSq (y k) else 0) =
      2 * v * (∑ k, Complex.normSq (y k) - ∑ k ∈ Z, Complex.normSq (y k)) := by
    rw [← mul_sum, sum_sub_distrib, sum_ite_mem, univ_inter]
  rw [E1, E2] at hsum
  have h3 : ∑ U, Complex.normSq (ψ U - classMean L ψ (leftCount L U) (rightCount L U)) ≤
      ∑ k, Complex.normSq (y k) - ∑ k ∈ Z, Complex.normSq (y k) := by
    linarith
  have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ 2 * v)
  linarith

end ClassMean

section Weights

variable {v : ℕ}

def completeWeight (v : ℕ) : Fin v → Fin v → ℝ := fun x y => if x = y then 0 else 1

noncomputable def cliqueUnionWeight (L : Finset (Fin v)) : Fin v → Fin v → ℝ := fun x y =>
  if x = y then 0 else if x ∈ L ∧ y ∈ L then v / L.card
    else if x ∉ L ∧ y ∉ L then v / Lᶜ.card else 0

lemma isWeight_completeWeight : IsWeight (completeWeight v) := by
  refine ⟨fun x y => ?_, fun x y => ?_, fun x => ?_⟩
  · unfold completeWeight
    by_cases h : x = y
    · rw [ite_eq_left h, ite_eq_left h.symm]
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
  · unfold completeWeight
    split_ifs <;> norm_num
  · simp [completeWeight]

lemma isWeight_cliqueUnionWeight (L : Finset (Fin v)) : IsWeight (cliqueUnionWeight L) := by
  refine ⟨fun x y => ?_, fun x y => ?_, fun x => ?_⟩
  · unfold cliqueUnionWeight
    by_cases h : x = y
    · rw [ite_eq_left h, ite_eq_left h.symm]
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
      by_cases hx : x ∈ L <;> by_cases hy : y ∈ L <;> simp [hx, hy]
  · unfold cliqueUnionWeight
    split_ifs <;> positivity
  · simp [cliqueUnionWeight]

lemma isWeight_const_mul {κ : ℝ} (hκ : 0 ≤ κ) {u : Fin v → Fin v → ℝ} (hu : IsWeight u) :
    IsWeight (fun x y => κ * u x y) :=
  ⟨fun x y => by
    show κ * u x y = κ * u y x
    rw [hu.1 x y], fun x y => mul_nonneg hκ (hu.2.1 x y), fun x => by
    show κ * u x x = 0
    rw [hu.2.2 x, mul_zero]⟩

lemma energy_const_mul (κ : ℝ) (u : Fin v → Fin v → ℝ) (f : Fin v → ℝ) :
    energy (fun x y => κ * u x y) f = κ * energy u f := by
  unfold energy
  simp only [mul_sum, mul_assoc]

lemma sum_ite_mem_eq {M : Type*} [AddCommMonoid M] (S : Finset (Fin v)) (F : Fin v → M) :
    ∑ x, (if x ∈ S then F x else 0) = ∑ x ∈ S, F x := by
  rw [← sum_filter, filter_mem_eq_inter, univ_inter]

lemma sum_sum_completeWeight_mul (g : Fin v → Fin v → ℝ) (hg : ∀ x, g x x = 0) :
    ∑ x, ∑ y, completeWeight v x y * g x y = ∑ x, ∑ y, g x y :=
  sum_congr rfl fun x _ => sum_congr rfl fun y _ => by
    unfold completeWeight
    split_ifs with h
    · subst h
      rw [hg, zero_mul]
    · rw [one_mul]

lemma sum_sum_cliqueUnionWeight_mul (L : Finset (Fin v)) (g : Fin v → Fin v → ℝ)
    (hg : ∀ x, g x x = 0) :
    ∑ x, ∑ y, cliqueUnionWeight L x y * g x y =
      v / L.card * ∑ x ∈ L, ∑ y ∈ L, g x y + v / Lᶜ.card * ∑ x ∈ Lᶜ, ∑ y ∈ Lᶜ, g x y := by
  have e : ∀ x y, cliqueUnionWeight L x y * g x y =
      (if x ∈ L then (if y ∈ L then v / L.card * g x y else 0) else 0) +
        (if x ∈ Lᶜ then (if y ∈ Lᶜ then v / Lᶜ.card * g x y else 0) else 0) := fun x y => by
    unfold cliqueUnionWeight
    by_cases h : x = y
    · subst h
      by_cases hx : x ∈ L <;> simp [hx, hg]
    · rw [ite_eq_right h]
      by_cases hx : x ∈ L <;> by_cases hy : y ∈ L <;> simp [hx, hy]
  simp only [e, sum_add_distrib]
  have e2 : ∀ S : Finset (Fin v), ∀ c : ℝ,
      ∑ x, ∑ y, (if x ∈ S then (if y ∈ S then c * g x y else 0) else 0) =
        c * ∑ x ∈ S, ∑ y ∈ S, g x y := fun S c => by
    have e3 : ∀ x, ∑ y, (if x ∈ S then (if y ∈ S then c * g x y else 0) else 0) =
        if x ∈ S then ∑ y ∈ S, c * g x y else 0 := fun x => by
      by_cases hx : x ∈ S
      · simp only [hx, ↓reduceIte]
        exact sum_ite_mem_eq S _
      · simp only [hx, ↓reduceIte, sum_const_zero]
    simp only [e3, sum_ite_mem_eq, mul_sum]
  rw [e2, e2]

lemma sum_sum_sq_sub (S : Finset (Fin v)) (f : Fin v → ℝ) :
    ∑ x ∈ S, ∑ y ∈ S, (f x - f y) ^ 2 =
      2 * S.card * ∑ x ∈ S, f x ^ 2 - 2 * (∑ x ∈ S, f x) ^ 2 := by
  have e : ∀ x y, (f x - f y) ^ 2 = f x ^ 2 + f y ^ 2 - 2 * f x * f y := fun x y => by ring
  simp only [e, sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum, ← sum_mul]
  ring

lemma two_class_inequality {v a b A1 A2 B1 B2 : ℝ} (hv : v = a + b) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hA : a = 0 → A1 = 0 ∧ A2 = 0) (hB : b = 0 → B1 = 0 ∧ B2 = 0) :
    v / a * (2 * a * A2 - 2 * A1 ^ 2) + v / b * (2 * b * B2 - 2 * B1 ^ 2) ≤
      2 * v * (A2 + B2) - 2 * (A1 + B1) ^ 2 := by
  have e1 : v / a * (2 * a * A2) = 2 * v * A2 := by
    rcases eq_or_ne a 0 with h | h
    · rw [(hA h).2]
      ring
    · field_simp
  have e2 : v / b * (2 * b * B2) = 2 * v * B2 := by
    rcases eq_or_ne b 0 with h | h
    · rw [(hB h).2]
      ring
    · field_simp
  have key : (A1 + B1) ^ 2 ≤ v / a * A1 ^ 2 + v / b * B1 ^ 2 := by
    rcases ha.eq_or_lt with ha0 | ha0
    · rw [(hA ha0.symm).1]
      rcases hb.eq_or_lt with hb0 | hb0
      · rw [(hB hb0.symm).1]
        simp
      · have hvb : v / b = 1 := by
          rw [hv, ← ha0, zero_add, div_self hb0.ne']
        rw [hvb]
        simp
    · rcases hb.eq_or_lt with hb0 | hb0
      · rw [(hB hb0.symm).1]
        have hva : v / a = 1 := by
          rw [hv, ← hb0, add_zero, div_self ha0.ne']
        rw [hva]
        simp
      · have ha' := ha0.ne'
        have hb' := hb0.ne'
        have e : v / a * A1 ^ 2 + v / b * B1 ^ 2 - (A1 + B1) ^ 2 =
            (b * A1 - a * B1) ^ 2 / (a * b) := by
          rw [hv]
          field_simp
          ring
        have : 0 ≤ (b * A1 - a * B1) ^ 2 / (a * b) := by positivity
        linarith
  have e3 : v / a * (2 * a * A2 - 2 * A1 ^ 2) = v / a * (2 * a * A2) - 2 * (v / a * A1 ^ 2) := by
    ring
  have e4 : v / b * (2 * b * B2 - 2 * B1 ^ 2) = v / b * (2 * b * B2) - 2 * (v / b * B1 ^ 2) := by
    ring
  rw [e3, e4, e1, e2]
  nlinarith [key]

theorem energy_cliqueUnionWeight_le (L : Finset (Fin v)) (f : Fin v → ℝ) :
    energy (cliqueUnionWeight L) f ≤ energy (completeWeight v) f := by
  unfold energy
  rw [sum_sum_cliqueUnionWeight_mul L _ fun x => by ring,
    sum_sum_completeWeight_mul _ fun x => by ring, sum_sum_sq_sub L, sum_sum_sq_sub Lᶜ,
    sum_sum_sq_sub univ, card_univ, Fintype.card_fin, ← sum_add_sum_compl L (fun x => f x ^ 2),
    ← sum_add_sum_compl L f]
  have hcard : (v : ℝ) = L.card + Lᶜ.card := by
    have h := card_add_card_compl L
    rw [Fintype.card_fin] at h
    exact_mod_cast h.symm
  refine two_class_inequality hcard (Nat.cast_nonneg _) (Nat.cast_nonneg _) (fun h => ?_)
    (fun h => ?_)
  · have hL : L = ∅ := card_eq_zero.mp (by exact_mod_cast h)
    simp [hL]
  · have hL : Lᶜ = ∅ := card_eq_zero.mp (by exact_mod_cast h)
    simp [hL]

end Weights

section Gap

variable {v : ℕ} (L : Finset (Fin v))

lemma sum_sum_exchangeEnergy_le_of_cross (s : Fin v → ℝ) (ψ : Config v → ℂ) :
    ∑ i ∈ L, ∑ l ∈ Lᶜ, exchangeEnergy s ψ i l ≤ ∑ x, ∑ y, exchangeEnergy s ψ x y :=
  calc ∑ i ∈ L, ∑ l ∈ Lᶜ, exchangeEnergy s ψ i l ≤ ∑ i ∈ L, ∑ y, exchangeEnergy s ψ i y :=
        sum_le_sum fun _ _ => sum_le_sum_of_subset_of_nonneg (subset_univ _)
          fun _ _ _ => exchangeEnergy_nonneg _ _ _ _
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _)
          fun _ _ _ => sum_nonneg fun _ _ => exchangeEnergy_nonneg _ _ _ _

variable {c C γ : ℝ} (s : Fin v → ℝ) {α β : ℝ}

lemma bounds_of_twoValued (hα : 1 ≤ α) (hαc : α ≤ c) (hβ : 1 ≤ β) (hβc : β ≤ c)
    (hsL : ∀ i ∈ L, s i = α) (hsR : ∀ i ∉ L, s i = β) : ∀ i, 1 ≤ s i ∧ s i ≤ c := fun i => by
  by_cases hi : i ∈ L
  · rw [hsL i hi]
    exact ⟨hα, hαc⟩
  · rw [hsR i hi]
    exact ⟨hβ, hβc⟩

theorem classForm_le_of_comparisonBound (hCB : ComparisonBound v c C) (hv : 0 < v)
    (hα : 1 ≤ α) (hαc : α ≤ c) (hβ : 1 ≤ β) (hβc : β ≤ c)
    (hsL : ∀ i ∈ L, s i = α) (hsR : ∀ i ∉ L, s i = β) {w : Fin v → Fin v → ℝ} (hw : IsWeight w)
    (hγ : 0 ≤ γ) (hconn : ∀ f, γ / v * energy (completeWeight v) f ≤ energy w f)
    (ψ : Config v → ℂ) :
    γ * (1 / L.card * ∑ i ∈ L, ∑ i' ∈ L, exchangeEnergy s ψ i i' +
      1 / Lᶜ.card * ∑ i ∈ Lᶜ, ∑ i' ∈ Lᶜ, exchangeEnergy s ψ i i') ≤
        C * ∑ x, ∑ y, w x y * exchangeEnergy s ψ x y := by
  have hvr : (0 : ℝ) < v := Nat.cast_pos.mpr hv
  have hκ : 0 ≤ γ / v := div_nonneg hγ hvr.le
  have hΩE : ∀ f, energy (fun x y => γ / v * cliqueUnionWeight L x y) f ≤ energy w f :=
    fun f => by
      rw [energy_const_mul]
      exact le_trans (mul_le_mul_of_nonneg_left (energy_cliqueUnionWeight_le L f) hκ) (hconn f)
  have h2 := hCB s (bounds_of_twoValued L s hα hαc hβ hβc hsL hsR) _ w
    (isWeight_const_mul hκ (isWeight_cliqueUnionWeight L)) hw hΩE ψ
  have e : ∑ x, ∑ y, γ / v * cliqueUnionWeight L x y * exchangeEnergy s ψ x y =
      γ / v * (v / L.card * ∑ i ∈ L, ∑ i' ∈ L, exchangeEnergy s ψ i i' +
        v / Lᶜ.card * ∑ i ∈ Lᶜ, ∑ i' ∈ Lᶜ, exchangeEnergy s ψ i i') := by
    simp only [mul_assoc, ← mul_sum]
    rw [sum_sum_cliqueUnionWeight_mul L _ fun x => exchangeEnergy_self s ψ x]
  rw [e] at h2
  have e2 : γ / v * (v / L.card * ∑ i ∈ L, ∑ i' ∈ L, exchangeEnergy s ψ i i' +
        v / Lᶜ.card * ∑ i ∈ Lᶜ, ∑ i' ∈ Lᶜ, exchangeEnergy s ψ i i') =
      γ * (1 / L.card * ∑ i ∈ L, ∑ i' ∈ L, exchangeEnergy s ψ i i' +
        1 / Lᶜ.card * ∑ i ∈ Lᶜ, ∑ i' ∈ Lᶜ, exchangeEnergy s ψ i i') := by
    field_simp
  rw [← e2]
  exact h2

theorem gap_of_comparisonBound (hCB : ComparisonBound v c C) (hC : 0 ≤ C) (hv : 0 < v)
    (hα : 1 ≤ α) (hαc : α ≤ c) (hβ : 1 ≤ β) (hβc : β ≤ c)
    (hsL : ∀ i ∈ L, s i = α) (hsR : ∀ i ∉ L, s i = β) {w : Fin v → Fin v → ℝ} (hw : IsWeight w)
    (hγ : 0 ≤ γ) (hconn : ∀ f, γ / v * energy (completeWeight v) f ≤ energy w f)
    (ψ : Config v → ℂ)
    (horth : ∀ k, ∑ U : Config v, (if U.card = k then
      ((1 / (α ^ leftCount L U * β ^ rightCount L U) : ℝ) : ℂ) * ψ U else 0) = 0) :
    γ * ∑ U, Complex.normSq (ψ U) ≤ 2 * C * ∑ x, ∑ y, w x y * exchangeEnergy s ψ x y := by
  have hvr : (0 : ℝ) < v := Nat.cast_pos.mpr hv
  have hκ : 0 ≤ γ / v := div_nonneg hγ hvr.le
  set q := ∑ x, ∑ y, w x y * exchangeEnergy s ψ x y with hqdef
  have hq : 0 ≤ q := sum_nonneg fun x _ => sum_nonneg fun y _ =>
    mul_nonneg (hw.2.1 x y) (exchangeEnergy_nonneg _ _ _ _)
  have hJE : ∀ f, energy (fun x y => γ / v * completeWeight v x y) f ≤ energy w f := fun f => by
    rw [energy_const_mul]
    exact hconn f
  have h1 := hCB s (bounds_of_twoValued L s hα hαc hβ hβc hsL hsR) _ w
    (isWeight_const_mul hκ isWeight_completeWeight) hw hJE ψ
  have e1 : ∑ x, ∑ y, γ / v * completeWeight v x y * exchangeEnergy s ψ x y =
      γ / v * ∑ x, ∑ y, exchangeEnergy s ψ x y := by
    simp only [mul_assoc, ← mul_sum]
    rw [sum_sum_completeWeight_mul _ fun x => exchangeEnergy_self s ψ x]
  rw [e1, ← hqdef] at h1
  have hP := sum_normSq_classMean_le L s hα hβ hsL hsR ψ horth
  have hcross := sum_sum_exchangeEnergy_le_of_cross L s ψ
  have hPq : γ * ∑ U, Complex.normSq (classMean L ψ (leftCount L U) (rightCount L U)) ≤
      C * q := by
    have h3 : γ / v * (v * ∑ U, Complex.normSq (classMean L ψ (leftCount L U)
        (rightCount L U))) ≤ γ / v * ∑ x, ∑ y, exchangeEnergy s ψ x y :=
      mul_le_mul_of_nonneg_left (hP.trans hcross) hκ
    have e : γ / v * (v * ∑ U, Complex.normSq (classMean L ψ (leftCount L U)
        (rightCount L U))) =
        γ * ∑ U, Complex.normSq (classMean L ψ (leftCount L U) (rightCount L U)) := by
      field_simp
    linarith
  have hD := two_mul_sum_normSq_sub_classMean_le L rfl rfl s hα hβ hsL hsR ψ
  have h2 := classForm_le_of_comparisonBound L s hCB hv hα hαc hβ hβc hsL hsR hw hγ hconn ψ
  rw [← hqdef] at h2
  have hDq : 2 * γ * ∑ U, Complex.normSq (ψ U - classMean L ψ (leftCount L U)
      (rightCount L U)) ≤ C * q := by
    have h3 := mul_le_mul_of_nonneg_left hD hκ
    have e : γ / v * (2 * v * ∑ U, Complex.normSq (ψ U - classMean L ψ (leftCount L U)
        (rightCount L U))) = 2 * γ * ∑ U, Complex.normSq (ψ U - classMean L ψ (leftCount L U)
        (rightCount L U)) := by
      field_simp
    have e' : γ / v * (v / L.card * ∑ i ∈ L, ∑ i' ∈ L, exchangeEnergy s ψ i i' +
        v / Lᶜ.card * ∑ i ∈ Lᶜ, ∑ i' ∈ Lᶜ, exchangeEnergy s ψ i i') =
        γ * (1 / L.card * ∑ i ∈ L, ∑ i' ∈ L, exchangeEnergy s ψ i i' +
          1 / Lᶜ.card * ∑ i ∈ Lᶜ, ∑ i' ∈ Lᶜ, exchangeEnergy s ψ i i') := by
      field_simp
    rw [e, e'] at h3
    linarith
  have hpyth := sum_normSq_eq_classMean_add L ψ
  have hCq : 0 ≤ C * q := mul_nonneg hC hq
  rw [hpyth]
  nlinarith

end Gap

end B0156
