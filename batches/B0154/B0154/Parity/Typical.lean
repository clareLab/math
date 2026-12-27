module

public import B0154.Info.Tails
public import B0154.Info.Uniform
public import Mathlib.Analysis.Complex.Exponential

@[expose] public section

namespace B0154

open Finset Real Classical

noncomputable section

variable {Ω S T : Type} [Fintype Ω]

theorem sum_mul_comp_univ [Fintype S] (μ : Ω → ℝ) (f : Ω → S) (φ : S → ℝ) :
    ∑ ω, μ ω * φ (f ω) = ∑ s, law μ f s * φ s := by
  simp_rw [law_eq_sum_ite, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun ω _ => ?_
  simp only [mul_ite, ite_mul, mul_one, mul_zero, zero_mul]
  simp

theorem law_eq_law {μ : Ω → ℝ} {f : Ω → S} {g : Ω → T} {s : S} {t : T}
    (h : ∀ ω, f ω = s ↔ g ω = t) : law μ f s = law μ g t := by
  unfold law
  congr 1
  ext ω
  simp only [mem_filter, mem_univ, true_and, h ω]

theorem sum_law_pair_univ [Fintype S] {W : Type} {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) (f : Ω → S)
    (h : Ω → W) (c : W) : ∑ a, law μ (fun ω => (f ω, h ω)) (a, c) = law μ h c := by
  refine (sum_subset (subset_univ _) fun a _ ha =>
    law_eq_zero_of_notMem hμ fun hm => ha ?_).symm.trans (sum_law_pair hμ f h c)
  obtain ⟨ω, hω, he⟩ := mem_supportImage.1 hm
  exact mem_supportImage.2 ⟨ω, hω, congrArg Prod.fst he⟩

theorem exists_pos_of_law_pos {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) {f : Ω → S} {s : S}
    (h : 0 < law μ f s) : ∃ ω, 0 < μ ω ∧ f ω = s := by
  by_contra hc
  exact h.ne' (law_eq_zero_of_notMem hμ fun hm => hc (mem_supportImage.1 hm))

theorem max_zero_eq_add (x : ℝ) : max x 0 = x + max (-x) 0 := by
  rcases le_total 0 x with h | h
  · rw [max_eq_left h, max_eq_right (by linarith), add_zero]
  · rw [max_eq_right h, max_eq_left (by linarith)]
    ring

theorem sum_mul_le_add_mul {μ : Ω → ℝ} (hμ : IsLaw μ) {F G : Ω → ℝ} {a b : ℝ}
    (h : ∀ ω, 0 < μ ω → F ω ≤ a + b * G ω) :
    ∑ ω, μ ω * F ω ≤ a + b * ∑ ω, μ ω * G ω := by
  calc ∑ ω, μ ω * F ω ≤ ∑ ω, μ ω * (a + b * G ω) := by
        refine sum_le_sum fun ω _ => ?_
        rcases (hμ.1 ω).eq_or_lt with h0 | h0
        · rw [← h0, zero_mul, zero_mul]
        · exact mul_le_mul_of_nonneg_left (h ω h0) h0.le
    _ = a * ∑ ω, μ ω + b * ∑ ω, μ ω * G ω := by
        rw [mul_sum, mul_sum, ← sum_add_distrib]
        exact sum_congr rfl fun ω _ => by ring
    _ = a + b * ∑ ω, μ ω * G ω := by rw [hμ.2, mul_one]

theorem sum_mul_max_log_div_le {μ : Ω → ℝ} (hμ : IsLaw μ) (f : Ω → S) (g : Ω → T) :
    ∑ ω, μ ω * max (log (law μ (fun ω => (f ω, g ω)) (f ω, g ω) /
      (law μ f (f ω) * law μ g (g ω)))) 0 ≤ mutualInfo μ f g + 1 := by
  have h1 := sum_mul_max_log_pair_le hμ f g
  rw [mutualInfo_eq hμ.1]
  calc ∑ ω, μ ω * max (log (law μ (fun ω => (f ω, g ω)) (f ω, g ω) /
        (law μ f (f ω) * law μ g (g ω)))) 0
      = ∑ ω, μ ω * log (law μ (fun ω => (f ω, g ω)) (f ω, g ω) /
          (law μ f (f ω) * law μ g (g ω))) + ∑ ω, μ ω * max (log (law μ f (f ω) *
            law μ g (g ω) / law μ (fun ω => (f ω, g ω)) (f ω, g ω))) 0 := by
        rw [← sum_add_distrib]
        refine sum_congr rfl fun ω _ => ?_
        rw [max_zero_eq_add, log_div_rev _ (law μ f (f ω) * law μ g (g ω)), neg_neg]
        ring
    _ ≤ _ := by linarith

variable {α β : Type} {d : ℕ}

def IsTypical (μ : Ω → ℝ) (X : Ω → α) (Y : Ω → β) (Z : Ω → Fin d) (L h C : ℝ) (x : α) (y : β)
    (z : Fin d) : Prop :=
  -log (law μ Z z) ≤ 2 * L ∧
    h * L + max (log (law μ (fun ω => (X ω, Y ω)) (x, y) / (law μ X x * law μ Y y))) 0 ≤
      -log (law μ Z z) ∧
    log (law μ (fun ω => (X ω, Z ω)) (x, z) / (law μ X x * law μ Z z)) ≤ C ∧
    log (law μ (fun ω => (Y ω, Z ω)) (y, z) / (law μ Y y * law μ Z z)) ≤ C

theorem sum_mul_tail_le {μ : Ω → ℝ} (hμ : IsLaw μ) (Z : Ω → Fin d) {L : ℝ} (hL : 1 ≤ L)
    (hd : (d : ℝ) = exp L) :
    ∑ ω, μ ω * (if 2 * L < -log (law μ Z (Z ω)) then -log (law μ Z (Z ω)) else 0) ≤ 1 := by
  refine (sum_mul_comp_univ μ Z
    (fun z => if 2 * L < -log (law μ Z z) then -log (law μ Z z) else 0)).trans_le ?_
  have hpos : 0 ≤ 2 * L * exp (-(2 * L)) := mul_nonneg (by linarith) (exp_pos _).le
  have pt : ∀ z, law μ Z z * (if 2 * L < -log (law μ Z z) then -log (law μ Z z) else 0) ≤
      2 * L * exp (-(2 * L)) := by
    intro z
    have hp := law_nonneg hμ.1 Z z
    split_ifs with h
    · rcases hp.eq_or_lt with h0 | h0
      · rw [← h0, zero_mul]
        exact hpos
      · refine mul_neg_log_le_of_le_exp hp ?_ (by linarith)
        have : log (law μ Z z) < -(2 * L) := by linarith
        exact ((log_lt_iff_lt_exp h0).1 this).le
    · rw [mul_zero]
      exact hpos
  calc ∑ z, law μ Z z * (if 2 * L < -log (law μ Z z) then -log (law μ Z z) else 0)
      ≤ ∑ _z : Fin d, 2 * L * exp (-(2 * L)) := sum_le_sum fun z _ => pt z
    _ = 2 * L * (exp L * exp (-(2 * L))) := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, hd]
        ring
    _ = 2 * L * exp (-L) := by
        rw [← exp_add]
        congr 2
        ring
    _ ≤ 1 := by
        have h2 := quadratic_le_exp_of_nonneg (show 0 ≤ L by linarith)
        rw [exp_neg, ← div_eq_mul_inv, div_le_one (exp_pos L)]
        nlinarith [sq_nonneg (L - 1)]

theorem sum_mul_ite_lt_le {μ : Ω → ℝ} (hμ : IsLaw μ) (a : Ω → ℝ) {C M : ℝ} (hC : 0 < C)
    (h : ∑ ω, μ ω * max (a ω) 0 ≤ M) : ∑ ω, μ ω * (if C < a ω then 1 else 0) ≤ M / C := by
  have h1 := sum_mul_le_add_mul hμ (F := fun ω => if C < a ω then 1 else 0)
    (G := fun ω => max (a ω) 0) (a := 0) (b := 1 / C) fun ω _ => by
      simp only [zero_add]
      split_ifs with h2
      · rw [one_div_mul_eq_div, le_div_iff₀ hC, one_mul]
        exact h2.le.trans (le_max_left _ _)
      · exact mul_nonneg (one_div_pos.2 hC).le (le_max_right _ _)
  simp only [zero_add] at h1
  calc _ ≤ 1 / C * ∑ ω, μ ω * max (a ω) 0 := h1
    _ ≤ 1 / C * M := mul_le_mul_of_nonneg_left h (one_div_pos.2 hC).le
    _ = M / C := by ring

theorem typical_prob_ge {μ : Ω → ℝ} (hμ : IsLaw μ) (X : Ω → α) (Y : Ω → β) (Z : Ω → Fin d)
    {C₀ c₁ L : ℝ} (hc₁ : 0 < c₁) (hC₀ : 0 ≤ C₀) (hL : 1 ≤ L) (hLc : 16 / c₁ ≤ L)
    (hd : (d : ℝ) = exp L) (hXZ : mutualInfo μ X Z ≤ C₀) (hYZ : mutualInfo μ Y Z ≤ C₀)
    (hH : c₁ * L ≤ entropy μ Z - mutualInfo μ X Y) :
    c₁ / 16 ≤ ∑ ω, μ ω * (if IsTypical μ X Y Z L (c₁ / 2) (32 * (C₀ + 1) / c₁) (X ω) (Y ω)
      (Z ω) then 1 else 0) := by
  set C := 32 * (C₀ + 1) / c₁ with hC
  have hCpos : 0 < C := div_pos (by linarith) hc₁
  set ℓ : Ω → ℝ := fun ω => -log (law μ Z (Z ω)) with hℓ
  set j : Ω → ℝ := fun ω => log (law μ (fun ω => (X ω, Y ω)) (X ω, Y ω) /
    (law μ X (X ω) * law μ Y (Y ω))) with hj
  set a : Ω → ℝ := fun ω => log (law μ (fun ω => (X ω, Z ω)) (X ω, Z ω) /
    (law μ X (X ω) * law μ Z (Z ω))) with ha
  set b : Ω → ℝ := fun ω => log (law μ (fun ω => (Y ω, Z ω)) (Y ω, Z ω) /
    (law μ Y (Y ω) * law μ Z (Z ω))) with hb
  set F : Ω → ℝ := fun ω => (if ℓ ω ≤ 2 * L then ℓ ω else 0) - max (j ω) 0 with hF
  have hEℓ : ∑ ω, μ ω * ℓ ω = entropy μ Z := (entropy_eq hμ.1 Z).symm
  have hEtail := sum_mul_tail_le hμ Z hL hd
  have hEj := sum_mul_max_log_div_le hμ X Y
  have hEa := sum_mul_max_log_div_le hμ X Z
  have hEb := sum_mul_max_log_div_le hμ Y Z
  have hEF : c₁ * L - 2 ≤ ∑ ω, μ ω * F ω := by
    have e : ∑ ω, μ ω * F ω = ∑ ω, μ ω * ℓ ω -
        ∑ ω, μ ω * (if 2 * L < ℓ ω then ℓ ω else 0) - ∑ ω, μ ω * max (j ω) 0 := by
      rw [← sum_sub_distrib, ← sum_sub_distrib]
      refine sum_congr rfl fun ω _ => ?_
      simp only [hF]
      split_ifs <;> linarith
    rw [e, hEℓ]
    simp only [hℓ, hj]
    linarith
  have hFle : ∀ ω, F ω ≤ 2 * L := by
    intro ω
    simp only [hF]
    have := le_max_right (j ω) 0
    split_ifs with h1 <;> linarith
  have hMF : ∑ ω, μ ω * F ω ≤ c₁ / 2 * L + 2 * L *
      ∑ ω, μ ω * (if c₁ / 2 * L ≤ F ω then 1 else 0) := by
    refine sum_mul_le_add_mul hμ fun ω _ => ?_
    have := hFle ω
    have hhL : 0 ≤ c₁ / 2 * L := mul_nonneg (by linarith) (by linarith)
    split_ifs with h1 <;> linarith
  have hPF : c₁ / 8 ≤ ∑ ω, μ ω * (if c₁ / 2 * L ≤ F ω then 1 else 0) := by
    have hLpos : 0 < L := by linarith
    have h1 : 1 ≤ c₁ / 16 * L := by
      rw [div_le_iff₀ hc₁] at hLc
      linarith
    nlinarith
  have hPa : ∑ ω, μ ω * (if C < a ω then 1 else 0) ≤ c₁ / 32 := by
    refine (sum_mul_ite_lt_le hμ a hCpos (M := C₀ + 1) (by simp only [ha]; linarith)).trans
      (le_of_eq ?_)
    rw [hC]
    field_simp
  have hPb : ∑ ω, μ ω * (if C < b ω then 1 else 0) ≤ c₁ / 32 := by
    refine (sum_mul_ite_lt_le hμ b hCpos (M := C₀ + 1) (by simp only [hb]; linarith)).trans
      (le_of_eq ?_)
    rw [hC]
    field_simp
  have pt : ∀ ω, (if c₁ / 2 * L ≤ F ω then (1 : ℝ) else 0) ≤
      (if IsTypical μ X Y Z L (c₁ / 2) C (X ω) (Y ω) (Z ω) then 1 else 0) +
        (if C < a ω then 1 else 0) + (if C < b ω then 1 else 0) := by
    intro ω
    by_cases h1 : c₁ / 2 * L ≤ F ω
    · by_cases h2 : C < a ω
      · rw [ite_eq_left h2]
        split_ifs <;> norm_num
      · by_cases h3 : C < b ω
        · rw [ite_eq_left h3]
          split_ifs <;> norm_num
        · have hT : IsTypical μ X Y Z L (c₁ / 2) C (X ω) (Y ω) (Z ω) := by
            have hhL : 0 < c₁ / 2 * L := mul_pos (by linarith) (by linarith)
            have hmx := le_max_right (j ω) 0
            have hℓ2 : ℓ ω ≤ 2 * L := by
              by_contra hc
              simp only [hF, ite_eq_right hc] at h1
              linarith
            simp only [hF, ite_eq_left hℓ2] at h1
            simp only [hℓ, hj] at h1
            unfold IsTypical
            exact ⟨hℓ2, by linarith, not_lt.1 h2, not_lt.1 h3⟩
          rw [ite_eq_left hT, ite_eq_right h2, ite_eq_right h3, ite_eq_left h1]
          norm_num
    · rw [ite_eq_right h1]
      have : ∀ p : Prop, 0 ≤ (if p then (1 : ℝ) else 0) := fun p => by split_ifs <;> norm_num
      linarith [this (IsTypical μ X Y Z L (c₁ / 2) C (X ω) (Y ω) (Z ω)), this (C < a ω),
        this (C < b ω)]
  have hsum : ∑ ω, μ ω * (if c₁ / 2 * L ≤ F ω then 1 else 0) ≤
      ∑ ω, μ ω * (if IsTypical μ X Y Z L (c₁ / 2) C (X ω) (Y ω) (Z ω) then 1 else 0) +
        ∑ ω, μ ω * (if C < a ω then 1 else 0) + ∑ ω, μ ω * (if C < b ω then 1 else 0) := by
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun ω _ => ?_
    rw [← mul_add, ← mul_add]
    exact mul_le_mul_of_nonneg_left (pt ω) (hμ.1 ω)
  linarith

end

end B0154
