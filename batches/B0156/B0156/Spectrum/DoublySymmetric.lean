module

public import B0156.Comparison.ExchangeEnergy
public import B0156.Spectrum.BirthDeath

@[expose] public section

namespace B0156

open Finset

section Grid

variable (a b : ℕ)

lemma sum_grid_eq_sum_levels {M : Type*} [AddCommMonoid M] (W : ℕ → ℕ → M) :
    ∑ j ∈ range (a + 1), ∑ r ∈ range (b + 1), W j r =
      ∑ k ∈ range (a + b + 1), ∑ t ∈ range (min a k - (k - b) + 1),
        W (k - b + t) (k - (k - b + t)) := by
  rw [← sum_product', sum_sigma']
  symm
  refine sum_nbij' (fun x => (x.1 - b + x.2, x.1 - (x.1 - b + x.2)))
    (fun y => (⟨y.1 + y.2, y.1 - (y.1 + y.2 - b)⟩ : (_ : ℕ) × ℕ)) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    simp only [mem_sigma, mem_range] at hx
    simp only [mem_product, mem_range]
    omega
  · intro y hy
    simp only [mem_product, mem_range] at hy
    simp only [mem_sigma, mem_range]
    omega
  · intro x hx
    simp only [mem_sigma, mem_range] at hx
    refine Sigma.ext ?_ (heq_of_eq ?_)
    · simp only
      omega
    · simp only
      omega
  · intro y hy
    simp only [mem_product, mem_range] at hy
    refine Prod.ext ?_ ?_
    · simp only
      omega
    · simp only
      omega
  · intro x _
    rfl

lemma sum_grid_level_eq {M : Type*} [AddCommMonoid M] (W : ℕ → ℕ → M) {k₀ : ℕ}
    (hk : k₀ ≤ a + b) :
    ∑ j ∈ range (a + 1), ∑ r ∈ range (b + 1), (if j + r = k₀ then W j r else 0) =
      ∑ t ∈ range (min a k₀ - (k₀ - b) + 1), W (k₀ - b + t) (k₀ - (k₀ - b + t)) := by
  rw [sum_grid_eq_sum_levels, sum_eq_single k₀]
  · refine sum_congr rfl fun t ht => ?_
    simp only [mem_range] at ht
    rw [ite_eq_left (by omega)]
  · intro k _ hne
    refine sum_eq_zero fun t ht => ?_
    simp only [mem_range] at ht
    rw [ite_eq_right (by omega)]
  · intro h
    exact absurd (mem_range.mpr (by omega)) h

lemma sum_levels_edges_le_grid (W : ℕ → ℕ → ℝ) (hW : ∀ j r, 0 ≤ W j r) :
    ∑ k ∈ range (a + b + 1), ∑ m ∈ range (min a k - (k - b)),
        W (k - b + m) (k - 1 - (k - b + m)) ≤
      ∑ j ∈ range (a + 1), ∑ r ∈ range (b + 1), W j r := by
  rw [← sum_product', sum_sigma']
  calc _ = ∑ y ∈ (range (a + 1) ×ˢ range (b + 1)).filter (fun y => y.1 < a ∧ y.2 < b),
        W y.1 y.2 := by
        refine sum_nbij' (fun x => (x.1 - b + x.2, x.1 - 1 - (x.1 - b + x.2)))
          (fun y => (⟨y.1 + y.2 + 1, y.1 - (y.1 + y.2 + 1 - b)⟩ : (_ : ℕ) × ℕ)) ?_ ?_ ?_ ?_ ?_
        · intro x hx
          simp only [mem_sigma, mem_range] at hx
          simp only [mem_filter, mem_product, mem_range]
          omega
        · intro y hy
          simp only [mem_filter, mem_product, mem_range] at hy
          simp only [mem_sigma, mem_range]
          omega
        · intro x hx
          simp only [mem_sigma, mem_range] at hx
          refine Sigma.ext ?_ (heq_of_eq ?_)
          · simp only
            omega
          · simp only
            omega
        · intro y hy
          simp only [mem_filter, mem_product, mem_range] at hy
          refine Prod.ext ?_ ?_
          · simp only
            omega
          · simp only
            omega
        · intro x _
          rfl
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun y _ _ => hW _ _

end Grid

lemma choose_mul_sub_eq (a j : ℕ) (hj : j ≤ a) :
    (a.choose j : ℝ) * ((a : ℝ) - j) = (a.choose (j + 1) : ℝ) * ((j : ℝ) + 1) := by
  have h := Nat.choose_succ_right_eq a j
  have h' : ((a.choose (j + 1) * (j + 1) : ℕ) : ℝ) = ((a.choose j * (a - j) : ℕ) : ℝ) := by
    rw [h]
  push_cast [Nat.cast_sub hj] at h'
  linarith

noncomputable def edgeWeight (a b j r : ℕ) : ℝ :=
  ((a.choose j * b.choose r * (a - j) * (b - r) : ℕ) : ℝ)

lemma edgeWeight_nonneg (a b j r : ℕ) : 0 ≤ edgeWeight a b j r := Nat.cast_nonneg _

section Level

variable (a b k : ℕ) (α β : ℝ)

noncomputable def levelWeight (j : ℕ) : ℝ :=
  ((a.choose j * b.choose (k - j) : ℕ) : ℝ) / (α ^ (2 * j) * β ^ (2 * (k - j)))

noncomputable def levelEdge (j : ℕ) : ℝ :=
  edgeWeight a b j (k - 1 - j) / (α ^ (2 * j) * β ^ (2 * (k - 1 - j)))

variable {a b k α β}

lemma levelEdge_eq_left (hα : 0 < α) (hβ : 0 < β) {j : ℕ} (hja : j < a) (hjk : j < k)
    (hlo : k - b ≤ j) :
    levelEdge a b k α β j =
      ((j : ℝ) + 1) * ((b : ℝ) - k + j + 1) * α ^ 2 * levelWeight a b k α β (j + 1) := by
  unfold levelEdge levelWeight edgeWeight
  have e1 : k - (j + 1) = k - 1 - j := by omega
  have hr : k - 1 - j ≤ b := by omega
  have hc := choose_mul_sub_eq a j hja.le
  have hnum : ((a.choose j * b.choose (k - 1 - j) * (a - j) * (b - (k - 1 - j)) : ℕ) : ℝ) =
      (a.choose (j + 1) : ℝ) * ((j : ℝ) + 1) * (b.choose (k - 1 - j) : ℝ) *
        ((b : ℝ) - k + j + 1) := by
    push_cast [Nat.cast_sub hja.le, Nat.cast_sub hr, Nat.cast_sub (by omega : j ≤ k - 1),
      Nat.cast_sub (by omega : 1 ≤ k)]
    linear_combination ((b.choose (k - 1 - j) : ℝ) * ((b : ℝ) - k + j + 1)) * hc
  rw [e1, hnum]
  push_cast
  have e2 : 2 * (j + 1) = 2 * j + 2 := by ring
  rw [e2, pow_add]
  have := hα.ne'
  have := hβ.ne'
  field_simp

lemma levelEdge_eq_right (hα : 0 < α) (hβ : 0 < β) {j : ℕ} (hja : j < a) (hjk : j < k)
    (hlo : k - b ≤ j) :
    levelEdge a b k α β j = ((a : ℝ) - j) * ((k : ℝ) - j) * β ^ 2 * levelWeight a b k α β j := by
  unfold levelEdge levelWeight edgeWeight
  have e1 : k - j = k - 1 - j + 1 := by omega
  have hr : k - 1 - j ≤ b := by omega
  have hc := choose_mul_sub_eq b (k - 1 - j) hr
  push_cast [Nat.cast_sub (by omega : j ≤ k - 1), Nat.cast_sub (by omega : 1 ≤ k)] at hc
  have hnum : ((a.choose j * b.choose (k - 1 - j) * (a - j) * (b - (k - 1 - j)) : ℕ) : ℝ) =
      (a.choose j : ℝ) * ((a : ℝ) - j) * (b.choose (k - 1 - j + 1) : ℝ) * ((k : ℝ) - j) := by
    push_cast [Nat.cast_sub hja.le, Nat.cast_sub hr, Nat.cast_sub (by omega : j ≤ k - 1),
      Nat.cast_sub (by omega : 1 ≤ k)]
    linear_combination ((a.choose j : ℝ) * ((a : ℝ) - j)) * hc
  rw [hnum, e1]
  push_cast
  have e2 : 2 * (k - 1 - j + 1) = 2 * (k - 1 - j) + 2 := by ring
  rw [e2, pow_add]
  have := hα.ne'
  have := hβ.ne'
  field_simp

lemma levelWeight_pos (hα : 0 < α) (hβ : 0 < β) {j : ℕ} (hja : j ≤ a) (hjk : j ≤ k)
    (hlo : k - b ≤ j) : 0 < levelWeight a b k α β j := by
  unfold levelWeight
  have h1 : 0 < a.choose j := Nat.choose_pos hja
  have h2 : 0 < b.choose (k - j) := Nat.choose_pos (by omega)
  positivity

lemma levelEdge_pos (hα : 0 < α) (hβ : 0 < β) {j : ℕ} (hja : j < a) (hjk : j < k)
    (hlo : k - b ≤ j) : 0 < levelEdge a b k α β j := by
  rw [levelEdge_eq_right hα hβ hja hjk hlo]
  have h1 : (0 : ℝ) < (a : ℝ) - j := by
    have : (j : ℝ) < a := by exact_mod_cast hja
    linarith
  have h2 : (0 : ℝ) < (k : ℝ) - j := by
    have : (j : ℝ) < k := by exact_mod_cast hjk
    linarith
  have h3 := levelWeight_pos hα hβ hja.le hjk.le hlo
  positivity

theorem level_bound (hk : k ≤ a + b) (hα : 1 ≤ α) (hβ : 1 ≤ β) (F : ℕ → ℕ → ℂ)
    (horth : ∑ t ∈ range (min a k - (k - b) + 1),
      ((((a.choose (k - b + t) * b.choose (k - (k - b + t)) : ℕ) : ℝ) /
        (α ^ (k - b + t) * β ^ (k - (k - b + t))) : ℝ) : ℂ) *
          F (k - b + t) (k - (k - b + t)) = 0) :
    ((a + b : ℕ) : ℝ) * ∑ t ∈ range (min a k - (k - b) + 1),
        ((a.choose (k - b + t) * b.choose (k - (k - b + t)) : ℕ) : ℝ) *
          Complex.normSq (F (k - b + t) (k - (k - b + t))) ≤
      ∑ m ∈ range (min a k - (k - b)), edgeWeight a b (k - b + m) (k - 1 - (k - b + m)) *
        Complex.normSq ((α : ℂ) * F (k - b + m + 1) (k - 1 - (k - b + m)) -
          (β : ℂ) * F (k - b + m) (k - 1 - (k - b + m) + 1)) := by
  have hα0 : 0 < α := by linarith
  have hβ0 : 0 < β := by linarith
  have hαne := hα0.ne'
  have hβne := hβ0.ne'
  obtain ⟨lo, hlo⟩ : ∃ lo, k - b = lo := ⟨_, rfl⟩
  obtain ⟨h, hh⟩ : ∃ h, min a k - lo = h := ⟨_, rfl⟩
  rw [hlo, hh] at horth ⊢
  have hpos : ∀ t < h + 1, 0 < levelWeight a b k α β (lo + t) := fun t ht =>
    levelWeight_pos hα0 hβ0 (by omega) (by omega) (by omega)
  let e : ℕ → ℝ := fun m => if 1 ≤ m ∧ m ≤ h then levelEdge a b k α β (lo + m - 1) else 0
  have hem : ∀ m < h, e (m + 1) = levelEdge a b k α β (lo + m) := fun m hm => by
    simp only [e, ite_eq_left (show 1 ≤ m + 1 ∧ m + 1 ≤ h by omega),
      show lo + (m + 1) - 1 = lo + m by omega]
  have hepos : ∀ m < h, 0 < e (m + 1) := fun m hm => by
    rw [hem m hm]
    exact levelEdge_pos hα0 hβ0 (by omega) (by omega) (by omega)
  have he0 : e 0 = 0 := by simp [e]
  have heh : e (h + 1) = 0 := by simp [e]
  have hcurv : ∀ m < h, ((a + b : ℕ) : ℝ) ≤
      e (m + 1) / levelWeight a b k α β (lo + (m + 1)) -
        e (m + 1 + 1) / levelWeight a b k α β (lo + (m + 1)) +
        e (m + 1) / levelWeight a b k α β (lo + m) - e m / levelWeight a b k α β (lo + m) := by
    intro m hm
    obtain ⟨J, hJ⟩ : ∃ J, lo + m = J := ⟨_, rfl⟩
    have hJa : J < a := by omega
    have hJk : J < k := by omega
    have hJlo : k - b ≤ J := by omega
    have hJ1 : lo + (m + 1) = J + 1 := by omega
    have hw1 : 0 < levelWeight a b k α β (J + 1) :=
      levelWeight_pos hα0 hβ0 (by omega) (by omega) (by omega)
    have hw0 : 0 < levelWeight a b k α β J :=
      levelWeight_pos hα0 hβ0 (by omega) (by omega) (by omega)
    rw [hJ1, hJ]
    have r1 : e (m + 1) / levelWeight a b k α β (J + 1) =
        ((J : ℝ) + 1) * ((b : ℝ) - k + J + 1) * α ^ 2 := by
      rw [hem m hm, hJ, levelEdge_eq_left hα0 hβ0 hJa hJk hJlo, mul_div_assoc,
        div_self hw1.ne', mul_one]
    have r2 : e (m + 1) / levelWeight a b k α β J = ((a : ℝ) - J) * ((k : ℝ) - J) * β ^ 2 := by
      rw [hem m hm, hJ, levelEdge_eq_right hα0 hβ0 hJa hJk hJlo, mul_div_assoc,
        div_self hw0.ne', mul_one]
    have r3 : e (m + 1 + 1) / levelWeight a b k α β (J + 1) =
        ((a : ℝ) - (J + 1)) * ((k : ℝ) - (J + 1)) * β ^ 2 := by
      rcases Nat.lt_or_ge (m + 1) h with hm1 | hm1
      · have hre := levelEdge_eq_right hα0 hβ0 (a := a) (b := b) (k := k) (j := J + 1)
          (by omega) (by omega) (by omega)
        rw [hem (m + 1) hm1, hJ1, hre, mul_div_assoc, div_self hw1.ne', mul_one]
        push_cast
        ring
      · have : m + 1 + 1 = h + 1 := by omega
        rw [this, heh, zero_div]
        rcases Nat.lt_or_ge a k with hak | hak
        · have : (a : ℝ) = J + 1 := by
            have : a = J + 1 := by omega
            exact_mod_cast this
          rw [this]
          ring
        · have : (k : ℝ) = J + 1 := by
            have : k = J + 1 := by omega
            exact_mod_cast this
          rw [this]
          ring
    have r4 : e m / levelWeight a b k α β J = (J : ℝ) * ((b : ℝ) - k + J) * α ^ 2 := by
      rcases Nat.eq_zero_or_pos m with hm0 | hm0
      · subst hm0
        rw [he0, zero_div]
        rcases Nat.lt_or_ge b k with hbk | hbk
        · have : (b : ℝ) - k + J = 0 := by
            have : J + b = k := by omega
            have h' : (J : ℝ) + b = k := by exact_mod_cast this
            linarith
          rw [this]
          ring
        · have : J = 0 := by omega
          rw [this]
          push_cast
          ring
      · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
        have hJ' : J = lo + m' + 1 := by omega
        have hw : 0 < levelWeight a b k α β (lo + m' + 1) :=
          levelWeight_pos hα0 hβ0 (by omega) (by omega) (by omega)
        have hle := levelEdge_eq_left hα0 hβ0 (a := a) (b := b) (k := k) (j := lo + m')
          (by omega) (by omega) (by omega)
        rw [hem m' (by omega), hJ', hle, mul_div_assoc, div_self hw.ne', mul_one]
        push_cast
        ring
    rw [r1, r2, r3, r4]
    have hJr : (k : ℝ) ≤ b + J := by
      have : k ≤ b + J := by omega
      exact_mod_cast this
    have hJa' : (J : ℝ) + 1 ≤ a := by exact_mod_cast hJa
    have hJk' : (J : ℝ) + 1 ≤ k := by exact_mod_cast hJk
    have hα2 : 1 ≤ α ^ 2 := one_le_pow₀ hα
    have hβ2 : 1 ≤ β ^ 2 := one_le_pow₀ hβ
    have hX : 0 ≤ (b : ℝ) - k + 2 * J + 1 := by linarith
    have hY : 0 ≤ (a : ℝ) + k - 2 * J - 1 := by linarith
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right hα2 hX, mul_le_mul_of_nonneg_right hβ2 hY]
  let f : ℕ → ℂ := fun t =>
    ((α ^ (lo + t) * β ^ (k - (lo + t)) : ℝ) : ℂ) * F (lo + t) (k - (lo + t))
  have horth' : ∑ t ∈ range (h + 1), ((levelWeight a b k α β (lo + t) : ℝ) : ℂ) * f t = 0 := by
    refine (sum_congr rfl fun t _ => ?_).trans horth
    have hr : levelWeight a b k α β (lo + t) * (α ^ (lo + t) * β ^ (k - (lo + t))) =
        ((a.choose (lo + t) * b.choose (k - (lo + t)) : ℕ) : ℝ) /
          (α ^ (lo + t) * β ^ (k - (lo + t))) := by
      unfold levelWeight
      rw [pow_mul', pow_mul']
      field_simp
    simp only [f]
    rw [← mul_assoc, ← Complex.ofReal_mul, hr]
  have hmain := poincare_complex (p := fun t => levelWeight a b k α β (lo + t)) hpos hepos he0
    heh (Nat.cast_nonneg _) hcurv f horth'
  have hL : ∀ t ∈ range (h + 1), levelWeight a b k α β (lo + t) * Complex.normSq (f t) =
      ((a.choose (lo + t) * b.choose (k - (lo + t)) : ℕ) : ℝ) *
        Complex.normSq (F (lo + t) (k - (lo + t))) := fun t _ => by
    simp only [f, Complex.normSq_mul, Complex.normSq_ofReal]
    unfold levelWeight
    rw [pow_mul', pow_mul']
    field_simp
  have hR : ∀ m ∈ range h, e (m + 1) * Complex.normSq (f (m + 1) - f m) =
      edgeWeight a b (lo + m) (k - 1 - (lo + m)) *
        Complex.normSq ((α : ℂ) * F (lo + m + 1) (k - 1 - (lo + m)) -
          (β : ℂ) * F (lo + m) (k - 1 - (lo + m) + 1)) := fun m hm => by
    simp only [mem_range] at hm
    rw [hem m hm]
    have e1 : lo + (m + 1) = lo + m + 1 := by omega
    have e2 : k - (lo + m + 1) = k - 1 - (lo + m) := by omega
    have e3 : k - (lo + m) = k - 1 - (lo + m) + 1 := by omega
    simp only [f, e1, e2, e3]
    have hfac : ((α ^ (lo + m + 1) * β ^ (k - 1 - (lo + m)) : ℝ) : ℂ) *
          F (lo + m + 1) (k - 1 - (lo + m)) -
        ((α ^ (lo + m) * β ^ (k - 1 - (lo + m) + 1) : ℝ) : ℂ) *
          F (lo + m) (k - 1 - (lo + m) + 1) =
        ((α ^ (lo + m) * β ^ (k - 1 - (lo + m)) : ℝ) : ℂ) *
          ((α : ℂ) * F (lo + m + 1) (k - 1 - (lo + m)) -
            (β : ℂ) * F (lo + m) (k - 1 - (lo + m) + 1)) := by
      push_cast
      ring
    rw [hfac, Complex.normSq_mul, Complex.normSq_ofReal]
    unfold levelEdge
    rw [pow_mul', pow_mul']
    field_simp
  beta_reduce at hmain
  rw [sum_congr rfl hL, sum_congr rfl hR] at hmain
  exact hmain

end Level

variable {v : ℕ} (L : Finset (Fin v))

def leftCount (U : Config v) : ℕ := (U ∩ L).card

def rightCount (U : Config v) : ℕ := (U \ L).card

lemma sum_config_eq_sum_counts {M : Type*} [AddCommMonoid M] (G : ℕ → ℕ → M) :
    ∑ U : Config v, G (leftCount L U) (rightCount L U) =
      ∑ j ∈ range (L.card + 1), ∑ r ∈ range (Lᶜ.card + 1),
        (L.card.choose j * Lᶜ.card.choose r) • G j r := by
  have h1 : ∑ U : Config v, G (leftCount L U) (rightCount L U) =
      ∑ A ∈ L.powerset, ∑ B ∈ Lᶜ.powerset, G A.card B.card := by
    rw [← sum_product']
    refine sum_nbij' (fun U => (U ∩ L, U \ L)) (fun q => q.1 ∪ q.2) ?_ ?_ ?_ ?_ ?_
    · intro U _
      simp only [mem_product, mem_powerset]
      exact ⟨inter_subset_right, fun x hx => mem_compl.mpr (mem_sdiff.mp hx).2⟩
    · intro _ _
      exact mem_univ _
    · intro U _
      ext x
      simp only [mem_union, mem_inter, mem_sdiff]
      tauto
    · intro q hq
      obtain ⟨hq1, hq2⟩ := mem_product.mp hq
      rw [mem_powerset] at hq1 hq2
      refine Prod.ext ?_ ?_
      · show (q.1 ∪ q.2) ∩ L = q.1
        ext x
        simp only [mem_inter, mem_union]
        constructor
        · rintro ⟨hx | hx, hL⟩
          · exact hx
          · exact absurd hL (mem_compl.mp (hq2 hx))
        · intro hx
          exact ⟨Or.inl hx, hq1 hx⟩
      · show (q.1 ∪ q.2) \ L = q.2
        ext x
        simp only [mem_sdiff, mem_union]
        constructor
        · rintro ⟨hx | hx, hL⟩
          · exact absurd (hq1 hx) hL
          · exact hx
        · intro hx
          exact ⟨Or.inr hx, mem_compl.mp (hq2 hx)⟩
    · intro U _
      rfl
  rw [h1]
  have h2 : ∀ A : Finset (Fin v), ∑ B ∈ Lᶜ.powerset, G A.card B.card =
      ∑ r ∈ range (Lᶜ.card + 1), Lᶜ.card.choose r • G A.card r := fun A =>
    sum_powerset_apply_card (fun r => G A.card r)
  simp only [h2]
  rw [sum_powerset_apply_card (fun j => ∑ r ∈ range (Lᶜ.card + 1), Lᶜ.card.choose r • G j r)]
  simp only [smul_sum, mul_smul]

lemma leftCount_add_rightCount (U : Config v) : leftCount L U + rightCount L U = U.card :=
  card_inter_add_card_sdiff U L

lemma leftCount_insert_of_mem {i : Fin v} {U : Config v} (hi : i ∈ L) (hU : i ∉ U) :
    leftCount L (insert i U) = leftCount L U + 1 := by
  unfold leftCount
  rw [insert_inter_of_mem hi, card_insert_of_notMem fun h => hU (mem_inter.mp h).1]

lemma rightCount_insert_of_mem {i : Fin v} {U : Config v} (hi : i ∈ L) :
    rightCount L (insert i U) = rightCount L U := by
  unfold rightCount
  rw [insert_sdiff_of_mem _ hi]

lemma leftCount_insert_of_notMem {i : Fin v} {U : Config v} (hi : i ∉ L) :
    leftCount L (insert i U) = leftCount L U := by
  unfold leftCount
  rw [insert_inter_of_notMem hi]

lemma rightCount_insert_of_notMem {i : Fin v} {U : Config v} (hi : i ∉ L) (hU : i ∉ U) :
    rightCount L (insert i U) = rightCount L U + 1 := by
  unfold rightCount
  rw [insert_sdiff_of_notMem _ hi, card_insert_of_notMem fun h => hU (mem_sdiff.mp h).1]

lemma sum_exchangeEnergy_eq_sum_config (s : Fin v → ℝ) {α β : ℝ} (hsL : ∀ i ∈ L, s i = α)
    (hsR : ∀ i ∉ L, s i = β) (F : ℕ → ℕ → ℂ) :
    ∑ i ∈ L, ∑ l ∈ Lᶜ, exchangeEnergy s (fun U => F (leftCount L U) (rightCount L U)) i l =
      ∑ U : Config v, (((L.card - leftCount L U) * (Lᶜ.card - rightCount L U) : ℕ) : ℝ) *
        Complex.normSq ((α : ℂ) * F (leftCount L U + 1) (rightCount L U) -
          (β : ℂ) * F (leftCount L U) (rightCount L U + 1)) := by
  unfold exchangeEnergy
  calc _ = ∑ i ∈ L, ∑ U : Config v, ∑ l ∈ Lᶜ, (if i ∉ U ∧ l ∉ U then Complex.normSq
        ((s i : ℂ) * F (leftCount L (insert i U)) (rightCount L (insert i U)) -
          (s l : ℂ) * F (leftCount L (insert l U)) (rightCount L (insert l U))) else 0) :=
        sum_congr rfl fun i _ => sum_comm
    _ = ∑ U : Config v, ∑ i ∈ L, ∑ l ∈ Lᶜ, (if i ∉ U ∧ l ∉ U then Complex.normSq
        ((s i : ℂ) * F (leftCount L (insert i U)) (rightCount L (insert i U)) -
          (s l : ℂ) * F (leftCount L (insert l U)) (rightCount L (insert l U))) else 0) :=
        sum_comm
    _ = _ := sum_congr rfl fun U _ => ?_
  set g := Complex.normSq ((α : ℂ) * F (leftCount L U + 1) (rightCount L U) -
    (β : ℂ) * F (leftCount L U) (rightCount L U + 1))
  rw [← sum_subset (sdiff_subset (s := L) (t := U)) fun i hi hni => sum_eq_zero fun l _ =>
    ite_eq_right fun h => hni (mem_sdiff.mpr ⟨hi, h.1⟩)]
  have hin : ∀ i ∈ L \ U, ∑ l ∈ Lᶜ, (if i ∉ U ∧ l ∉ U then Complex.normSq
      ((s i : ℂ) * F (leftCount L (insert i U)) (rightCount L (insert i U)) -
        (s l : ℂ) * F (leftCount L (insert l U)) (rightCount L (insert l U))) else 0) =
      ((Lᶜ \ U).card : ℝ) * g := fun i hi => by
    obtain ⟨hiL, hiU⟩ := mem_sdiff.mp hi
    rw [← sum_subset (sdiff_subset (s := Lᶜ) (t := U)) fun l hl hnl => ite_eq_right fun h =>
      hnl (mem_sdiff.mpr ⟨hl, h.2⟩)]
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_congr rfl fun l hl => ?_
    obtain ⟨hlL, hlU⟩ := mem_sdiff.mp hl
    have hlL' := mem_compl.mp hlL
    rw [ite_eq_left ⟨hiU, hlU⟩, hsL i hiL, hsR l hlL', leftCount_insert_of_mem L hiL hiU,
      rightCount_insert_of_mem L hiL, leftCount_insert_of_notMem L hlL',
      rightCount_insert_of_notMem L hlL' hlU]
  rw [sum_congr rfl hin, sum_const, nsmul_eq_mul, ← mul_assoc]
  congr 1
  have c1 := card_inter_add_card_sdiff L U
  have c2 := card_inter_add_card_sdiff Lᶜ U
  have c3 := card_inter_add_card_sdiff U L
  have e1 : L ∩ U = U ∩ L := inter_comm _ _
  have e2 : Lᶜ ∩ U = U \ L := by
    ext x
    simp only [mem_inter, mem_compl, mem_sdiff]
    tauto
  rw [e1] at c1
  rw [e2] at c2
  unfold leftCount rightCount
  have h1 : (L \ U).card = L.card - (U ∩ L).card := by omega
  have h2 : (Lᶜ \ U).card = Lᶜ.card - (U \ L).card := by omega
  rw [h1, h2]
  push_cast
  ring

theorem doublySymmetric_bound (s : Fin v → ℝ) {α β : ℝ} (hα : 1 ≤ α) (hβ : 1 ≤ β)
    (hsL : ∀ i ∈ L, s i = α) (hsR : ∀ i ∉ L, s i = β) (F : ℕ → ℕ → ℂ)
    (horth : ∀ k, ∑ U : Config v, (if U.card = k then
      ((1 / (α ^ leftCount L U * β ^ rightCount L U) : ℝ) : ℂ) *
        F (leftCount L U) (rightCount L U) else 0) = 0) :
    (v : ℝ) * ∑ U : Config v, Complex.normSq (F (leftCount L U) (rightCount L U)) ≤
      ∑ i ∈ L, ∑ l ∈ Lᶜ, exchangeEnergy s (fun U => F (leftCount L U) (rightCount L U)) i l := by
  have hv : ((L.card + Lᶜ.card : ℕ) : ℝ) = v := by
    rw [card_add_card_compl, Fintype.card_fin]
  have hN := sum_config_eq_sum_counts L (fun j r => Complex.normSq (F j r))
  have hE := sum_config_eq_sum_counts L (fun j r => (((L.card - j) * (Lᶜ.card - r) : ℕ) : ℝ) *
      Complex.normSq ((α : ℂ) * F (j + 1) r - (β : ℂ) * F j (r + 1)))
  beta_reduce at hN hE
  rw [sum_exchangeEnergy_eq_sum_config L s hsL hsR F, hN, hE]
  have hE' : ∀ j r, (L.card.choose j * Lᶜ.card.choose r) •
      ((((L.card - j) * (Lᶜ.card - r) : ℕ) : ℝ) *
        Complex.normSq ((α : ℂ) * F (j + 1) r - (β : ℂ) * F j (r + 1))) =
      edgeWeight L.card Lᶜ.card j r *
        Complex.normSq ((α : ℂ) * F (j + 1) r - (β : ℂ) * F j (r + 1)) := fun j r => by
    rw [nsmul_eq_mul, edgeWeight]
    push_cast
    ring
  have hN' : ∀ j r, (L.card.choose j * Lᶜ.card.choose r) • Complex.normSq (F j r) =
      ((L.card.choose j * Lᶜ.card.choose r : ℕ) : ℝ) * Complex.normSq (F j r) := fun j r => by
    rw [nsmul_eq_mul]
  simp only [hE', hN']
  refine le_trans ?_ (sum_levels_edges_le_grid L.card Lᶜ.card
    (fun j r => edgeWeight L.card Lᶜ.card j r *
      Complex.normSq ((α : ℂ) * F (j + 1) r - (β : ℂ) * F j (r + 1)))
    fun j r => mul_nonneg (edgeWeight_nonneg _ _ _ _) (Complex.normSq_nonneg _))
  have hG := sum_grid_eq_sum_levels L.card Lᶜ.card
    (fun j r => ((L.card.choose j * Lᶜ.card.choose r : ℕ) : ℝ) * Complex.normSq (F j r))
  beta_reduce at hG
  rw [hG, mul_sum, ← hv]
  refine sum_le_sum fun k hk => ?_
  have hk' : k ≤ L.card + Lᶜ.card := by
    simp only [mem_range] at hk
    omega
  refine level_bound hk' hα hβ F ?_
  have h0 := horth k
  have hc : ∀ U : Config v, (if U.card = k then
      ((1 / (α ^ leftCount L U * β ^ rightCount L U) : ℝ) : ℂ) *
        F (leftCount L U) (rightCount L U) else 0) =
      (fun j r => if j + r = k then ((1 / (α ^ j * β ^ r) : ℝ) : ℂ) * F j r else 0)
        (leftCount L U) (rightCount L U) := fun U => by
    simp only [leftCount_add_rightCount]
  have hcount := sum_config_eq_sum_counts L
    (fun j r => if j + r = k then ((1 / (α ^ j * β ^ r) : ℝ) : ℂ) * F j r else 0)
  rw [sum_congr rfl fun U _ => hc U, hcount] at h0
  have hc2 : ∀ j r, (L.card.choose j * Lᶜ.card.choose r) •
      (if j + r = k then ((1 / (α ^ j * β ^ r) : ℝ) : ℂ) * F j r else 0) =
      if j + r = k then ((((L.card.choose j * Lᶜ.card.choose r : ℕ) : ℝ) /
        (α ^ j * β ^ r) : ℝ) : ℂ) * F j r else 0 := fun j r => by
    split_ifs
    · rw [nsmul_eq_mul]
      push_cast
      ring
    · rw [smul_zero]
  simp only [hc2] at h0
  have hl := sum_grid_level_eq L.card Lᶜ.card (fun j r => ((((L.card.choose j *
    Lᶜ.card.choose r : ℕ) : ℝ) / (α ^ j * β ^ r) : ℝ) : ℂ) * F j r) hk'
  beta_reduce at hl
  rw [hl] at h0
  exact h0

end B0156
