module

public import Mathlib.Algebra.Order.Chebyshev
public import B0156.Statements.Main

@[expose] public section

namespace B0156

open Finset

variable {n : ℕ}

def finsetIndicator (S : Finset (Fin n)) (x : Fin n) : ℝ := if x ∈ S then 1 else 0

def edgeSum (F : Finset (Fin n × Fin n)) (a : Fin n → ℝ) : ℝ := ∑ T ∈ F, (a T.1 + a T.2)

def edgeVariation (F : Finset (Fin n × Fin n)) (a : Fin n → ℝ) : ℝ := ∑ T ∈ F, |a T.1 - a T.2|

def edgeEnergy (F : Finset (Fin n × Fin n)) (f : Fin n → ℝ) : ℝ := ∑ T ∈ F, (f T.1 - f T.2) ^ 2

def volume (F : Finset (Fin n × Fin n)) (S : Finset (Fin n)) : ℝ := edgeSum F (finsetIndicator S)

def cutSize (F : Finset (Fin n × Fin n)) (S : Finset (Fin n)) : ℝ :=
  edgeVariation F (finsetIndicator S)

def vertexDegree (F : Finset (Fin n × Fin n)) (x : Fin n) : ℝ := volume F {x}

variable {F : Finset (Fin n × Fin n)}

lemma finsetIndicator_nonneg (S : Finset (Fin n)) (x : Fin n) : 0 ≤ finsetIndicator S x := by
  unfold finsetIndicator
  split_ifs <;> norm_num

lemma edgeSum_mono {a b : Fin n → ℝ} (h : ∀ x, a x ≤ b x) : edgeSum F a ≤ edgeSum F b :=
  sum_le_sum fun T _ => add_le_add (h T.1) (h T.2)

lemma edgeSum_nonneg {a : Fin n → ℝ} (h : ∀ x, 0 ≤ a x) : 0 ≤ edgeSum F a :=
  sum_nonneg fun T _ => add_nonneg (h T.1) (h T.2)

lemma edgeVariation_nonneg (a : Fin n → ℝ) : 0 ≤ edgeVariation F a :=
  sum_nonneg fun _ _ => abs_nonneg _

lemma edgeEnergy_nonneg (f : Fin n → ℝ) : 0 ≤ edgeEnergy F f :=
  sum_nonneg fun _ _ => sq_nonneg _

lemma volume_nonneg (S : Finset (Fin n)) : 0 ≤ volume F S :=
  edgeSum_nonneg (finsetIndicator_nonneg S)

lemma vertexDegree_nonneg (x : Fin n) : 0 ≤ vertexDegree F x := volume_nonneg _

lemma edgeSum_eq_sum_degree (a : Fin n → ℝ) : edgeSum F a = ∑ x, vertexDegree F x * a x := by
  unfold vertexDegree volume edgeSum
  simp only [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun T _ => ?_
  simp only [finsetIndicator, mem_singleton, add_mul, ite_mul, one_mul, zero_mul, sum_add_distrib,
    sum_ite_eq, mem_univ, ite_true]

lemma le_edgeSum_of_degree {W : Finset (Fin n)} {d : ℝ} (hdeg : ∀ x ∈ W, d ≤ vertexDegree F x)
    {a : Fin n → ℝ} (ha : ∀ x, 0 ≤ a x) : d * ∑ x ∈ W, a x ≤ edgeSum F a := by
  rw [edgeSum_eq_sum_degree, mul_sum]
  calc ∑ x ∈ W, d * a x ≤ ∑ x ∈ W, vertexDegree F x * a x :=
        sum_le_sum fun x hx => mul_le_mul_of_nonneg_right (hdeg x hx) (ha x)
    _ ≤ ∑ x, vertexDegree F x * a x :=
        sum_le_sum_of_subset_of_nonneg (subset_univ W) fun x _ _ =>
          mul_nonneg (vertexDegree_nonneg x) (ha x)

lemma variation_bound {φ : ℝ} (_hφ : 0 ≤ φ)
    (hcut : ∀ S, 2 * volume F S ≤ edgeSum F 1 → φ * volume F S ≤ cutSize F S) :
    ∀ (k : ℕ) (a : Fin n → ℝ), (univ.filter fun x => a x ≠ 0).card ≤ k → (∀ x, 0 ≤ a x) →
      2 * volume F (univ.filter fun x => a x ≠ 0) ≤ edgeSum F 1 →
      φ * edgeSum F a ≤ edgeVariation F a := by
  intro k
  induction k with
  | zero =>
    intro a hk _ _
    have ha : ∀ x, a x = 0 := fun x => by
      by_contra hx
      have : x ∈ univ.filter fun x => a x ≠ 0 := mem_filter.mpr ⟨mem_univ x, hx⟩
      rw [card_eq_zero.mp (Nat.le_zero.mp hk)] at this
      exact absurd this (notMem_empty x)
    have h0 : edgeSum F a = 0 := sum_eq_zero fun T _ => by rw [ha, ha, add_zero]
    rw [h0, mul_zero]
    exact edgeVariation_nonneg a
  | succ k ih =>
    intro a hk ha hvol
    set S := univ.filter fun x => a x ≠ 0 with hSdef
    have hmem : ∀ x, x ∈ S ↔ a x ≠ 0 := fun x => by simp [hSdef]
    rcases S.eq_empty_or_nonempty with hS | hS
    · have ha0 : ∀ x, a x = 0 := fun x => by
        by_contra hx
        have := (hmem x).mpr hx
        rw [hS] at this
        exact absurd this (notMem_empty x)
      have h0 : edgeSum F a = 0 := sum_eq_zero fun T _ => by rw [ha0, ha0, add_zero]
      rw [h0, mul_zero]
      exact edgeVariation_nonneg a
    obtain ⟨x₀, hx₀, hmin⟩ := exists_min_image S a hS
    set t := a x₀ with htdef
    have ht : 0 < t := lt_of_le_of_ne (ha x₀) (Ne.symm ((hmem x₀).mp hx₀))
    set a' : Fin n → ℝ := fun x => if x ∈ S then a x - t else 0 with ha'def
    have ha' : ∀ x, 0 ≤ a' x := fun x => by
      simp only [ha'def]
      split_ifs with hx
      · linarith [hmin x hx]
      · exact le_refl 0
    have hsub : (univ.filter fun x => a' x ≠ 0) ⊆ S.erase x₀ := fun x hx => by
      have hx' := (mem_filter.mp hx).2
      simp only [ha'def] at hx'
      split_ifs at hx' with hxS
      · refine mem_erase.mpr ⟨fun h => hx' ?_, hxS⟩
        rw [h, htdef, sub_self]
      · exact absurd rfl hx'
    have hcard : (univ.filter fun x => a' x ≠ 0).card ≤ k := by
      have := card_le_card hsub
      rw [card_erase_of_mem hx₀] at this
      omega
    have hvol' : 2 * volume F (univ.filter fun x => a' x ≠ 0) ≤ edgeSum F 1 := by
      refine le_trans ?_ hvol
      have : volume F (univ.filter fun x => a' x ≠ 0) ≤ volume F S :=
        edgeSum_mono fun x => by
          unfold finsetIndicator
          by_cases h1 : x ∈ univ.filter fun x => a' x ≠ 0
          · have h2 := erase_subset x₀ S (hsub h1)
            simp only [h1, h2, ↓reduceIte, le_refl]
          · simp only [h1, ↓reduceIte]
            split_ifs <;> norm_num
      linarith
    have hih := ih a' hcard ha' hvol'
    have hpoint : ∀ x, a x = t * finsetIndicator S x + a' x := fun x => by
      simp only [ha'def, finsetIndicator]
      split_ifs with hx
      · ring
      · have : a x = 0 := by
          by_contra h
          exact hx ((hmem x).mpr h)
        rw [this]
        ring
    have habs : ∀ x y, |a x - a y| = t * |finsetIndicator S x - finsetIndicator S y| +
        |a' x - a' y| := fun x y => by
      have hx0 : x ∉ S → a x = 0 := fun hx => by
        by_contra h
        exact hx ((hmem x).mpr h)
      have hy0 : y ∉ S → a y = 0 := fun hy => by
        by_contra h
        exact hy ((hmem y).mpr h)
      simp only [ha'def, finsetIndicator]
      by_cases hx : x ∈ S <;> by_cases hy : y ∈ S <;> simp only [hx, hy, ↓reduceIte]
      · rw [show a x - t - (a y - t) = a x - a y by ring]
        simp
      · have := hmin x hx
        rw [hy0 hy, sub_zero, sub_zero, sub_zero, abs_of_nonneg (by linarith),
          abs_of_nonneg (by linarith)]
        norm_num
        rw [abs_of_nonneg (show (0 : ℝ) ≤ a x - t by linarith)]
        ring
      · have := hmin y hy
        rw [hx0 hx, zero_sub, zero_sub, zero_sub, abs_neg, abs_neg, abs_neg,
          abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
        norm_num
        rw [abs_of_nonneg (show (0 : ℝ) ≤ a y - t by linarith)]
        ring
      · rw [hx0 hx, hy0 hy]
        norm_num
    have hsum : edgeSum F a = t * volume F S + edgeSum F a' := by
      unfold volume edgeSum
      rw [mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun T _ => ?_
      rw [hpoint T.1, hpoint T.2]
      ring
    have hvar : edgeVariation F a = t * cutSize F S + edgeVariation F a' := by
      unfold cutSize edgeVariation
      rw [mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun T _ => habs T.1 T.2
    have hc := hcut S hvol
    rw [hsum, hvar, mul_add]
    nlinarith

lemma support_sq (h : Fin n → ℝ) :
    (univ.filter fun x => h x ^ 2 ≠ 0) = univ.filter fun x => h x ≠ 0 := by
  ext x
  simp

lemma energy_bound {φ : ℝ} (hφ : 0 ≤ φ)
    (hcut : ∀ S, 2 * volume F S ≤ edgeSum F 1 → φ * volume F S ≤ cutSize F S)
    {h : Fin n → ℝ} (hh : ∀ x, 0 ≤ h x)
    (hvol : 2 * volume F (univ.filter fun x => h x ≠ 0) ≤ edgeSum F 1) :
    φ ^ 2 * edgeSum F (fun x => h x ^ 2) ≤ 2 * edgeEnergy F h := by
  set D := edgeSum F (fun x => h x ^ 2) with hD
  have hA := variation_bound hφ hcut _ (fun x => h x ^ 2) le_rfl (fun x => sq_nonneg (h x))
    (by rw [support_sq]; exact hvol)
  have hV : edgeVariation F (fun x => h x ^ 2) =
      ∑ T ∈ F, |h T.1 - h T.2| * (h T.1 + h T.2) := by
    unfold edgeVariation
    refine sum_congr rfl fun T _ => ?_
    rw [show h T.1 ^ 2 - h T.2 ^ 2 = (h T.1 - h T.2) * (h T.1 + h T.2) by ring, abs_mul,
      abs_of_nonneg (add_nonneg (hh T.1) (hh T.2))]
  have hCS := sum_mul_sq_le_sq_mul_sq F (fun T => |h T.1 - h T.2|) (fun T => h T.1 + h T.2)
  have hsq : ∑ T ∈ F, |h T.1 - h T.2| ^ 2 = edgeEnergy F h := by
    unfold edgeEnergy
    exact sum_congr rfl fun T _ => sq_abs _
  have hplus : ∑ T ∈ F, (h T.1 + h T.2) ^ 2 ≤ 2 * D := by
    rw [hD, edgeSum, mul_sum]
    exact sum_le_sum fun T _ => by nlinarith [sq_nonneg (h T.1 - h T.2)]
  rw [← hV, hsq] at hCS
  have hD0 : 0 ≤ D := edgeSum_nonneg fun x => sq_nonneg (h x)
  have hE0 : 0 ≤ edgeEnergy F h := edgeEnergy_nonneg h
  have h1 : (φ * D) ^ 2 ≤ edgeEnergy F h * (2 * D) := by
    have hφD : 0 ≤ φ * D := mul_nonneg hφ hD0
    calc (φ * D) ^ 2 ≤ edgeVariation F (fun x => h x ^ 2) ^ 2 := pow_le_pow_left₀ hφD hA 2
      _ ≤ _ := hCS
      _ ≤ edgeEnergy F h * (2 * D) := mul_le_mul_of_nonneg_left hplus hE0
  rcases hD0.lt_or_eq with hpos | hzero
  · have h2 : φ ^ 2 * D * D ≤ 2 * edgeEnergy F h * D := by nlinarith
    exact le_of_mul_le_mul_right h2 hpos
  · rw [← hzero, mul_zero]
    linarith

lemma finsetIndicator_univ (x : Fin n) : finsetIndicator univ x = 1 := by
  simp [finsetIndicator]

lemma exists_median (f : Fin n → ℝ) : ∃ c : ℝ,
    2 * volume F (univ.filter fun x => c < f x) ≤ edgeSum F 1 ∧
      2 * volume F (univ.filter fun x => f x < c) ≤ edgeSum F 1 := by
  have h1 : 0 ≤ edgeSum F 1 := edgeSum_nonneg fun _ => zero_le_one
  have hempty : volume F (∅ : Finset (Fin n)) = 0 := by
    unfold volume edgeSum finsetIndicator
    simp
  rcases (univ : Finset (Fin n)).eq_empty_or_nonempty with hu | hu
  · refine ⟨0, ?_, ?_⟩
    · have : (univ.filter fun x : Fin n => (0 : ℝ) < f x) = ∅ := by rw [hu, filter_empty]
      rw [this, hempty]
      linarith
    · have : (univ.filter fun x : Fin n => f x < 0) = ∅ := by rw [hu, filter_empty]
      rw [this, hempty]
      linarith
  set P : ℝ → Prop := fun t => 2 * volume F (univ.filter fun x => t < f x) ≤ edgeSum F 1
  obtain ⟨xm, -, hxm⟩ := exists_max_image univ f hu
  have hcand : (univ.filter fun x => P (f x)).Nonempty := by
    refine ⟨xm, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
    have : (univ.filter fun x => f xm < f x) = ∅ :=
      filter_eq_empty_iff.mpr fun x _ => not_lt.mpr (hxm x (mem_univ x))
    simp only [P, this, hempty]
    linarith
  obtain ⟨xc, hxc, hcmin⟩ := exists_min_image _ f hcand
  refine ⟨f xc, (mem_filter.mp hxc).2, ?_⟩
  set B := univ.filter fun x => f x < f xc with hB
  rcases B.eq_empty_or_nonempty with hB0 | hB0
  · rw [hB0, hempty]
    linarith
  obtain ⟨x', hx'B, hx'max⟩ := exists_max_image B f hB0
  have hx'lt : f x' < f xc := (mem_filter.mp hx'B).2
  have hnot : ¬ P (f x') := fun hP =>
    absurd (hcmin x' (mem_filter.mpr ⟨mem_univ _, hP⟩)) (not_le.mpr hx'lt)
  have hcompl : ∀ x, finsetIndicator (univ.filter fun x => f x' < f x) x =
      1 - finsetIndicator B x := fun x => by
    simp only [finsetIndicator, mem_filter, mem_univ, true_and, hB]
    by_cases hx : f x < f xc
    · have : f x ≤ f x' := hx'max x (mem_filter.mpr ⟨mem_univ _, hx⟩)
      simp only [not_lt.mpr this, hx, ↓reduceIte]
      norm_num
    · simp only [lt_of_lt_of_le hx'lt (not_lt.mp hx), hx, ↓reduceIte]
      norm_num
  have hsplit : volume F (univ.filter fun x => f x' < f x) = edgeSum F 1 - volume F B := by
    unfold volume edgeSum
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun T _ => ?_
    rw [hcompl, hcompl]
    simp only [Pi.one_apply]
    ring
  simp only [P] at hnot
  rw [hsplit] at hnot
  linarith

end B0156
