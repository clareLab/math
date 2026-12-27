module

public import B0167.Graph.RandomWalk
public import Mathlib.Algebra.Field.GeomSum
public import Mathlib.Algebra.BigOperators.Field

@[expose] public section

namespace B0167

open Finset Real
open B0118 (IsWeight)

noncomputable section

variable {n : ℕ} {w : Matrix (Fin n) (Fin n) ℝ}

def slabLevel (c : ℝ) (i : ℕ) : ℝ := c * (2 ^ i - 1)

def slab (c : ℝ) (g : Fin n → ℝ) (i : ℕ) (x : Fin n) : ℝ :=
  min (max (g x) (slabLevel c i)) (slabLevel c (i + 1)) - slabLevel c i

theorem slabLevel_zero (c : ℝ) : slabLevel c 0 = 0 := by
  simp [slabLevel]

theorem slabLevel_succ_sub (c : ℝ) (i : ℕ) :
    slabLevel c (i + 1) - slabLevel c i = c * 2 ^ i := by
  unfold slabLevel
  rw [pow_succ]
  ring

theorem slabLevel_nonneg {c : ℝ} (hc : 0 ≤ c) (i : ℕ) : 0 ≤ slabLevel c i := by
  unfold slabLevel
  exact mul_nonneg hc (sub_nonneg.2 (one_le_pow₀ one_le_two))

theorem slabLevel_mono {c : ℝ} (hc : 0 ≤ c) : Monotone (slabLevel c) := by
  intro i j hij
  unfold slabLevel
  exact mul_le_mul_of_nonneg_left (sub_le_sub_right (pow_le_pow_right₀ one_le_two hij) 1) hc

theorem slab_nonneg {c : ℝ} (hc : 0 ≤ c) (g : Fin n → ℝ) (i : ℕ) (x : Fin n) :
    0 ≤ slab c g i x := by
  have h := slabLevel_mono hc (Nat.le_succ i)
  have : slabLevel c i ≤ min (max (g x) (slabLevel c i)) (slabLevel c (i + 1)) :=
    le_min (le_max_right _ _) h
  unfold slab
  linarith

theorem slab_le (c : ℝ) (g : Fin n → ℝ) (i : ℕ) (x : Fin n) : slab c g i x ≤ c * 2 ^ i := by
  rw [← slabLevel_succ_sub]
  have := min_le_right (max (g x) (slabLevel c i)) (slabLevel c (i + 1))
  unfold slab
  linarith

theorem slab_eq_zero_of_le {c : ℝ} (hc : 0 ≤ c) {g : Fin n → ℝ} {i : ℕ} {x : Fin n}
    (h : g x ≤ slabLevel c i) : slab c g i x = 0 := by
  unfold slab
  rw [max_eq_right h, min_eq_left (slabLevel_mono hc (Nat.le_succ i)), sub_self]

theorem lt_of_slab_pos {c : ℝ} (hc : 0 ≤ c) {g : Fin n → ℝ} {i : ℕ} {x : Fin n}
    (h : 0 < slab c g i x) : slabLevel c i < g x := by
  by_contra h'
  rw [slab_eq_zero_of_le hc (not_lt.1 h')] at h
  exact lt_irrefl 0 h

theorem slab_eq_of_le {c : ℝ} (hc : 0 ≤ c) {g : Fin n → ℝ} {i : ℕ} {x : Fin n}
    (h : slabLevel c (i + 1) ≤ g x) : slab c g i x = c * 2 ^ i := by
  unfold slab
  rw [max_eq_left ((slabLevel_mono hc (Nat.le_succ i)).trans h), min_eq_right h,
    slabLevel_succ_sub]

theorem sum_sq_slab_sub_le {c : ℝ} (hc : 0 ≤ c) (g : Fin n → ℝ) (N : ℕ) (x y : Fin n) :
    ∑ i ∈ range N, (slab c g i x - slab c g i y) ^ 2 ≤ (g x - g y) ^ 2 :=
  sum_sq_clamp_sub_le (slabLevel c) (slabLevel_mono hc) (g x) (g y) N

theorem exists_pow_two_near {c v : ℝ} (hc : 0 < c) (hv : 4 * c ≤ v) :
    ∃ m : ℕ, 2 ≤ m ∧ (2 : ℝ) ^ m ≤ v / c + 1 ∧ v / c + 1 < 2 ^ (m + 1) := by
  have h4 : 4 ≤ v / c := by
    rw [le_div_iff₀ hc]
    linarith
  obtain ⟨m, hm1, hm2⟩ := exists_nat_pow_near (by linarith : (1 : ℝ) ≤ v / c + 1) one_lt_two
  refine ⟨m, ?_, hm1, hm2⟩
  by_contra h
  have hm : m + 1 ≤ 2 := by omega
  have : (2 : ℝ) ^ (m + 1) ≤ 2 ^ 2 := pow_le_pow_right₀ one_le_two hm
  linarith

theorem sq_le_sum_sq_slab {c : ℝ} (hc : 0 < c) {g : Fin n → ℝ} {x : Fin n} (hv : 4 * c ≤ g x)
    {N : ℕ} (hN : g x ≤ slabLevel c N) :
    g x ^ 2 ≤ 16 * ∑ i ∈ range N, slab c g i x ^ 2 := by
  obtain ⟨m, hm2, hm1, hm3⟩ := exists_pow_two_near hc hv
  obtain ⟨i, rfl⟩ : ∃ i, m = i + 1 := ⟨m - 1, by omega⟩
  have hfull : slabLevel c (i + 1) ≤ g x := by
    have h := (le_div_iff₀ hc).1 (show (2 : ℝ) ^ (i + 1) - 1 ≤ g x / c by linarith)
    unfold slabLevel
    linarith
  have hslab := slab_eq_of_le hc.le hfull
  have hiN : i < N := by
    by_contra h
    have h1 : slabLevel c N ≤ slabLevel c i := slabLevel_mono hc.le (not_lt.1 h)
    have h2 := slabLevel_succ_sub c i
    have h3 : 0 < c * 2 ^ i := by positivity
    linarith
  have hbig : g x ≤ 4 * (c * 2 ^ i) := by
    have h := (div_lt_iff₀ hc).1 (show g x / c < 2 ^ (i + 1 + 1) - 1 by linarith)
    have e : (2 : ℝ) ^ (i + 1 + 1) = 4 * 2 ^ i := by
      rw [pow_succ, pow_succ]
      ring
    rw [e] at h
    linarith
  have hg0 : 0 ≤ g x := by linarith
  have hsq : g x ^ 2 ≤ (4 * (c * 2 ^ i)) ^ 2 := pow_le_pow_left₀ hg0 hbig 2
  have hle : slab c g i x ^ 2 ≤ ∑ j ∈ range N, slab c g j x ^ 2 :=
    Finset.single_le_sum (f := fun j => slab c g j x ^ 2) (fun j _ => sq_nonneg _)
      (Finset.mem_range.2 hiN)
  rw [hslab] at hle
  nlinarith

theorem sum_sq_scale_le {c : ℝ} (hc : 0 < c) {g : Fin n → ℝ} {x : Fin n} (hv : 4 * c ≤ g x)
    (N : ℕ) :
    ∑ i ∈ range N, (if 0 < slab c g i x then (c * 2 ^ i) ^ 2 else 0) ≤ 25 / 12 * g x ^ 2 := by
  obtain ⟨m, hm2, hm1, hm3⟩ := exists_pow_two_near hc hv
  have hact : ∀ i, 0 < slab c g i x → i < m + 1 := by
    intro i hi
    have h := lt_of_slab_pos hc.le hi
    unfold slabLevel at h
    have h1 : (2 : ℝ) ^ i - 1 < g x / c := by
      rw [lt_div_iff₀ hc]
      linarith
    exact (pow_lt_pow_iff_right₀ (one_lt_two : (1 : ℝ) < 2)).1
      (by linarith : (2 : ℝ) ^ i < 2 ^ (m + 1))
  have hgeom : ∑ i ∈ range (m + 1), (4 : ℝ) ^ i ≤ 4 / 3 * ((2 : ℝ) ^ m) ^ 2 := by
    have e : ((2 : ℝ) ^ m) ^ 2 = 4 ^ m := by
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num
    rw [geom_sum_eq (by norm_num : (4 : ℝ) ≠ 1), e, pow_succ]
    have : (0 : ℝ) ≤ 4 ^ m := by positivity
    rw [div_le_iff₀ (by norm_num)]
    nlinarith
  have hm0 : (0 : ℝ) ≤ 2 ^ m := by positivity
  have hsq : ((2 : ℝ) ^ m) ^ 2 ≤ (g x / c + 1) ^ 2 := pow_le_pow_left₀ hm0 hm1 2
  calc ∑ i ∈ range N, (if 0 < slab c g i x then (c * 2 ^ i) ^ 2 else 0)
      ≤ ∑ i ∈ range (m + 1), (c * 2 ^ i) ^ 2 := by
        rw [← Finset.sum_filter]
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun i _ _ => sq_nonneg _
        intro i hi
        rw [Finset.mem_filter] at hi
        exact Finset.mem_range.2 (hact i hi.2)
    _ = c ^ 2 * ∑ i ∈ range (m + 1), (4 : ℝ) ^ i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [mul_pow, ← pow_mul, mul_comm i 2, pow_mul]
        norm_num
    _ ≤ c ^ 2 * (4 / 3 * (g x / c + 1) ^ 2) := by
        refine mul_le_mul_of_nonneg_left (hgeom.trans ?_) (sq_nonneg c)
        linarith
    _ = 4 / 3 * (g x + c) ^ 2 := by
        have e : g x / c + 1 = (g x + c) / c := by field_simp
        rw [e, div_pow, mul_left_comm, mul_div_cancel₀ _ (pow_ne_zero 2 hc.ne')]
    _ ≤ 25 / 12 * g x ^ 2 := by
        have h5 : g x + c ≤ 5 / 4 * g x := by linarith
        have h6 : 0 ≤ g x + c := by linarith
        nlinarith [mul_le_mul h5 h5 h6 (by linarith)]

theorem edgeEnergy_div (w : Matrix (Fin n) (Fin n) ℝ) (g : Fin n → ℝ) (t : ℝ) :
    edgeEnergy w (fun x => g x / t) = edgeEnergy w g / t ^ 2 := by
  unfold edgeEnergy
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun y _ => ?_
  split_ifs
  · rw [← sub_div, div_pow, mul_div_assoc]
  · rw [zero_div]

theorem sum_ite_pos_eq_card_mul {f : Fin n → ℝ} (t : ℝ) :
    ∑ x, (if 0 < f x then t else 0) = (univ.filter fun x => 0 < f x).card * t := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]

theorem sum_sq_slab_le {c : ℝ} (hc : 0 ≤ c) (g : Fin n → ℝ) (i : ℕ) :
    ∑ x, slab c g i x ^ 2 ≤
      (univ.filter fun x => 0 < slab c g i x).card * (c * 2 ^ i) ^ 2 := by
  rw [← sum_ite_pos_eq_card_mul]
  refine Finset.sum_le_sum fun x _ => ?_
  have h0 := slab_nonneg hc g i x
  have h1 := slab_le c g i x
  split_ifs with h
  · exact pow_le_pow_left₀ h0 h1 2
  · rw [le_antisymm (not_lt.1 h) h0]
    simp

theorem exists_flat_test (hw : ∀ i j, 0 ≤ w i j) {g : Fin n → ℝ} (hg0 : ∀ x, 0 ≤ g x)
    (hg : g ≠ 0) (hD : 0 < edgeEnergy w g) :
    ∃ h : Fin n → ℝ, (∀ x, 0 ≤ h x ∧ h x ≤ 1) ∧ (∀ x, 0 < h x → 0 < g x) ∧
      1 ≤ (univ.filter fun x => 0 < h x).card ∧
      ((univ.filter fun x => 0 < h x).card : ℝ) ≤ 64 * ∑ x, h x ^ 2 ∧
      edgeEnergy w h * ∑ x, g x ^ 2 ≤
        48 * edgeEnergy w g * (univ.filter fun x => 0 < h x).card := by
  set P := univ.filter fun x => 0 < g x with hP
  have hPne : P.Nonempty := by
    obtain ⟨x, hx⟩ := Function.ne_iff.1 hg
    exact ⟨x, Finset.mem_filter.2 ⟨mem_univ x, lt_of_le_of_ne (hg0 x) (Ne.symm hx)⟩⟩
  set c := P.inf' hPne g / 4 with hc
  have hc0 : 0 < c := by
    have : 0 < P.inf' hPne g := (Finset.lt_inf'_iff hPne).2 fun x hx => (Finset.mem_filter.1 hx).2
    positivity
  have hcv : ∀ x, 0 < g x → 4 * c ≤ g x := fun x hx => by
    have e : 4 * c = P.inf' hPne g := by
      rw [hc]
      ring
    rw [e]
    exact Finset.inf'_le g (Finset.mem_filter.2 ⟨mem_univ x, hx⟩)
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt ((∑ x, g x) / c + 1) (one_lt_two : (1 : ℝ) < 2)
  have hgN : ∀ x, g x ≤ slabLevel c N := fun x => by
    have h1 : g x ≤ ∑ y, g y := Finset.single_le_sum (fun y _ => hg0 y) (mem_univ x)
    have h2 := (div_lt_iff₀ hc0).1 (show (∑ y, g y) / c < 2 ^ N - 1 by linarith)
    unfold slabLevel
    linarith
  set G : ℕ → Fin n → ℝ := fun i => slab c g i with hG
  set Q := ∑ x, g x ^ 2 with hQ
  set S := ∑ i ∈ range N, ∑ x, G i x ^ 2 with hS
  set b : ℕ → ℝ := fun i => ((univ.filter fun x => 0 < G i x).card : ℝ) with hb
  have hQ0 : 0 < Q := sum_sq_pos hg
  have hzero : ∀ x, ¬ 0 < g x → ∀ i, G i x = 0 := fun x hx i =>
    slab_eq_zero_of_le hc0.le ((not_lt.1 hx).trans (slabLevel_nonneg hc0.le i))
  have F1 : Q ≤ 16 * S := by
    rw [hQ, hS, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    by_cases hx : 0 < g x
    · exact sq_le_sum_sq_slab hc0 (hcv x hx) (hgN x)
    · rw [le_antisymm (not_lt.1 hx) (hg0 x), zero_pow two_ne_zero]
      exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => sq_nonneg _)
  have F2 : ∑ i ∈ range N, edgeEnergy w (G i) ≤ edgeEnergy w g :=
    sum_edgeEnergy_le hw (range N) G g (sum_sq_slab_sub_le hc0.le g N)
  have F3 : ∑ i ∈ range N, b i * (c * 2 ^ i) ^ 2 ≤ 25 / 12 * Q := by
    have e : ∀ i ∈ range N, b i * (c * 2 ^ i) ^ 2 =
        ∑ x, (if 0 < G i x then (c * 2 ^ i) ^ 2 else 0) := fun i _ => by
      rw [hb, sum_ite_pos_eq_card_mul]
    rw [Finset.sum_congr rfl e, Finset.sum_comm, hQ, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    by_cases hx : 0 < g x
    · exact sum_sq_scale_le hc0 (hcv x hx) N
    · refine le_of_eq_of_le (Finset.sum_eq_zero fun i _ => ?_) (by positivity)
      rw [hzero x hx i, ite_eq_right (lt_irrefl 0)]
  have F4 : ∀ i, ∑ x, G i x ^ 2 ≤ b i * (c * 2 ^ i) ^ 2 := fun i => sum_sq_slab_le hc0.le g i
  have hS0 : 0 < S := by linarith
  have hgood : ∃ i ∈ range N, 0 < ∑ x, G i x ^ 2 ∧
      edgeEnergy w (G i) * Q ≤ 48 * edgeEnergy w g * ∑ x, G i x ^ 2 ∧
      b i * (c * 2 ^ i) ^ 2 ≤ 64 * ∑ x, G i x ^ 2 := by
    by_contra hne
    have hstep : ∀ i ∈ range N, 0 < ∑ x, G i x ^ 2 →
        3072 * edgeEnergy w g * ∑ x, G i x ^ 2 <
          64 * edgeEnergy w (G i) * Q + 48 * edgeEnergy w g * (b i * (c * 2 ^ i) ^ 2) := by
      intro i hi hpos
      have h1 := edgeEnergy_nonneg hw (G i)
      have h2 : 0 ≤ b i * (c * 2 ^ i) ^ 2 := mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
      have h3 : 0 ≤ 48 * edgeEnergy w g * (b i * (c * 2 ^ i) ^ 2) :=
        mul_nonneg (mul_nonneg (by norm_num) hD.le) h2
      have h4 : 0 ≤ 64 * edgeEnergy w (G i) * Q := mul_nonneg (mul_nonneg (by norm_num) h1) hQ0.le
      by_cases hA : edgeEnergy w (G i) * Q ≤ 48 * edgeEnergy w g * ∑ x, G i x ^ 2
      · by_cases hB : b i * (c * 2 ^ i) ^ 2 ≤ 64 * ∑ x, G i x ^ 2
        · exact absurd ⟨i, hi, hpos, hA, hB⟩ hne
        · have := mul_lt_mul_of_pos_left (not_le.1 hB) (mul_pos (by norm_num : (0 : ℝ) < 48) hD)
          linarith
      · linarith
    have hle : ∀ i ∈ range N, 3072 * edgeEnergy w g * ∑ x, G i x ^ 2 ≤
        64 * edgeEnergy w (G i) * Q + 48 * edgeEnergy w g * (b i * (c * 2 ^ i) ^ 2) := by
      intro i hi
      rcases (Finset.sum_nonneg fun x (_ : x ∈ univ) => sq_nonneg (G i x)).eq_or_lt with h0 | hpos
      · rw [← h0, mul_zero]
        have h1 := edgeEnergy_nonneg hw (G i)
        have h2 : 0 ≤ b i * (c * 2 ^ i) ^ 2 := mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
        exact add_nonneg (mul_nonneg (mul_nonneg (by norm_num) h1) hQ0.le)
          (mul_nonneg (mul_nonneg (by norm_num) hD.le) h2)
      · exact (hstep i hi hpos).le
    have hlt : ∃ i ∈ range N, 3072 * edgeEnergy w g * ∑ x, G i x ^ 2 <
        64 * edgeEnergy w (G i) * Q + 48 * edgeEnergy w g * (b i * (c * 2 ^ i) ^ 2) := by
      obtain ⟨i, hi, hpos⟩ : ∃ i ∈ range N, (0 : ℝ) < ∑ x, G i x ^ 2 := by
        have : ∑ i ∈ range N, (0 : ℝ) < ∑ i ∈ range N, ∑ x, G i x ^ 2 := by
          rw [Finset.sum_const_zero]
          exact hS0
        exact Finset.exists_lt_of_sum_lt this
      exact ⟨i, hi, hstep i hi hpos⟩
    have hsum := Finset.sum_lt_sum hle hlt
    have e1 : ∑ i ∈ range N, 3072 * edgeEnergy w g * ∑ x, G i x ^ 2 =
        3072 * edgeEnergy w g * S := by
      rw [hS, Finset.mul_sum]
    have e2 : ∑ i ∈ range N,
        (64 * edgeEnergy w (G i) * Q + 48 * edgeEnergy w g * (b i * (c * 2 ^ i) ^ 2)) =
        64 * (∑ i ∈ range N, edgeEnergy w (G i)) * Q +
          48 * edgeEnergy w g * ∑ i ∈ range N, b i * (c * 2 ^ i) ^ 2 := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.mul_sum]
    rw [e1, e2] at hsum
    have hF2 := mul_le_mul_of_nonneg_right F2 hQ0.le
    have hF3 := mul_le_mul_of_nonneg_left F3 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 48) hD.le)
    have hF1 := mul_le_mul_of_nonneg_left F1 hD.le
    nlinarith [mul_pos hD hS0]
  obtain ⟨i, -, hpos, hA, hB⟩ := hgood
  set t := c * 2 ^ i with ht
  have ht0 : 0 < t := by positivity
  have hfilt : (univ.filter fun x => 0 < G i x / t) = univ.filter fun x => 0 < G i x := by
    ext x
    simp only [Finset.mem_filter, mem_univ, true_and]
    exact div_pos_iff_of_pos_right ht0
  refine ⟨fun x => G i x / t, fun x => ⟨div_nonneg (slab_nonneg hc0.le g i x) ht0.le, ?_⟩,
    fun x hx => ?_, ?_, ?_, ?_⟩
  · rw [div_le_one ht0]
    exact slab_le c g i x
  · have h1 : 0 < G i x := (div_pos_iff_of_pos_right ht0).1 hx
    exact lt_of_le_of_lt (slabLevel_nonneg hc0.le i) (lt_of_slab_pos hc0.le h1)
  · rw [hfilt]
    obtain ⟨x, hx⟩ : ∃ x, G i x ≠ 0 := by
      by_contra hall
      simp only [ne_eq, not_exists, not_not] at hall
      have h0 : ∑ x, G i x ^ 2 = 0 := Finset.sum_eq_zero fun x _ => by rw [hall x, sq, mul_zero]
      linarith
    exact Finset.card_pos.2 ⟨x, Finset.mem_filter.2 ⟨mem_univ x,
      lt_of_le_of_ne (slab_nonneg hc0.le g i x) (Ne.symm hx)⟩⟩
  · rw [hfilt]
    have e : ∑ x, (G i x / t) ^ 2 = (∑ x, G i x ^ 2) / t ^ 2 := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun x _ => div_pow _ _ _
    rw [e, mul_div_assoc', le_div_iff₀ (by positivity)]
    exact hB
  · rw [hfilt, edgeEnergy_div]
    have h4 := F4 i
    have hD0 := hD.le
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have h5 : 48 * edgeEnergy w g * ∑ x, G i x ^ 2 ≤ 48 * edgeEnergy w g * (b i * t ^ 2) :=
      mul_le_mul_of_nonneg_left h4 (by positivity)
    calc edgeEnergy w (G i) * Q ≤ 48 * edgeEnergy w g * ∑ x, G i x ^ 2 := hA
      _ ≤ 48 * edgeEnergy w g * (b i * t ^ 2) := h5
      _ = 48 * edgeEnergy w g * ((univ.filter fun x => 0 < G i x).card : ℝ) * t ^ 2 := by
          rw [hb]
          ring

end

end B0167
