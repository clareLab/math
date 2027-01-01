module

public import B0206.Interpolation.Couple.Norm
public import Mathlib.Data.Nat.Log

@[expose] public section

noncomputable section

namespace B0206.Interpolation

open Finset

section Supremum

theorem iSup_le_of_le {ι : Type*} {f : ι → ℝ} {c : ℝ} (h : ∀ i, f i ≤ c) (hc : 0 ≤ c) :
    ⨆ i, f i ≤ c := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · rw [Real.iSup_of_isEmpty]
    exact hc
  · exact ciSup_le h

theorem le_iSup_of_finite {ι : Type*} [Finite ι] (f : ι → ℝ) (i : ι) : f i ≤ ⨆ i, f i :=
  le_ciSup (Set.finite_range f).bddAbove i

theorem iSup_nonneg_of_nonneg {ι : Type*} [Finite ι] {f : ι → ℝ} (h : ∀ i, 0 ≤ f i) :
    0 ≤ ⨆ i, f i := by
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i⟩⟩
  · rw [Real.iSup_of_isEmpty]
  · exact (h i).trans (le_iSup_of_finite f i)

variable {κ : Type*} [Fintype κ] {Y : κ → Type*} [∀ k, NormedAddCommGroup (Y k)]
  [∀ k, NormedSpace ℝ (Y k)]

theorem isNormFun_supNorm : IsNormFun fun y : (∀ k, Y k) => ⨆ k, ‖y k‖ where
  nonneg y := iSup_nonneg_of_nonneg fun k => norm_nonneg _
  add_le y z := iSup_le_of_le (fun k => (norm_add_le _ _).trans (add_le_add
    (le_iSup_of_finite (fun k => ‖y k‖) k) (le_iSup_of_finite (fun k => ‖z k‖) k)))
    (add_nonneg (iSup_nonneg_of_nonneg fun k => norm_nonneg _)
      (iSup_nonneg_of_nonneg fun k => norm_nonneg _))
  smul c y := by
    have key : ∀ (c : ℝ) (y : ∀ k, Y k), ⨆ k, ‖(c • y) k‖ ≤ |c| * ⨆ k, ‖y k‖ := by
      intro c y
      refine iSup_le_of_le (fun k => ?_)
        (mul_nonneg (abs_nonneg c) (iSup_nonneg_of_nonneg fun k => norm_nonneg _))
      rw [Pi.smul_apply, norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (le_iSup_of_finite (fun k => ‖y k‖) k) (abs_nonneg c)
    by_cases hc : c = 0
    · subst hc
      simp only [zero_smul, abs_zero, zero_mul, Pi.zero_apply, norm_zero]
      rcases isEmpty_or_nonempty κ with hκ | hκ
      · exact Real.iSup_of_isEmpty _
      · exact ciSup_const
    · refine le_antisymm (key c y) ?_
      have h := key c⁻¹ (c • y)
      rw [smul_smul, inv_mul_cancel₀ hc, one_smul, abs_inv] at h
      have hpos : 0 < |c| := abs_pos.2 hc
      calc |c| * ⨆ k, ‖y k‖ ≤ |c| * (|c|⁻¹ * ⨆ k, ‖(c • y) k‖) := by gcongr
        _ = ⨆ k, ‖(c • y) k‖ := by field_simp
  eq_zero y h := by
    funext k
    have h1 := le_iSup_of_finite (fun k => ‖y k‖) k
    rw [h] at h1
    exact norm_le_zero_iff.1 h1

theorem isNormFun_weightedSum (w : κ → ℕ) (hw : ∀ k, 1 ≤ w k) :
    IsNormFun fun y : (∀ k, Y k) => ∑ k, (w k : ℝ) * ‖y k‖ where
  nonneg y := sum_nonneg fun k _ => mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)
  add_le y z := by
    rw [← sum_add_distrib]
    refine sum_le_sum fun k _ => ?_
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (Nat.cast_nonneg _)
  smul c y := by
    rw [mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [Pi.smul_apply, norm_smul, Real.norm_eq_abs]
    ring
  eq_zero y h := by
    funext k
    have h0 := (sum_eq_zero_iff_of_nonneg fun k _ =>
      mul_nonneg (Nat.cast_nonneg (w k)) (norm_nonneg (y k))).1 h k (mem_univ k)
    have hwk : (0 : ℝ) < w k := by exact_mod_cast hw k
    exact norm_eq_zero.1 ((mul_eq_zero.1 h0).resolve_left hwk.ne')

end Supremum

section EllOne

variable {κ : Type*} [Fintype κ] {Y : κ → Type*} [∀ k, NormedAddCommGroup (Y k)]
  [∀ k, NormedSpace ℝ (Y k)]

omit [∀ k, NormedSpace ℝ (Y k)] in
theorem mul_le_kFun_weighted (w : κ → ℕ) (x : ∀ k, Y k) {t l : ℝ} (ht : 0 < t)
    (hW : t ≤ ∑ k ∈ univ.filter (fun k => l ≤ ‖x k‖), (w k : ℝ)) :
    t * l ≤ kFun (fun y : (∀ k, Y k) => ∑ k, (w k : ℝ) * ‖y k‖) (fun y => ⨆ k, ‖y k‖) t x := by
  refine le_kFun fun g => ?_
  set ζ := ⨆ k, ‖(x - g) k‖
  have hζ : ∀ k, ‖x k - g k‖ ≤ ζ := fun k => le_iSup_of_finite (fun k => ‖(x - g) k‖) k
  have hAg : 0 ≤ ∑ k, (w k : ℝ) * ‖g k‖ :=
    sum_nonneg fun k _ => mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)
  rcases le_or_gt l ζ with h | h
  · nlinarith
  · have h1 : ∑ k ∈ univ.filter (fun k => l ≤ ‖x k‖), (w k : ℝ) * (l - ζ) ≤
        ∑ k, (w k : ℝ) * ‖g k‖ := by
      refine (sum_le_sum fun k hk => ?_).trans (sum_le_sum_of_subset_of_nonneg
        (filter_subset _ _) fun k _ _ => mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _))
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      have hk' := (mem_filter.1 hk).2
      have := norm_sub_norm_le (x k) (g k)
      linarith [hζ k]
    rw [← sum_mul] at h1
    have h2 : t * (l - ζ) ≤ (∑ k ∈ univ.filter (fun k => l ≤ ‖x k‖), (w k : ℝ)) * (l - ζ) :=
      mul_le_mul_of_nonneg_right hW (by linarith)
    nlinarith

theorem weighted_norm_le_kNorm [∀ k, FiniteDimensional ℝ (Y k)] (w : κ → ℕ) (hw : ∀ k, 1 ≤ w k)
    {r : ℝ} (hr : 1 < r) (x : ∀ k, Y k) :
    (∑ k, (w k : ℝ) * ‖x k‖ ^ r) ^ (1 / r) ≤
      2 ^ (1 / r) *
        kNorm (fun y : ∀ k, Y k => ∑ k, (w k : ℝ) * ‖y k‖) (fun y => ⨆ k, ‖y k‖) r x := by
  have hr0 : 0 < r := by linarith
  set A : (∀ k, Y k) → ℝ := fun y => ∑ k, (w k : ℝ) * ‖y k‖
  set B : (∀ k, Y k) → ℝ := fun y => ⨆ k, ‖y k‖
  have hA : IsNormFun A := isNormFun_weightedSum w hw
  have hB : IsNormFun B := isNormFun_supNorm
  set n : κ → ℕ := fun k => ∑ l ∈ univ.filter (fun l => ‖x k‖ ≤ ‖x l‖), w l
  have hn : ∀ k, n k ≠ 0 := by
    intro k
    have : w k ≤ n k := single_le_sum (f := w) (fun l _ => Nat.zero_le _)
      (mem_filter.2 ⟨mem_univ k, le_rfl⟩)
    have := hw k
    omega
  set J : κ → ℕ := fun k => Nat.log 2 (n k)
  set K : ℕ → ℝ := fun j => kFun A B ((2 : ℝ) ^ (j : ℝ)) x
  have hxk : ∀ k, ‖x k‖ ≤ (2 : ℝ) ^ (-(J k : ℝ)) * K (J k) := by
    intro k
    have h1 : ((2 ^ J k : ℕ) : ℝ) ≤ ∑ l ∈ univ.filter (fun l => ‖x k‖ ≤ ‖x l‖), (w l : ℝ) := by
      rw [← Nat.cast_sum]
      exact_mod_cast Nat.pow_log_le_self 2 (hn k)
    have h2 : (2 : ℝ) ^ (J k : ℝ) * ‖x k‖ ≤ K (J k) := by
      refine mul_le_kFun_weighted w x (two_rpow_pos _) ?_
      rw [Real.rpow_natCast]
      exact_mod_cast h1
    calc ‖x k‖ = (2 : ℝ) ^ (-(J k : ℝ)) * ((2 : ℝ) ^ (J k : ℝ) * ‖x k‖) := by
          rw [← mul_assoc, ← Real.rpow_add two_pos, neg_add_cancel, Real.rpow_zero, one_mul]
      _ ≤ (2 : ℝ) ^ (-(J k : ℝ)) * K (J k) := mul_le_mul_of_nonneg_left h2 (two_rpow_nonneg _)
  have hfib : ∀ j : ℕ, ∑ k ∈ univ.filter (fun k => J k = j), (w k : ℝ) ≤ (2 : ℝ) ^ (j + 1) := by
    intro j
    rcases (univ.filter (fun k => J k = j)).eq_empty_or_nonempty with he | hne
    · rw [he, sum_empty]
      positivity
    · obtain ⟨k₀, hk₀, hmin⟩ := exists_min_image _ (fun k => ‖x k‖) hne
      have hsub : univ.filter (fun k => J k = j) ⊆ univ.filter (fun l => ‖x k₀‖ ≤ ‖x l‖) :=
        fun l hl => mem_filter.2 ⟨mem_univ l, hmin l hl⟩
      have h1 : ∑ k ∈ univ.filter (fun k => J k = j), w k ≤ n k₀ :=
        sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.zero_le _
      have h2 : n k₀ < 2 ^ (J k₀ + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
      have hJ : J k₀ = j := (mem_filter.1 hk₀).2
      rw [hJ] at h2
      rw [← Nat.cast_sum]
      exact_mod_cast (h1.trans h2.le)
  have hterm : ∀ j : ℕ, ∑ k ∈ univ.filter (fun k => J k = j), (w k : ℝ) * ‖x k‖ ^ r ≤
      2 * kTerm A B r (j : ℤ) x ^ r := by
    intro j
    have hKj : 0 ≤ K j := kFun_nonneg hA hB (two_rpow_nonneg _) x
    have hfj := hfib j
    set T := univ.filter (fun k => J k = j) with hT
    set c := ((2 : ℝ) ^ (-(j : ℝ)) * K j) ^ r
    calc ∑ k ∈ T, (w k : ℝ) * ‖x k‖ ^ r ≤ ∑ k ∈ T, (w k : ℝ) * c := by
          refine sum_le_sum fun k hk => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          have hJ : J k = j := (mem_filter.1 hk).2
          have := hxk k
          rw [hJ] at this
          exact Real.rpow_le_rpow (norm_nonneg _) this hr0.le
      _ = (∑ k ∈ T, (w k : ℝ)) * c := by rw [sum_mul]
      _ ≤ (2 : ℝ) ^ (j + 1) * c :=
          mul_le_mul_of_nonneg_right hfj (Real.rpow_nonneg (mul_nonneg
            (two_rpow_nonneg _) hKj) _)
      _ = 2 * kTerm A B r (j : ℤ) x ^ r := by
          have hKj' : 0 ≤ kFun A B ((2 : ℝ) ^ (j : ℝ)) x := hKj
          simp only [c, K, kTerm, Int.cast_natCast]
          rw [two_rpow_mul_rpow _ _ _ hKj', two_rpow_mul_rpow _ _ _ hKj', ← Real.rpow_natCast,
            ← mul_assoc, ← mul_assoc, ← Real.rpow_add two_pos]
          have e : ((j + 1 : ℕ) : ℝ) + -(j : ℝ) * r = -(j : ℝ) * (1 - 1 / r) * r + 1 := by
            push_cast
            field_simp
            ring
          rw [e, Real.rpow_add_one two_ne_zero]
          ring
  have hsum := kTerm_summable hA hB hr x
  have htot : ∑ k, (w k : ℝ) * ‖x k‖ ^ r ≤ 2 * ∑' j : ℤ, kTerm A B r j x ^ r := by
    have hmaps : ∀ k ∈ (univ : Finset κ), J k ∈ univ.image J := fun k _ => mem_image_of_mem J
      (mem_univ k)
    rw [← sum_fiberwise_of_maps_to hmaps]
    calc ∑ j ∈ univ.image J, ∑ k ∈ univ.filter (fun k => J k = j), (w k : ℝ) * ‖x k‖ ^ r
        ≤ ∑ j ∈ univ.image J, 2 * kTerm A B r (j : ℤ) x ^ r := sum_le_sum fun j _ => hterm j
      _ = 2 * ∑ j ∈ (univ.image J).image (fun j : ℕ => (j : ℤ)), kTerm A B r j x ^ r := by
          rw [← mul_sum]
          congr 1
          exact (sum_image (f := fun j : ℤ => kTerm A B r j x ^ r) (s := univ.image J)
            (g := fun j : ℕ => (j : ℤ)) fun a _ b _ hab => Nat.cast_injective hab).symm
      _ ≤ 2 * ∑' j : ℤ, kTerm A B r j x ^ r := by
          refine mul_le_mul_of_nonneg_left ?_ zero_le_two
          exact hsum.sum_le_tsum _ fun j _ => Real.rpow_nonneg (kTerm_nonneg hA hB r j x) _
  calc (∑ k, (w k : ℝ) * ‖x k‖ ^ r) ^ (1 / r)
      ≤ (2 * ∑' j : ℤ, kTerm A B r j x ^ r) ^ (1 / r) :=
        Real.rpow_le_rpow (sum_nonneg fun k _ => mul_nonneg (Nat.cast_nonneg _)
          (Real.rpow_nonneg (norm_nonneg _) _)) htot (by positivity)
    _ = 2 ^ (1 / r) * kNorm A B r x := by
        rw [Real.mul_rpow zero_le_two (tsum_nonneg fun j => Real.rpow_nonneg
          (kTerm_nonneg hA hB r j x) _)]
        rfl

end EllOne

end B0206.Interpolation
