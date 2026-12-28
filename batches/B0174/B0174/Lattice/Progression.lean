module

public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace B0174

open Finset

theorem card_le_of_abs_sub_le (c a θ : ℝ) (ha : 0 < a) (hθ : 0 ≤ θ) (n : ℤ) (J : Finset ℕ)
    (hJ : ∀ j ∈ J, |c + j * a - n| ≤ θ) : (J.card : ℝ) ≤ 2 * θ / a + 1 := by
  rcases J.eq_empty_or_nonempty with h | h
  · rw [h, card_empty, Nat.cast_zero]
    positivity
  have hsub : J ⊆ Icc (J.min' h) (J.max' h) := fun j hj =>
    mem_Icc.mpr ⟨J.min'_le j hj, J.le_max' j hj⟩
  have hcard := card_le_card hsub
  rw [Nat.card_Icc] at hcard
  have h0 := hJ _ (J.min'_mem h)
  have h1 := hJ _ (J.max'_mem h)
  have hle : J.min' h ≤ J.max' h := J.min'_le _ (J.max'_mem h)
  have hdiff : ((J.max' h : ℝ) - J.min' h) * a ≤ 2 * θ := by
    rw [abs_le] at h0 h1
    nlinarith
  have hdiv : (J.max' h : ℝ) - J.min' h ≤ 2 * θ / a := by
    rw [le_div_iff₀ ha]
    exact hdiff
  have hc : (J.card : ℝ) ≤ (J.max' h : ℝ) + 1 - J.min' h := by
    have : J.card ≤ J.max' h + 1 - J.min' h := hcard
    have h2 : ((J.max' h + 1 - J.min' h : ℕ) : ℝ) = (J.max' h : ℝ) + 1 - J.min' h := by
      rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
    rw [← h2]
    exact_mod_cast this
  linarith

theorem iterate_mem {α : Type*} (S : Finset α) (g : α → α) (hmap : ∀ y ∈ S, g y ∈ S) (j : ℕ) :
    ∀ y ∈ S, g^[j] y ∈ S := by
  induction j with
  | zero => exact fun y hy => hy
  | succ j ih =>
    intro y hy
    rw [Function.iterate_succ_apply']
    exact hmap _ (ih y hy)

theorem iterate_injOn {α : Type*} (S : Finset α) (g : α → α) (hmap : ∀ y ∈ S, g y ∈ S)
    (hinj : Set.InjOn g S) (j : ℕ) : Set.InjOn g^[j] S := by
  induction j with
  | zero => exact fun x _ y _ h => h
  | succ j ih =>
    intro x hx y hy h
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply'] at h
    exact ih hx hy (hinj (iterate_mem S g hmap j x hx) (iterate_mem S g hmap j y hy) h)

theorem card_filter_iterate_mem {α : Type*} [DecidableEq α] (S T : Finset α) (hT : T ⊆ S)
    (g : α → α) (hmap : ∀ y ∈ S, g y ∈ S) (hinj : Set.InjOn g S) (j : ℕ) :
    (S.filter fun y => g^[j] y ∈ T).card = T.card := by
  have hinjj := iterate_injOn S g hmap hinj j
  have himage : S.image g^[j] = S := by
    refine eq_of_subset_of_card_le (fun y hy => ?_) ?_
    · obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
      exact iterate_mem S g hmap j x hx
    · rw [card_image_of_injOn hinjj]
  have hfil : (S.filter fun y => g^[j] y ∈ T).image g^[j] = T := by
    ext t
    constructor
    · intro ht
      obtain ⟨x, hx, rfl⟩ := mem_image.mp ht
      exact (mem_filter.mp hx).2
    · intro ht
      have : t ∈ S.image g^[j] := by rw [himage]; exact hT ht
      obtain ⟨x, hx, rfl⟩ := mem_image.mp this
      exact mem_image.mpr ⟨x, mem_filter.mpr ⟨hx, ht⟩, rfl⟩
  calc (S.filter fun y => g^[j] y ∈ T).card
      = ((S.filter fun y => g^[j] y ∈ T).image g^[j]).card :=
        (card_image_of_injOn (hinjj.mono (fun x hx => (mem_filter.mp hx).1))).symm
    _ = T.card := by rw [hfil]

theorem iterate_shift {α : Type*} (S : Finset α) (g : α → α) (hmap : ∀ y ∈ S, g y ∈ S)
    (v : α → ℝ) (a : ℝ) (hv : ∀ y ∈ S, ∃ n : ℤ, v (g y) = v y + a + n) (j : ℕ) :
    ∀ y ∈ S, ∃ n : ℤ, v (g^[j] y) = v y + j * a + n := by
  induction j with
  | zero => exact fun y _ => ⟨0, by simp⟩
  | succ j ih =>
    intro y hy
    obtain ⟨n, hn⟩ := ih y hy
    obtain ⟨m, hm⟩ := hv _ (iterate_mem S g hmap j y hy)
    refine ⟨n + m, ?_⟩
    rw [Function.iterate_succ_apply', hm, hn]
    push_cast
    ring

theorem card_near_int_le_of_pos {α : Type*} [DecidableEq α] (S : Finset α) (g : α → α)
    (hmap : ∀ y ∈ S, g y ∈ S) (hinj : Set.InjOn g S) (v : α → ℝ) (a θ : ℝ)
    [DecidablePred fun y => ∃ n : ℤ, |v y - n| ≤ θ] (ha : 0 < a)
    (haθ : a ≤ θ) (hθ : θ ≤ 1 / 8) (hv : ∀ y ∈ S, ∃ n : ℤ, v (g y) = v y + a + n) :
    ((S.filter fun y => ∃ n : ℤ, |v y - n| ≤ θ).card : ℝ) ≤ 24 * θ * S.card := by
  classical
  set T := S.filter fun y => ∃ n : ℤ, |v y - n| ≤ θ with hTdef
  have hTS : T ⊆ S := filter_subset _ _
  set M := ⌊1 / (4 * a)⌋₊ with hM
  have h4a : 2 ≤ 1 / (4 * a) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hMlt : 1 / (4 * a) < M + 1 := Nat.lt_floor_add_one _
  have hMle : (M : ℝ) ≤ 1 / (4 * a) := Nat.floor_le (by positivity)
  have ha0 : a ≠ 0 := ha.ne'
  have hMa : (M : ℝ) * a ≤ 1 / 4 := by
    have := mul_le_mul_of_nonneg_right hMle ha.le
    calc (M : ℝ) * a ≤ 1 / (4 * a) * a := this
      _ = 1 / 4 := by
        rw [div_mul_eq_mul_div, one_mul, div_eq_div_iff (by positivity) (by norm_num)]
        ring
  have hMpos : 1 / (8 * a) ≤ M := by
    have h8 : 1 / (8 * a) = 1 / (4 * a) / 2 := by
      rw [div_div]
      congr 1
      ring
    rw [h8]
    linarith
  have hθ0 : 0 ≤ θ := ha.le.trans haθ
  have hy : ∀ y ∈ S, (((range M).filter fun j => g^[j] y ∈ T).card : ℝ) ≤ 2 * θ / a + 1 := by
    intro y hyS
    set J := (range M).filter fun j => g^[j] y ∈ T
    rcases J.eq_empty_or_nonempty with h | h
    · rw [h, card_empty, Nat.cast_zero]
      positivity
    obtain ⟨j0, hj0⟩ := h
    have hnear : ∀ j ∈ J, ∃ n : ℤ, |v y + j * a - n| ≤ θ := by
      intro j hj
      obtain ⟨_, hT⟩ := mem_filter.mp hj
      obtain ⟨_, n, hn⟩ := mem_filter.mp hT
      obtain ⟨m, hm⟩ := iterate_shift S g hmap v a hv j y hyS
      refine ⟨n - m, ?_⟩
      rw [hm] at hn
      have e : v y + j * a - ((n - m : ℤ) : ℝ) = v y + j * a + m - n := by
        push_cast
        ring
      rw [e]
      exact hn
    obtain ⟨n0, hn0⟩ := hnear j0 hj0
    refine card_le_of_abs_sub_le (v y) a θ ha hθ0 n0 J fun j hj => ?_
    obtain ⟨n, hn⟩ := hnear j hj
    have hjM : (j : ℝ) < M := by exact_mod_cast mem_range.mp (mem_filter.mp hj).1
    have hj0M : (j0 : ℝ) < M := by exact_mod_cast mem_range.mp (mem_filter.mp hj0).1
    have hnn : n = n0 := by
      have hlt : |((n - n0 : ℤ) : ℝ)| < 1 := by
        rw [abs_le] at hn hn0
        rw [abs_lt]
        push_cast
        have e1 : (j : ℝ) * a ≤ M * a := mul_le_mul_of_nonneg_right hjM.le ha.le
        have e2 : (j0 : ℝ) * a ≤ M * a := mul_le_mul_of_nonneg_right hj0M.le ha.le
        have e3 : 0 ≤ (j : ℝ) * a := mul_nonneg (Nat.cast_nonneg j) ha.le
        have e4 : 0 ≤ (j0 : ℝ) * a := mul_nonneg (Nat.cast_nonneg j0) ha.le
        constructor <;> linarith
      have : n - n0 = 0 := by
        have h' : |n - n0| < 1 := by exact_mod_cast hlt
        rw [abs_lt] at h'
        omega
      omega
    rw [← hnn]
    exact hn
  have hsum1 : ∑ j ∈ range M, (S.filter fun y => g^[j] y ∈ T).card = M * T.card := by
    rw [sum_congr rfl fun j _ => card_filter_iterate_mem S T hTS g hmap hinj j, sum_const,
      card_range, smul_eq_mul]
  have hsum2 : ∑ j ∈ range M, (S.filter fun y => g^[j] y ∈ T).card =
      ∑ y ∈ S, ((range M).filter fun j => g^[j] y ∈ T).card := by
    simp only [card_filter]
    exact sum_comm
  have hbound : ((M * T.card : ℕ) : ℝ) ≤ S.card * (2 * θ / a + 1) := by
    rw [← hsum1, hsum2, Nat.cast_sum]
    calc ∑ y ∈ S, (((range M).filter fun j => g^[j] y ∈ T).card : ℝ)
        ≤ ∑ _y ∈ S, (2 * θ / a + 1) := sum_le_sum hy
      _ = S.card * (2 * θ / a + 1) := by rw [sum_const, nsmul_eq_mul]
  push_cast at hbound
  have hS0 : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
  have hT0 : (0 : ℝ) ≤ T.card := Nat.cast_nonneg _
  have key : (T.card : ℝ) * (1 / (8 * a)) ≤ S.card * (2 * θ / a + 1) :=
    (mul_le_mul_of_nonneg_left hMpos hT0).trans
      (by linarith [hbound, mul_comm (T.card : ℝ) (M : ℝ)])
  have hfin : (T.card : ℝ) ≤ S.card * (2 * θ / a + 1) * (8 * a) := by
    have h8 : (T.card : ℝ) * (1 / (8 * a)) * (8 * a) = T.card := by field_simp
    rw [← h8]
    exact mul_le_mul_of_nonneg_right key (by positivity)
  have hexp : (S.card : ℝ) * (2 * θ / a + 1) * (8 * a) = S.card * (16 * θ + 8 * a) := by
    field_simp ; ring
  rw [hexp] at hfin
  nlinarith [mul_le_mul_of_nonneg_left haθ hS0]

theorem card_near_int_le {α : Type*} [DecidableEq α] (S : Finset α) (g : α → α)
    (hmap : ∀ y ∈ S, g y ∈ S) (hinj : Set.InjOn g S) (v : α → ℝ) (a θ : ℝ)
    [DecidablePred fun y => ∃ n : ℤ, |v y - n| ≤ θ] (ha : a ≠ 0)
    (haθ : |a| ≤ θ) (hθ : θ ≤ 1 / 8) (hv : ∀ y ∈ S, ∃ n : ℤ, v (g y) = v y + a + n) :
    ((S.filter fun y => ∃ n : ℤ, |v y - n| ≤ θ).card : ℝ) ≤ 24 * θ * S.card := by
  classical
  rcases lt_or_gt_of_ne ha with hneg | hpos
  · have hv' : ∀ y ∈ S, ∃ n : ℤ, (-v) (g y) = (-v) y + -a + n := by
      intro y hy
      obtain ⟨n, hn⟩ := hv y hy
      exact ⟨-n, by simp only [Pi.neg_apply, hn]; push_cast; ring⟩
    have h := card_near_int_le_of_pos S g hmap hinj (-v) (-a) θ (by linarith)
      (by rw [abs_of_neg hneg] at haθ; exact haθ) hθ hv'
    have heq : (S.filter fun y => ∃ n : ℤ, |(-v) y - n| ≤ θ) =
        S.filter fun y => ∃ n : ℤ, |v y - n| ≤ θ := by
      refine filter_congr fun y _ => ⟨fun ⟨n, hn⟩ => ⟨-n, ?_⟩, fun ⟨n, hn⟩ => ⟨-n, ?_⟩⟩
      · rw [← abs_neg]; convert hn using 2; simp only [Pi.neg_apply]; push_cast; ring
      · rw [← abs_neg]; convert hn using 2; simp only [Pi.neg_apply]; push_cast; ring
    rwa [heq] at h
  · exact card_near_int_le_of_pos S g hmap hinj v a θ hpos
      (by rw [abs_of_pos hpos] at haθ; exact haθ) hθ hv

end B0174
