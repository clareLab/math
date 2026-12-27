module

public import B0144.CycleConfigurations
public import Mathlib.Algebra.BigOperators.Intervals

@[expose] public noncomputable section

open Finset

namespace B0144

theorem sum_range_two_mul (g : ℕ → ℝ) (n : ℕ) :
    ∑ p ∈ range (2 * n), g p = ∑ u ∈ range n, (g (2 * u) + g (2 * u + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
      sum_range_succ]
    ring

theorem sum_range_add_of_periodic (g : ℕ → ℝ) (n : ℕ) (hg : ∀ p, g (p + n) = g p) (a : ℕ) :
    ∑ t ∈ range n, g (a + t) = ∑ t ∈ range n, g t := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [← ih]
    have h1 := sum_range_succ (fun t => g (a + t)) n
    have h2 := sum_range_succ' (fun t => g (a + t)) n
    simp only [add_zero] at h1 h2
    rw [hg] at h1
    have e : ∀ t, a + 1 + t = a + (t + 1) := fun t => by ring
    simp only [e]
    linarith

theorem abs_sub_le_sum_Ico (f : ℕ → ℝ) (a b : ℕ) (hab : a ≤ b) :
    |f b - f a| ≤ ∑ t ∈ Ico a b, |f (t + 1) - f t| := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    rw [sum_Ico_succ_top hab]
    have := abs_sub_le (f (b + 1)) (f b) (f a)
    linarith

theorem four_mul_abs_le (f : ℕ → ℝ) (n : ℕ) (h0 : f 0 = 0) (hn : f n = 0)
    (h2n : f (2 * n) = 0) (hsymm : ∀ t ≤ 2 * n, f (2 * n - t) = f t) (t₀ : ℕ)
    (ht₀ : t₀ ≤ 2 * n) : 4 * |f t₀| ≤ ∑ t ∈ range (2 * n), |f (t + 1) - f t| := by
  wlog h : t₀ ≤ n generalizing t₀
  · have := this (2 * n - t₀) (by omega) (by omega)
    rwa [hsymm t₀ ht₀] at this
  have e1 := sum_Ico_consecutive (fun t => |f (t + 1) - f t|) (Nat.zero_le t₀) h
  have e2 := sum_Ico_consecutive (fun t => |f (t + 1) - f t|) (Nat.zero_le n)
    (show n ≤ 2 * n - t₀ by omega)
  have e3 := sum_Ico_consecutive (fun t => |f (t + 1) - f t|) (Nat.zero_le (2 * n - t₀))
    (show 2 * n - t₀ ≤ 2 * n by omega)
  have a1 := abs_sub_le_sum_Ico f 0 t₀ (by omega)
  have a2 := abs_sub_le_sum_Ico f t₀ n h
  have a3 := abs_sub_le_sum_Ico f n (2 * n - t₀) (by omega)
  have a4 := abs_sub_le_sum_Ico f (2 * n - t₀) (2 * n) (by omega)
  simp only [h0, hn, h2n, hsymm t₀ ht₀, sub_zero, zero_sub, abs_neg] at a1 a2 a3 a4
  rw [range_eq_Ico]
  linarith

variable {ℓ : ℕ} [NeZero ℓ]

theorem sum_range_natCast (F : ZMod ℓ → ℝ) : ∑ u ∈ range ℓ, F u = ∑ i, F i :=
  sum_nbij' (fun u => (u : ZMod ℓ)) (fun i => i.val) (fun _ _ => mem_univ _)
    (fun i _ => mem_range.mpr (ZMod.val_lt i))
    (fun _ hu => ZMod.val_cast_of_lt (mem_range.mp hu)) (fun i _ => ZMod.natCast_zmod_val i)
    (fun _ _ => rfl)

theorem sum_sum_eq_sum_antidiagonal (F : ZMod ℓ → ZMod ℓ → ℝ) (c : ZMod ℓ) :
    ∑ i, ∑ j, F i j = ∑ s, ∑ u ∈ range ℓ, F u (s - c - u) := by
  have h : ∀ i, ∑ j, F i j = ∑ s, F i (s - c - i) := fun i =>
    (Fintype.sum_equiv (Equiv.subRight (c + i)) _ _ fun s => by
      simp only [Equiv.subRight_apply, sub_sub]).symm
  simp only [h]
  rw [sum_comm]
  exact sum_congr rfl fun s _ => (sum_range_natCast (fun u => F u (s - c - u))).symm

variable (A B : ZMod ℓ → ZMod ℓ → ℝ)

def antidiagonalSeq (s : ZMod ℓ) (p : ℕ) : ℝ :=
  if p % 2 = 0 then B ((p / 2 : ℕ) : ZMod ℓ) (s - ((p / 2 : ℕ) : ZMod ℓ))
  else A ((p / 2 : ℕ) : ZMod ℓ) (s - 1 - ((p / 2 : ℕ) : ZMod ℓ))

def antidiagonalVariation (s : ZMod ℓ) : ℝ :=
  ∑ p ∈ range (2 * ℓ), |antidiagonalSeq A B s (p + 1) - antidiagonalSeq A B s p|

omit [NeZero ℓ] in
theorem antidiagonalSeq_two_mul (s : ZMod ℓ) (u : ℕ) :
    antidiagonalSeq A B s (2 * u) = B u (s - u) := by
  have h1 : 2 * u % 2 = 0 := by omega
  have h2 : 2 * u / 2 = u := by omega
  simp [antidiagonalSeq, h1, h2]

omit [NeZero ℓ] in
theorem antidiagonalSeq_two_mul_add_one (s : ZMod ℓ) (u : ℕ) :
    antidiagonalSeq A B s (2 * u + 1) = A u (s - 1 - u) := by
  have h1 : (2 * u + 1) % 2 = 1 := by omega
  have h2 : (2 * u + 1) / 2 = u := by omega
  simp [antidiagonalSeq, h1, h2]

omit [NeZero ℓ] in
theorem antidiagonalSeq_add_two_mul (s : ZMod ℓ) (p : ℕ) :
    antidiagonalSeq A B s (p + 2 * ℓ) = antidiagonalSeq A B s p := by
  obtain ⟨u, rfl | rfl⟩ := Nat.even_or_odd' p
  · rw [show 2 * u + 2 * ℓ = 2 * (u + ℓ) by ring, antidiagonalSeq_two_mul,
      antidiagonalSeq_two_mul]
    push_cast
    rw [ZMod.natCast_self, add_zero]
  · rw [show 2 * u + 1 + 2 * ℓ = 2 * (u + ℓ) + 1 by ring, antidiagonalSeq_two_mul_add_one,
      antidiagonalSeq_two_mul_add_one]
    push_cast
    rw [ZMod.natCast_self, add_zero]

omit [NeZero ℓ] in
theorem antidiagonalSeq_mod (s : ZMod ℓ) (p : ℕ) :
    antidiagonalSeq A B s (p % (2 * ℓ)) = antidiagonalSeq A B s p := by
  have h : ∀ k y, antidiagonalSeq A B s (y + 2 * ℓ * k) = antidiagonalSeq A B s y := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro y
      rw [show y + 2 * ℓ * (k + 1) = y + 2 * ℓ * k + 2 * ℓ by ring, antidiagonalSeq_add_two_mul, ih]
  conv_rhs => rw [← Nat.mod_add_div p (2 * ℓ)]
  rw [h]

omit [NeZero ℓ] in
theorem antidiagonalSeq_eq_zero (hA : IsAdjacencyMatrix A) (hB : IsAdjacencyMatrix B) (s : ZMod ℓ)
    (p : ℕ) (hp : (p : ZMod ℓ) = s) : antidiagonalSeq A B s p = 0 := by
  obtain ⟨u, rfl | rfl⟩ := Nat.even_or_odd' p
  · rw [antidiagonalSeq_two_mul, ← hp]
    push_cast
    rw [show 2 * (u : ZMod ℓ) - u = u by ring]
    exact hB.2.2 _
  · rw [antidiagonalSeq_two_mul_add_one, ← hp]
    push_cast
    rw [show 2 * (u : ZMod ℓ) + 1 - 1 - u = u by ring]
    exact hA.2.2 _

omit [NeZero ℓ] in
theorem antidiagonalSeq_reflect (hA : IsAdjacencyMatrix A) (hB : IsAdjacencyMatrix B) (s : ZMod ℓ)
    (p q m : ℕ) (hpq : p + q = 2 * m) (hm : (m : ZMod ℓ) = s) :
    antidiagonalSeq A B s q = antidiagonalSeq A B s p := by
  obtain ⟨u, rfl | rfl⟩ := Nat.even_or_odd' p <;> obtain ⟨u', rfl | rfl⟩ := Nat.even_or_odd' q
  · rw [antidiagonalSeq_two_mul, antidiagonalSeq_two_mul]
    rw [show m = u + u' by omega] at hm
    push_cast at hm
    subst hm
    rw [add_sub_cancel_right, add_sub_cancel_left]
    exact hB.2.1 _ _
  · omega
  · omega
  · rw [antidiagonalSeq_two_mul_add_one, antidiagonalSeq_two_mul_add_one]
    rw [show m = u + u' + 1 by omega] at hm
    push_cast at hm
    subst hm
    rw [show (u : ZMod ℓ) + u' + 1 - 1 - u' = u by ring,
      show (u : ZMod ℓ) + u' + 1 - 1 - u = u' by ring]
    exact hA.2.1 _ _

omit [NeZero ℓ] in
theorem antidiagonalVariation_nonneg (s : ZMod ℓ) : 0 ≤ antidiagonalVariation A B s :=
  sum_nonneg fun _ _ => abs_nonneg _

theorem four_mul_antidiagonalSeq_le (hA : IsAdjacencyMatrix A) (hB : IsAdjacencyMatrix B)
    (s : ZMod ℓ) (p : ℕ) : 4 * |antidiagonalSeq A B s p| ≤ antidiagonalVariation A B s := by
  have hℓ : 0 < ℓ := Nat.pos_of_ne_zero (NeZero.ne ℓ)
  set r := s.val with hr
  have hrs : (r : ZMod ℓ) = s := ZMod.natCast_zmod_val s
  have hrl : r < ℓ := ZMod.val_lt s
  set f : ℕ → ℝ := fun t => antidiagonalSeq A B s (r + t) with hf
  have hzero : ∀ k, f (ℓ * k) = 0 := by
    intro k
    refine antidiagonalSeq_eq_zero A B hA hB s _ ?_
    push_cast
    rw [ZMod.natCast_self, zero_mul, add_zero, hrs]
  have h0 : f 0 = 0 := by simpa using hzero 0
  have hn : f ℓ = 0 := by simpa using hzero 1
  have h2n : f (2 * ℓ) = 0 := by simpa [mul_comm] using hzero 2
  have hsymm : ∀ t ≤ 2 * ℓ, f (2 * ℓ - t) = f t := by
    intro t ht
    refine antidiagonalSeq_reflect A B hA hB s (r + t) (r + (2 * ℓ - t)) (r + ℓ) (by omega) ?_
    push_cast
    rw [ZMod.natCast_self, add_zero, hrs]
  have hvar : ∑ t ∈ range (2 * ℓ), |f (t + 1) - f t| = antidiagonalVariation A B s := by
    have := sum_range_add_of_periodic
      (fun t => |antidiagonalSeq A B s (t + 1) - antidiagonalSeq A B s t|) (2 * ℓ)
      (fun t => by
        simp only [show t + 2 * ℓ + 1 = t + 1 + 2 * ℓ by ring, antidiagonalSeq_add_two_mul]) r
    unfold antidiagonalVariation
    rw [← this]
    simp only [hf, add_assoc]
  have ht₀ : (p + 2 * ℓ - r) % (2 * ℓ) ≤ 2 * ℓ := (Nat.mod_lt _ (by omega)).le
  have hft : f ((p + 2 * ℓ - r) % (2 * ℓ)) = antidiagonalSeq A B s p := by
    simp only [hf]
    rw [← antidiagonalSeq_mod A B s (r + _), Nat.add_mod_mod,
      show r + (p + 2 * ℓ - r) = p + 2 * ℓ by omega, Nat.add_mod_right, antidiagonalSeq_mod]
  rw [← hft, ← hvar]
  exact four_mul_abs_le f ℓ h0 hn h2n hsymm _ ht₀

theorem sum_antidiagonalVariation :
    ∑ s, antidiagonalVariation A B s = shiftCost A B 0 1 + shiftCost A B 1 0 := by
  have e1 : ∀ s, antidiagonalVariation A B s = ∑ u ∈ range ℓ,
      (|A u (s - 1 - u) - B u (s - 1 - u + 1)| + |A u (s - 1 - u) - B (u + 1) (s - 1 - u)|) := by
    intro s
    unfold antidiagonalVariation
    rw [sum_range_two_mul]
    refine sum_congr rfl fun u _ => ?_
    rw [show 2 * u + 1 + 1 = 2 * (u + 1) by ring, antidiagonalSeq_two_mul,
      antidiagonalSeq_two_mul_add_one, antidiagonalSeq_two_mul, abs_sub_comm (B _ _) (A _ _)]
    push_cast
    rw [show s - 1 - (u : ZMod ℓ) + 1 = s - u by ring, show s - ((u : ZMod ℓ) + 1) =
      s - 1 - u by ring]
  have e2 := sum_sum_eq_sum_antidiagonal
    (fun i j => |A i j - B i (j + 1)| + |A i j - B (i + 1) j|) 1
  simp only [e1]
  rw [← e2]
  simp only [shiftCost, add_zero, sum_add_distrib]

theorem sum_row_le (hA : IsAdjacencyMatrix A) (hB : IsAdjacencyMatrix B) (u : ZMod ℓ) :
    ∑ w, B u w ≤ (shiftCost A B 0 1 + shiftCost A B 1 0) / 4 := by
  rw [← sum_antidiagonalVariation A B, sum_div]
  have e : ∑ s, antidiagonalVariation A B s / 4 = ∑ w, antidiagonalVariation A B (u + w) / 4 :=
    (Fintype.sum_equiv (Equiv.addLeft u) _ _ fun _ => rfl).symm
  rw [e]
  refine sum_le_sum fun w _ => ?_
  have h := four_mul_antidiagonalSeq_le A B hA hB (u + w) (2 * u.val)
  rw [antidiagonalSeq_two_mul, ZMod.natCast_zmod_val, add_sub_cancel_left] at h
  have := le_abs_self (B u w)
  linarith

theorem sum_adjacency_row_le (hA : IsAdjacencyMatrix A) (hB : IsAdjacencyMatrix B)
    (u : ZMod ℓ) : ∑ j, A u j ≤ (shiftCost A B 0 1 + shiftCost A B 1 0) / 4 := by
  rw [← sum_antidiagonalVariation A B, sum_div]
  have e : ∑ s, antidiagonalVariation A B s / 4 = ∑ j, antidiagonalVariation A B (u + j + 1) / 4 :=
    (Fintype.sum_equiv (Equiv.addLeft (u + 1)) _ _ fun j => by
      simp only [Equiv.coe_addLeft]
      ring_nf).symm
  rw [e]
  refine sum_le_sum fun j _ => ?_
  have h := four_mul_antidiagonalSeq_le A B hA hB (u + j + 1) (2 * u.val + 1)
  rw [antidiagonalSeq_two_mul_add_one, ZMod.natCast_zmod_val,
    show u + j + 1 - 1 - u = j by ring] at h
  have := le_abs_self (A u j)
  linarith

theorem sum_abs_sub_row_le (hA : IsAdjacencyMatrix A) (hB : IsAdjacencyMatrix B)
    (x y : ZMod ℓ) :
    ∑ w, |B x w - B y w| ≤ (shiftCost A B 0 1 + shiftCost A B 1 0) / 2 := by
  have h1 := sum_row_le A B hA hB x
  have h2 := sum_row_le A B hA hB y
  have h3 : ∑ w, |B x w - B y w| ≤ ∑ w, B x w + ∑ w, B y w := by
    rw [← sum_add_distrib]
    refine sum_le_sum fun w _ => ?_
    have := hB.nonneg x w
    have := hB.nonneg y w
    rw [abs_le]
    constructor <;> linarith
  linarith

theorem meanShiftCost_le (hA : IsAdjacencyMatrix A) (hB : IsAdjacencyMatrix B) :
    meanShiftCost A B ≤ ℓ * ((shiftCost A B 0 1 + shiftCost A B 1 0) / 2) := by
  have hrow : ∀ i, ∑ j, |A i j - B (i + 0) (j + 0)| ≤
      (shiftCost A B 0 1 + shiftCost A B 1 0) / 2 := by
    intro i
    have h1 := sum_adjacency_row_le A B hA hB i
    have h2 := sum_row_le A B hA hB i
    have h3 : ∑ j, |A i j - B (i + 0) (j + 0)| ≤ ∑ j, A i j + ∑ j, B i j := by
      rw [← sum_add_distrib]
      refine sum_le_sum fun j _ => ?_
      have := hA.nonneg i j
      have := hB.nonneg i j
      simp only [add_zero]
      rw [abs_le]
      constructor <;> linarith
    linarith
  have hrow' : ∀ i, ∑ j, |A i j - B (i + 1) (j + 1)| ≤
      (shiftCost A B 0 1 + shiftCost A B 1 0) / 2 := by
    intro i
    have h1 := sum_adjacency_row_le A B hA hB i
    have h2 := sum_row_le A B hA hB (i + 1)
    have e : ∑ j, B (i + 1) (j + 1) = ∑ w, B (i + 1) w :=
      Fintype.sum_equiv (Equiv.addRight 1) _ _ fun _ => rfl
    have h3 : ∑ j, |A i j - B (i + 1) (j + 1)| ≤ ∑ j, A i j + ∑ j, B (i + 1) (j + 1) := by
      rw [← sum_add_distrib]
      refine sum_le_sum fun j _ => ?_
      have := hA.nonneg i j
      have := hB.nonneg (i + 1) (j + 1)
      rw [abs_le]
      constructor <;> linarith
    linarith
  have s1 := sum_le_sum fun i (_ : i ∈ univ) => hrow i
  have s2 := sum_le_sum fun i (_ : i ∈ univ) => hrow' i
  simp only [sum_const, card_univ, ZMod.card, nsmul_eq_mul] at s1 s2
  have e : meanShiftCost A B = (∑ i, ∑ j, |A i j - B (i + 0) (j + 0)| +
      ∑ i, ∑ j, |A i j - B (i + 1) (j + 1)|) / 2 := rfl
  rw [e]
  linarith

def cyclicDist (i j : ZMod ℓ) : ℕ :=
  min (i - j).val (j - i).val

omit [NeZero ℓ] in
theorem cyclicDist_add_one (i j : ZMod ℓ) : cyclicDist (i + 1) (j + 1) = cyclicDist i j := by
  simp only [cyclicDist, add_sub_add_right_eq_sub]

theorem cyclicDist_lt (i j : ZMod ℓ) : cyclicDist i j < ℓ :=
  lt_of_le_of_lt (min_le_left _ _) (ZMod.val_lt _)

theorem sub_eq_of_cyclicDist {i j : ZMod ℓ} {δ : ℕ} (h : cyclicDist i j = δ) :
    i - j = (δ : ZMod ℓ) ∨ i - j = -(δ : ZMod ℓ) := by
  unfold cyclicDist at h
  rcases min_choice (i - j).val (j - i).val with h' | h' <;> rw [h'] at h
  · left
    rw [← h, ZMod.natCast_zmod_val]
  · right
    rw [← h, ZMod.natCast_zmod_val, neg_sub]

theorem mem_of_natCast_eq {δ t : ℕ} (hδ : δ < ℓ) (ht : t < 2 * ℓ)
    (h : (t : ZMod ℓ) = (δ : ZMod ℓ) ∨ (t : ZMod ℓ) = -(δ : ZMod ℓ)) :
    t ∈ ({δ, ℓ + δ, ℓ - δ, 2 * ℓ - δ} : Finset ℕ) := by
  have hℓ : 0 < ℓ := Nat.pos_of_ne_zero (NeZero.ne ℓ)
  simp only [mem_insert, mem_singleton]
  rcases h with h | h
  · rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hδ] at h
    have hq : t / ℓ < 2 := (Nat.div_lt_iff_lt_mul hℓ).mpr ht
    have hdm := Nat.div_add_mod t ℓ
    rw [h] at hdm
    obtain ⟨q, hq'⟩ : ∃ q, t / ℓ = q := ⟨_, rfl⟩
    rw [hq'] at hq hdm
    rcases (show q = 0 ∨ q = 1 by omega) with rfl | rfl <;> omega
  · have h' : ((t + δ : ℕ) : ZMod ℓ) = 0 := by push_cast; rw [h, neg_add_cancel]
    rw [ZMod.natCast_eq_zero_iff] at h'
    obtain ⟨k, hk⟩ := h'
    have hk3 : k < 3 := by
      by_contra hc
      have : ℓ * 3 ≤ ℓ * k := Nat.mul_le_mul_left ℓ (by omega)
      omega
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl <;> omega

theorem sum_antidiagonalSeq_dist_le (hA : IsAdjacencyMatrix A) (hB : IsAdjacencyMatrix B)
    (s : ZMod ℓ) (δ : ℕ) (hδ : δ < ℓ) :
    ∑ p ∈ range (2 * ℓ), (if (p : ZMod ℓ) - s = (δ : ZMod ℓ) ∨ (p : ZMod ℓ) - s = -(δ : ZMod ℓ)
      then antidiagonalSeq A B s p else 0) ≤ antidiagonalVariation A B s := by
  set r := s.val
  have hrs : (r : ZMod ℓ) = s := ZMod.natCast_zmod_val s
  have hper : ∀ p, (fun p : ℕ => if (p : ZMod ℓ) - s = (δ : ZMod ℓ) ∨
      (p : ZMod ℓ) - s = -(δ : ZMod ℓ) then antidiagonalSeq A B s p else 0) (p + 2 * ℓ) =
      (fun p : ℕ => if (p : ZMod ℓ) - s = (δ : ZMod ℓ) ∨
      (p : ZMod ℓ) - s = -(δ : ZMod ℓ) then antidiagonalSeq A B s p else 0) p := by
    intro p
    simp only [antidiagonalSeq_add_two_mul]
    push_cast
    rw [ZMod.natCast_self, mul_zero, add_zero]
  rw [← sum_range_add_of_periodic _ (2 * ℓ) hper r]
  have e : ∀ t ∈ range (2 * ℓ), (if ((r + t : ℕ) : ZMod ℓ) - s = (δ : ZMod ℓ) ∨
      ((r + t : ℕ) : ZMod ℓ) - s = -(δ : ZMod ℓ) then antidiagonalSeq A B s (r + t) else 0) =
      (if (t : ZMod ℓ) = (δ : ZMod ℓ) ∨ (t : ZMod ℓ) = -(δ : ZMod ℓ)
        then antidiagonalSeq A B s (r + t) else 0) := by
    intro t _
    have hiff : (((r + t : ℕ) : ZMod ℓ) - s = (δ : ZMod ℓ) ∨
        ((r + t : ℕ) : ZMod ℓ) - s = -(δ : ZMod ℓ)) ↔
        ((t : ZMod ℓ) = (δ : ZMod ℓ) ∨ (t : ZMod ℓ) = -(δ : ZMod ℓ)) := by
      push_cast
      rw [hrs, add_sub_cancel_left]
    by_cases h : (t : ZMod ℓ) = (δ : ZMod ℓ) ∨ (t : ZMod ℓ) = -(δ : ZMod ℓ)
    · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
    · rw [ite_eq_right (fun h' => h (hiff.mp h')), ite_eq_right h]
  rw [sum_congr rfl e, ← sum_filter]
  have hsub : (range (2 * ℓ)).filter (fun t : ℕ => (t : ZMod ℓ) = (δ : ZMod ℓ) ∨
      (t : ZMod ℓ) = -(δ : ZMod ℓ)) ⊆ ({δ, ℓ + δ, ℓ - δ, 2 * ℓ - δ} : Finset ℕ) := by
    intro t ht
    rw [mem_filter, mem_range] at ht
    exact mem_of_natCast_eq hδ ht.1 ht.2
  have hcard := (card_le_card hsub).trans card_le_four
  have hle : ∀ t ∈ (range (2 * ℓ)).filter (fun t : ℕ => (t : ZMod ℓ) = (δ : ZMod ℓ) ∨
      (t : ZMod ℓ) = -(δ : ZMod ℓ)),
      antidiagonalSeq A B s (r + t) ≤ antidiagonalVariation A B s / 4 := by
    intro t _
    have := four_mul_antidiagonalSeq_le A B hA hB s (r + t)
    have := le_abs_self (antidiagonalSeq A B s (r + t))
    linarith
  have h1 := sum_le_sum hle
  rw [sum_const, nsmul_eq_mul] at h1
  have h2 : (((range (2 * ℓ)).filter (fun t : ℕ => (t : ZMod ℓ) = (δ : ZMod ℓ) ∨
      (t : ZMod ℓ) = -(δ : ZMod ℓ))).card : ℝ) ≤ 4 := by exact_mod_cast hcard
  have h3 := antidiagonalVariation_nonneg A B s
  nlinarith

theorem sum_ite_cyclicDist_eq_le (hA : IsAdjacencyMatrix A) (hB : IsAdjacencyMatrix B) (δ : ℕ)
    (hδ : δ < ℓ) :
    ∑ i, ∑ j, (if cyclicDist i j = δ then |A i j - B i j| + |A i j - B (i + 1) (j + 1)|
      else 0) ≤ 2 * (shiftCost A B 0 1 + shiftCost A B 1 0) := by
  have hle : ∀ i j, (if cyclicDist i j = δ then |A i j - B i j| + |A i j - B (i + 1) (j + 1)|
      else 0) ≤
      2 * (if i - j = (δ : ZMod ℓ) ∨ i - j = -(δ : ZMod ℓ) then A i j else 0) +
      (if i - j = (δ : ZMod ℓ) ∨ i - j = -(δ : ZMod ℓ) then B i j else 0) +
      (if (i + 1) - (j + 1) = (δ : ZMod ℓ) ∨ (i + 1) - (j + 1) = -(δ : ZMod ℓ)
        then B (i + 1) (j + 1) else 0) := by
    intro i j
    have h0 := hA.nonneg i j
    have h1 := hB.nonneg i j
    have h2 := hB.nonneg (i + 1) (j + 1)
    by_cases h : cyclicDist i j = δ
    · have hp := sub_eq_of_cyclicDist h
      have hp' : (i + 1) - (j + 1) = (δ : ZMod ℓ) ∨ (i + 1) - (j + 1) = -(δ : ZMod ℓ) := by
        rw [add_sub_add_right_eq_sub]
        exact hp
      rw [ite_eq_left h, ite_eq_left hp, ite_eq_left hp, ite_eq_left hp']
      have e1 : |A i j - B i j| ≤ A i j + B i j := by
        rw [abs_le]
        constructor <;> linarith
      have e2 : |A i j - B (i + 1) (j + 1)| ≤ A i j + B (i + 1) (j + 1) := by
        rw [abs_le]
        constructor <;> linarith
      linarith
    · rw [ite_eq_right h]
      split_ifs <;> linarith
  have hshift : ∑ i, ∑ j, (if (i + 1) - (j + 1) = (δ : ZMod ℓ) ∨
      (i + 1) - (j + 1) = -(δ : ZMod ℓ) then B (i + 1) (j + 1) else 0) =
      ∑ i, ∑ j, (if i - j = (δ : ZMod ℓ) ∨ i - j = -(δ : ZMod ℓ) then B i j else 0) :=
    Fintype.sum_equiv (Equiv.addRight 1) _ _ fun _ =>
      Fintype.sum_equiv (Equiv.addRight 1) _ _ fun _ => rfl
  have hseq : ∑ i, ∑ j, (if i - j = (δ : ZMod ℓ) ∨ i - j = -(δ : ZMod ℓ) then A i j else 0) +
      ∑ i, ∑ j, (if i - j = (δ : ZMod ℓ) ∨ i - j = -(δ : ZMod ℓ) then B i j else 0) =
      ∑ s, ∑ p ∈ range (2 * ℓ), (if (p : ZMod ℓ) - s = (δ : ZMod ℓ) ∨
        (p : ZMod ℓ) - s = -(δ : ZMod ℓ) then antidiagonalSeq A B s p else 0) := by
    rw [sum_sum_eq_sum_antidiagonal (fun i j => if i - j = (δ : ZMod ℓ) ∨
        i - j = -(δ : ZMod ℓ) then A i j else 0) 1,
      sum_sum_eq_sum_antidiagonal (fun i j => if i - j = (δ : ZMod ℓ) ∨
        i - j = -(δ : ZMod ℓ) then B i j else 0) 0, ← sum_add_distrib]
    refine sum_congr rfl fun s _ => ?_
    rw [← sum_add_distrib, sum_range_two_mul]
    refine sum_congr rfl fun u _ => ?_
    refine (add_comm _ _).trans ?_
    congr 1
    · rw [antidiagonalSeq_two_mul, sub_zero]
      push_cast
      rw [show (u : ZMod ℓ) - (s - u) = 2 * u - s by ring]
    · rw [antidiagonalSeq_two_mul_add_one]
      push_cast
      rw [show (u : ZMod ℓ) - (s - 1 - u) = 2 * u + 1 - s by ring]
  have hsum := sum_le_sum fun i (_ : i ∈ univ) => sum_le_sum fun j (_ : j ∈ univ) => hle i j
  simp only [sum_add_distrib, ← mul_sum] at hsum
  rw [hshift] at hsum
  have hvar := sum_le_sum fun s (_ : s ∈ univ) => sum_antidiagonalSeq_dist_le A B hA hB s δ hδ
  rw [sum_antidiagonalVariation A B, ← hseq] at hvar
  linarith

end B0144
