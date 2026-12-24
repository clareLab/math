module

public import SelbergOrthogonality.ShortPrimes.Basic
public import Mathlib.Algebra.Order.Chebyshev

@[expose] public section

noncomputable section

open Finset Real ArithmeticFunction MeasureTheory Chebyshev

namespace Selberg.ShortPrimes

def errPsi (t : ℝ) : ℝ := ψ t - t

theorem delta_Ioc_eq_err {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    Delta (Set.Ioc x y) = errPsi y - errPsi x := by
  rw [delta_Ioc hx hxy, errPsi, errPsi]
  ring

theorem psi_add_sub_le {x d : ℝ} (hx : 0 ≤ x) (hd0 : 0 ≤ d) (hd : d ≤ 2) :
    ψ (x + d) - ψ x ≤ 2 * Real.log (x + 2) := by
  have hxd : x ≤ x + d := by linarith
  rw [psi, psi, ← sum_Ioc_consecutive _ (Nat.zero_le ⌊x⌋₊) (Nat.floor_le_floor hxd),
    add_sub_cancel_left]
  have hcard : (Ioc ⌊x⌋₊ ⌊x + d⌋₊).card ≤ 2 := by
    rw [Nat.card_Ioc]
    have h2 : ⌊x + d⌋₊ < ⌊x⌋₊ + 3 := by
      rw [Nat.floor_lt (by linarith)]
      push_cast
      linarith [Nat.lt_floor_add_one x]
    omega
  have hlog : ∀ n ∈ Ioc ⌊x⌋₊ ⌊x + d⌋₊, Λ n ≤ Real.log (x + 2) := by
    intro n hn
    have hn1 := mem_Ioc.mp hn
    have hpos : (0 : ℝ) < n := by exact_mod_cast Nat.zero_lt_of_lt hn1.1
    have hle : (n : ℝ) ≤ x + d := (Nat.le_floor_iff (by linarith)).mp hn1.2
    exact vonMangoldt_le_log.trans (Real.log_le_log hpos (by linarith))
  calc ∑ n ∈ Ioc ⌊x⌋₊ ⌊x + d⌋₊, Λ n ≤ ∑ n ∈ Ioc ⌊x⌋₊ ⌊x + d⌋₊, Real.log (x + 2) :=
        sum_le_sum hlog
    _ = (Ioc ⌊x⌋₊ ⌊x + d⌋₊).card * Real.log (x + 2) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ 2 * Real.log (x + 2) := by
        gcongr
        · exact Real.log_nonneg (by linarith)
        · exact_mod_cast hcard

theorem abs_errPsi_add_sub_le {x d : ℝ} (hx : 0 ≤ x) (hd0 : 0 ≤ d) (hd : d ≤ 2) :
    |errPsi (x + d) - errPsi x| ≤ 2 * Real.log (x + 2) + 2 := by
  have h1 := psi_add_sub_le hx hd0 hd
  have h2 : ψ x ≤ ψ (x + d) := psi_mono (by linarith)
  have h3 : 0 ≤ Real.log (x + 2) := Real.log_nonneg (by linarith)
  rw [errPsi, errPsi, abs_le]
  constructor <;> linarith

theorem floor_two_mul {t : ℝ} (ht : 0 ≤ t) :
    ⌊2 * t⌋₊ = 2 * ⌊t⌋₊ ∨ ⌊2 * t⌋₊ = 2 * ⌊t⌋₊ + 1 := by
  have h1 := Nat.floor_le ht
  have h2 := Nat.lt_floor_add_one t
  have h3 : 2 * ⌊t⌋₊ ≤ ⌊2 * t⌋₊ := by
    apply Nat.le_floor
    push_cast
    linarith
  have h4 : ⌊2 * t⌋₊ < 2 * ⌊t⌋₊ + 2 := by
    rw [Nat.floor_lt (by linarith)]
    push_cast
    linarith
  omega

def gridIdx (g H w : ℝ) (ℓ : ℕ) : ℕ := ⌊2 ^ ℓ * ((w - g) / H)⌋₊

def gridPt (g H : ℝ) (ℓ m : ℕ) : ℝ := g + m * (H / 2 ^ ℓ)

def cellErr (g H : ℝ) (ℓ m : ℕ) : ℝ := errPsi (gridPt g H ℓ (m + 1)) - errPsi (gridPt g H ℓ m)

def cellSq (g H : ℝ) (ℓ k : ℕ) : ℝ :=
  ∑ m ∈ Ico (k * 2 ^ ℓ) ((k + 2) * 2 ^ ℓ), cellErr g H ℓ m ^ 2

theorem cellSq_nonneg (g H : ℝ) (ℓ k : ℕ) : 0 ≤ cellSq g H ℓ k :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem gridPt_double (g H : ℝ) (ℓ m : ℕ) :
    gridPt g H ℓ m = gridPt g H (ℓ + 1) (2 * m) := by
  simp only [gridPt, pow_succ]
  push_cast
  field_simp

theorem gridIdx_succ {g H w : ℝ} (hw : g ≤ w) (hH : 0 < H) (ℓ : ℕ) :
    gridIdx g H w (ℓ + 1) = 2 * gridIdx g H w ℓ ∨
      gridIdx g H w (ℓ + 1) = 2 * gridIdx g H w ℓ + 1 := by
  have ht : 0 ≤ 2 ^ ℓ * ((w - g) / H) := by
    have : 0 ≤ (w - g) / H := div_nonneg (by linarith) hH.le
    positivity
  have := floor_two_mul ht
  simp only [gridIdx, pow_succ]
  rwa [show 2 ^ ℓ * 2 * ((w - g) / H) = 2 * (2 ^ ℓ * ((w - g) / H)) by ring]

theorem le_gridIdx {g H w : ℝ} {k : ℕ} (hH : 0 < H) (hk : g + k * H ≤ w) (ℓ : ℕ) :
    k * 2 ^ ℓ ≤ gridIdx g H w ℓ := by
  apply Nat.le_floor
  have : (k : ℝ) ≤ (w - g) / H := by
    rw [le_div_iff₀ hH]
    linarith
  push_cast
  nlinarith [pow_pos (two_pos : (0 : ℝ) < 2) ℓ]

theorem gridIdx_le {g H w : ℝ} {k : ℕ} (hH : 0 < H) (hw : g ≤ w) (hk : w ≤ g + (k + 2) * H)
    (ℓ : ℕ) : (gridIdx g H w ℓ : ℝ) ≤ (k + 2) * 2 ^ ℓ := by
  have h0 : 0 ≤ 2 ^ ℓ * ((w - g) / H) := by
    have : 0 ≤ (w - g) / H := div_nonneg (by linarith) hH.le
    positivity
  refine (Nat.floor_le h0).trans ?_
  have : (w - g) / H ≤ k + 2 := by
    rw [div_le_iff₀ hH]
    linarith
  nlinarith [pow_pos (two_pos : (0 : ℝ) < 2) ℓ]

theorem sq_inc_le {g H w : ℝ} {k : ℕ} (hH : 0 < H) (hw : g ≤ w) (hk1 : g + k * H ≤ w)
    (hk2 : w ≤ g + (k + 2) * H) (ℓ : ℕ) :
    (errPsi (gridPt g H (ℓ + 1) (gridIdx g H w (ℓ + 1))) -
        errPsi (gridPt g H ℓ (gridIdx g H w ℓ))) ^ 2 ≤ cellSq g H (ℓ + 1) k := by
  rw [gridPt_double g H ℓ]
  rcases gridIdx_succ hw hH ℓ with h | h
  · rw [h, sub_self]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    exact cellSq_nonneg _ _ _ _
  · rw [h]
    have hmem : 2 * gridIdx g H w ℓ ∈ Ico (k * 2 ^ (ℓ + 1)) ((k + 2) * 2 ^ (ℓ + 1)) := by
      have h1 := le_gridIdx hH hk1 ℓ
      have h2 := gridIdx_le hH hw hk2 (ℓ + 1)
      rw [h] at h2
      have h3 : 2 * gridIdx g H w ℓ + 1 ≤ (k + 2) * 2 ^ (ℓ + 1) := by exact_mod_cast h2
      rw [mem_Ico, pow_succ]
      constructor
      · nlinarith
      · rw [pow_succ] at h3
        omega
    exact single_le_sum (f := fun m => cellErr g H (ℓ + 1) m ^ 2)
      (fun _ _ => sq_nonneg _) hmem

theorem sq_level0_le {g H w : ℝ} {k : ℕ} (hH : 0 < H) (hk1 : g + k * H ≤ w)
    (hk2 : w ≤ g + (k + 2) * H) :
    (errPsi (gridPt g H 0 (gridIdx g H w 0)) - errPsi (gridPt g H 0 k)) ^ 2 ≤
      2 * cellSq g H 0 k := by
  have hw : g ≤ w := by
    have : (0 : ℝ) ≤ k * H := by positivity
    linarith
  have h1 := le_gridIdx hH hk1 0
  have h2 := gridIdx_le hH hw hk2 0
  simp only [pow_zero, mul_one] at h1 h2
  have h3 : gridIdx g H w 0 ≤ k + 2 := by exact_mod_cast h2
  have hS := cellSq_nonneg g H 0 k
  have hk : k ∈ Ico (k * 2 ^ 0) ((k + 2) * 2 ^ 0) := by simp
  have hk' : k + 1 ∈ Ico (k * 2 ^ 0) ((k + 2) * 2 ^ 0) := by simp
  have e1 : cellErr g H 0 k ^ 2 ≤ cellSq g H 0 k :=
    single_le_sum (f := fun m => cellErr g H 0 m ^ 2) (fun _ _ => sq_nonneg _) hk
  have e2 : cellErr g H 0 k ^ 2 + cellErr g H 0 (k + 1) ^ 2 ≤ cellSq g H 0 k := by
    have hsub : ({k, k + 1} : Finset ℕ) ⊆ Ico (k * 2 ^ 0) ((k + 2) * 2 ^ 0) := by
      intro m hm
      simp only [mem_insert, mem_singleton] at hm
      rcases hm with rfl | rfl
      · exact hk
      · exact hk'
    have := sum_le_sum_of_subset_of_nonneg (f := fun m => cellErr g H 0 m ^ 2) hsub
      (fun _ _ _ => sq_nonneg _)
    rwa [sum_pair (by omega)] at this
  obtain h | h | h : gridIdx g H w 0 = k ∨ gridIdx g H w 0 = k + 1 ∨
      gridIdx g H w 0 = k + 2 := by omega
  · rw [h, sub_self]
    nlinarith
  · rw [h]
    have : errPsi (gridPt g H 0 (k + 1)) - errPsi (gridPt g H 0 k) = cellErr g H 0 k := rfl
    rw [this]
    nlinarith
  · rw [h]
    have : errPsi (gridPt g H 0 (k + 2)) - errPsi (gridPt g H 0 k) =
        cellErr g H 0 k + cellErr g H 0 (k + 1) := by
      simp only [cellErr]
      ring
    rw [this]
    nlinarith [sq_nonneg (cellErr g H 0 k - cellErr g H 0 (k + 1))]

theorem end_piece {g H w : ℝ} {L : ℕ} (hH : 0 < H) (hw : g ≤ w) :
    gridPt g H L (gridIdx g H w L) ≤ w ∧ w - gridPt g H L (gridIdx g H w L) ≤ H / 2 ^ L ∧
      g ≤ gridPt g H L (gridIdx g H w L) := by
  have h0 : 0 ≤ 2 ^ L * ((w - g) / H) := by
    have : 0 ≤ (w - g) / H := div_nonneg (by linarith) hH.le
    positivity
  have f1 := Nat.floor_le h0
  have f2 := Nat.lt_floor_add_one (2 ^ L * ((w - g) / H))
  have hp : (0 : ℝ) < 2 ^ L := by positivity
  have key : (gridIdx g H w L : ℝ) * (H / 2 ^ L) ≤ w - g ∧
      w - g ≤ ((gridIdx g H w L : ℝ) + 1) * (H / 2 ^ L) := by
    simp only [gridIdx] at f1 f2 ⊢
    constructor
    · rw [mul_div_assoc', div_le_iff₀ hp]
      have : 2 ^ L * ((w - g) / H) * H = (w - g) * 2 ^ L := by field_simp
      nlinarith
    · rw [mul_div_assoc', le_div_iff₀ hp]
      have : 2 ^ L * ((w - g) / H) * H = (w - g) * 2 ^ L := by field_simp
      nlinarith
  simp only [gridPt]
  refine ⟨by linarith [key.1], by linarith [key.2], ?_⟩
  have : (0 : ℝ) ≤ (gridIdx g H w L : ℝ) * (H / 2 ^ L) := by positivity
  linarith

theorem sq_errPsi_sub_le {g H w : ℝ} {k L : ℕ} (hg : 0 ≤ g) (hH : 0 < H) (hL : H / 2 ^ L ≤ 2)
    (hk1 : g + k * H ≤ w) (hk2 : w ≤ g + (k + 2) * H) :
    (errPsi w - errPsi (g + k * H)) ^ 2 ≤
      3 * (2 * cellSq g H 0 k + L * ∑ ℓ ∈ range L, cellSq g H (ℓ + 1) k +
        (2 * Real.log (w + 2) + 2) ^ 2) := by
  have hw : g ≤ w := by
    have : (0 : ℝ) ≤ k * H := by positivity
    linarith
  set P : ℕ → ℝ := fun ℓ => gridPt g H ℓ (gridIdx g H w ℓ) with hP
  have hP0 : gridPt g H 0 k = g + k * H := by simp [gridPt]
  set A := errPsi (P 0) - errPsi (g + k * H)
  set S := ∑ ℓ ∈ range L, (errPsi (P (ℓ + 1)) - errPsi (P ℓ))
  set R := errPsi w - errPsi (P L)
  have hS : S = errPsi (P L) - errPsi (P 0) :=
    sum_range_sub (fun ℓ => errPsi (P ℓ)) L
  have hdec : errPsi w - errPsi (g + k * H) = A + S + R := by
    rw [hS]
    ring
  have hA : A ^ 2 ≤ 2 * cellSq g H 0 k := by
    have := sq_level0_le hH hk1 hk2
    rwa [hP0] at this
  have hSq : S ^ 2 ≤ L * ∑ ℓ ∈ range L, cellSq g H (ℓ + 1) k := by
    have h1 := sq_sum_le_card_mul_sum_sq (s := range L)
      (f := fun ℓ => errPsi (P (ℓ + 1)) - errPsi (P ℓ))
    rw [card_range] at h1
    refine h1.trans ?_
    gcongr with ℓ hℓ
    exact sq_inc_le hH hw hk1 hk2 ℓ
  have hR : R ^ 2 ≤ (2 * Real.log (w + 2) + 2) ^ 2 := by
    obtain ⟨e1, e2, e3⟩ := end_piece (L := L) hH hw
    have hd : w = P L + (w - P L) := by ring
    have hb := abs_errPsi_add_sub_le (x := P L) (d := w - P L) (hg.trans e3) (by linarith)
      (by linarith)
    rw [← hd] at hb
    have hlog : Real.log (P L + 2) ≤ Real.log (w + 2) :=
      Real.log_le_log (by linarith [hg.trans e3]) (by linarith)
    have hb' : |R| ≤ 2 * Real.log (w + 2) + 2 := hb.trans (by linarith)
    rw [← sq_abs R]
    exact pow_le_pow_left₀ (abs_nonneg _) hb' 2
  rw [hdec]
  nlinarith [sq_nonneg (A - S), sq_nonneg (S - R), sq_nonneg (A - R)]

end Selberg.ShortPrimes
