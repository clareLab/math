module

public import B0039.Basic
public import B0039.Comparison.Kernel
public import Mathlib.Algebra.Order.Ring.Star

@[expose] public section

namespace B0039

open Topology Filter Set

noncomputable section

section Smoothing

variable {U : Type*} [Fintype U] [DecidableEq U] {X : Type*} [MetricSpace X] [CompleteSpace X]
  [IsHadamard X] [Nonempty X]

def baryStep (L : Matrix U U ℝ) (hL : IsStoch L) (y : U → X) : U → X := fun i =>
  Classical.choose (exists_min_wvar (hL.1 i) (hL.2 i) y)

omit [DecidableEq U] in
theorem baryStep_spec (L : Matrix U U ℝ) (hL : IsStoch L) (y : U → X) (i : U) (z : X) :
    wvar (L i) y (baryStep L hL y i) + dist z (baryStep L hL y i) ^ 2 ≤ wvar (L i) y z :=
  variance_ineq (hL.1 i) (hL.2 i) y (Classical.choose_spec (exists_min_wvar (hL.1 i) (hL.2 i) y))
    z

def baryIter (L : Matrix U U ℝ) (hL : IsStoch L) (x : U → X) : ℕ → U → X
  | 0 => x
  | g + 1 => baryStep L hL (baryIter L hL x g)

theorem sq_dist_le {Y : Type*} [PseudoMetricSpace Y] (x y z : Y) :
    dist x z ^ 2 ≤ 2 * dist x y ^ 2 + 2 * dist y z ^ 2 := by
  have h := dist_triangle x y z
  have := dist_nonneg (x := x) (y := z)
  nlinarith [sq_nonneg (dist x y - dist y z)]

theorem sq_dist_le_three {Y : Type*} [PseudoMetricSpace Y] (a b c e : Y) :
    dist a e ^ 2 ≤ 3 * (dist a b ^ 2 + dist b c ^ 2 + dist c e ^ 2) := by
  have h1 := dist_triangle a b e
  have h2 := dist_triangle b c e
  have h0 := dist_nonneg (x := a) (y := e)
  have hb := dist_nonneg (x := a) (y := b)
  have hc := dist_nonneg (x := b) (y := c)
  have hd := dist_nonneg (x := c) (y := e)
  have h3 : dist a e ≤ dist a b + dist b c + dist c e := by linarith
  have h4 : dist a e ^ 2 ≤ (dist a b + dist b c + dist c e) ^ 2 := pow_le_pow_left₀ h0 h3 2
  nlinarith [sq_nonneg (dist a b - dist b c), sq_nonneg (dist b c - dist c e),
    sq_nonneg (dist a b - dist c e)]

omit [CompleteSpace X] [IsHadamard X] [Nonempty X] in
theorem wvar_lazyK (P : Matrix U U ℝ) (y : U → X) (l : U) (z : X) :
    wvar (lazyK P l) y z = (dist z (y l) ^ 2 + wvar (P l) y z) / 2 := by
  unfold wvar
  have e : ∀ j, lazyK P l j * dist z (y j) ^ 2 =
      ((if l = j then dist z (y j) ^ 2 else 0) + P l j * dist z (y j) ^ 2) / 2 := by
    intro j
    rw [lazyK_apply]
    split_ifs <;> ring
  simp only [e]
  rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_ite_eq]
  simp

omit [CompleteSpace X] [IsHadamard X] [Nonempty X] in
theorem row_energy_le (P : Matrix U U ℝ) (hP : IsStoch P) (y : U → X) (l : U) (z : X) :
    ∑ j, P l j * dist (y l) (y j) ^ 2 ≤ 4 * wvar (lazyK P l) y z := by
  rw [wvar_lazyK]
  have h1 : ∀ j, P l j * dist (y l) (y j) ^ 2 ≤
      P l j * (2 * dist (y l) z ^ 2 + 2 * dist z (y j) ^ 2) :=
    fun j => mul_le_mul_of_nonneg_left (sq_dist_le (y l) z (y j)) (hP.1 l j)
  have h2 := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => h1 j
  have e1 : ∀ j, P l j * (2 * dist (y l) z ^ 2 + 2 * dist z (y j) ^ 2) =
      2 * dist (y l) z ^ 2 * P l j + 2 * (P l j * dist z (y j) ^ 2) := fun j => by ring
  simp only [e1, Finset.sum_add_distrib, ← Finset.mul_sum, hP.2 l, mul_one] at h2
  have e2 : wvar (P l) y z = ∑ j, P l j * dist z (y j) ^ 2 := rfl
  rw [e2, dist_comm z (y l)]
  linarith

theorem smoothing {P : Matrix U U ℝ} (hP : IsStoch P) {π : U → ℝ} (hπ0 : ∀ i, 0 ≤ π i)
    (hπP : IsStat π P) {s : ℕ} (hs : 1 ≤ s) (x : U → X) :
    ∃ y : U → X, ∑ i, π i * dist (x i) (y i) ^ 2 + ((2 * s : ℕ) : ℝ) * kEnergy π P y ≤
      16 * kEnergy π (cesaro P (2 * s)) x := by
  obtain ⟨L, hLdef⟩ : ∃ L, L = lazyK P := ⟨_, rfl⟩
  have hL : IsStoch L := by
    rw [hLdef]
    exact isStoch_lazyK hP
  have hLπ : IsStat π L := by
    rw [hLdef]
    exact isStat_lazyK hπP
  let y : ℕ → U → X := baryIter L hL x
  let q : ℕ → ℝ := fun g => ∑ l, π l * wvar (L l) (y g) (y (g + 1) l)
  let u : ℕ → ℝ := fun g => ∑ i, π i * dist (x i) (y g i) ^ 2
  let M : ℕ → ℕ → ℝ := fun k g => ∑ i, ∑ l, π i * (L ^ k) i l * dist (x i) (y g l) ^ 2
  have hysucc : ∀ g, y (g + 1) = baryStep L hL (y g) := fun g => rfl
  have hq0 : ∀ g, 0 ≤ q g := fun g => Finset.sum_nonneg fun l _ =>
    mul_nonneg (hπ0 l) (wvar_nonneg (hL.1 l) _ _)
  have hu0 : ∀ g, 0 ≤ u g := fun g =>
    Finset.sum_nonneg fun i _ => mul_nonneg (hπ0 i) (sq_nonneg _)
  have hu00 : u 0 = 0 := by
    have e : ∀ i, π i * dist (x i) (y 0 i) ^ 2 = 0 := fun i => by
      show π i * dist (x i) (x i) ^ 2 = 0
      rw [dist_self]
      ring
    exact Finset.sum_eq_zero fun i _ => e i
  have hLk : ∀ k, IsStoch (L ^ k) := isStoch_pow hL
  have hLkπ : ∀ k, IsStat π (L ^ k) := isStat_pow hLπ
  have hstep : ∀ k g, M k (g + 1) + q g ≤ M (k + 1) g := by
    intro k g
    have h1 : M (k + 1) g = ∑ i, ∑ l, π i * (L ^ k) i l * wvar (L l) (y g) (x i) := by
      simp only [M, wvar]
      rw [pow_succ L k]
      simp only [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    have e : q g = ∑ i, ∑ l, π i * (L ^ k) i l * wvar (L l) (y g) (y (g + 1) l) := by
      simp only [q]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [← Finset.sum_mul, hLkπ k l]
    have h2 : M k (g + 1) + q g = ∑ i, ∑ l, π i * (L ^ k) i l *
        (dist (x i) (y (g + 1) l) ^ 2 + wvar (L l) (y g) (y (g + 1) l)) := by
      rw [e]
      simp only [M]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      ring
    rw [h1, h2]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun l _ => ?_
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hπ0 i) ((hLk k).1 i l))
    have h := baryStep_spec L hL (y g) l (x i)
    rw [← hysucc] at h
    linarith
  have hind : ∀ k g, M 0 (g + k) + ∑ j ∈ Finset.range k, q (g + j) ≤ M k g := by
    intro k
    induction k with
    | zero =>
      intro g
      simp
    | succ k ih =>
      intro g
      have h1 := ih (g + 1)
      have h2 := hstep k g
      rw [Finset.sum_range_succ', show g + (k + 1) = g + 1 + k by ring]
      have e2 : ∑ j ∈ Finset.range k, q (g + (j + 1)) = ∑ j ∈ Finset.range k, q (g + 1 + j) :=
        Finset.sum_congr rfl fun j _ => by rw [show g + (j + 1) = g + 1 + j by ring]
      rw [e2, add_zero]
      linarith
  have hM0 : ∀ g, M 0 g = u g := by
    intro g
    simp only [M, u, pow_zero, Matrix.one_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp
  have hE : ∀ h, u h + ∑ g ∈ Finset.range h, q g ≤ kEnergy π (L ^ h) x := by
    intro h
    have h1 := hind h 0
    simp only [zero_add] at h1
    rw [hM0] at h1
    exact h1
  have hs0 : (0 : ℝ) < ((2 * s : ℕ) : ℝ) := by
    have : 0 < 2 * s := by omega
    exact_mod_cast this
  have hsum : ∑ g ∈ Finset.range s, (u g + s * q g) ≤
      ∑ h ∈ Finset.range (2 * s), kEnergy π (L ^ (h + 1)) x := by
    rw [two_mul, Finset.sum_range_add, Finset.sum_add_distrib]
    refine add_le_add ?_ ?_
    · have h1 : ∑ g ∈ Finset.range s, u g ≤ ∑ h ∈ Finset.range s, u (h + 1) := by
        have e := Finset.sum_range_succ' u s
        have e2 := Finset.sum_range_succ u s
        rw [hu00, add_zero] at e
        linarith [hu0 s]
      refine h1.trans (Finset.sum_le_sum fun h _ => ?_)
      have h3 := hE (h + 1)
      have h4 : 0 ≤ ∑ g ∈ Finset.range (h + 1), q g := Finset.sum_nonneg fun g _ => hq0 g
      linarith
    · have e : ∑ g ∈ Finset.range s, (s : ℝ) * q g =
          ∑ _h ∈ Finset.range s, ∑ g ∈ Finset.range s, q g := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Finset.mul_sum]
      rw [e]
      refine Finset.sum_le_sum fun h _ => ?_
      have h1 := hE (s + h + 1)
      have h2 : ∑ g ∈ Finset.range s, q g ≤ ∑ g ∈ Finset.range (s + h + 1), q g :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (by omega))
          fun g _ _ => hq0 g
      have h3 := hu0 (s + h + 1)
      linarith
  have hces : ∑ h ∈ Finset.range (2 * s), kEnergy π (L ^ (h + 1)) x =
      ((2 * s : ℕ) : ℝ) * kEnergy π (cesaro P (2 * s)) x := by
    rw [kEnergy_cesaro, ← hLdef, mul_div_cancel₀ _ hs0.ne']
  have hne : (Finset.range s).Nonempty := Finset.nonempty_range_iff.2 (by omega)
  have hpig : ∃ g ∈ Finset.range s, u g + s * q g ≤ 2 * kEnergy π (cesaro P (2 * s)) x := by
    by_contra hcon
    push Not at hcon
    have h1 : ∑ g ∈ Finset.range s, 2 * kEnergy π (cesaro P (2 * s)) x <
        ∑ g ∈ Finset.range s, (u g + s * q g) := Finset.sum_lt_sum_of_nonempty hne hcon
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
    have h2 : ((2 * s : ℕ) : ℝ) = 2 * s := by push_cast; ring
    rw [hces, h2] at hsum
    linarith
  obtain ⟨g, -, hg⟩ := hpig
  have hEP : kEnergy π P (y g) ≤ 4 * q g := by
    have h1 : ∀ l, ∑ j, π l * P l j * dist (y g l) (y g j) ^ 2 ≤
        π l * (4 * wvar (L l) (y g) (y (g + 1) l)) := by
      intro l
      have h := row_energy_le P hP (y g) l (y (g + 1) l)
      rw [← hLdef] at h
      have e : ∑ j, π l * P l j * dist (y g l) (y g j) ^ 2 =
          π l * ∑ j, P l j * dist (y g l) (y g j) ^ 2 := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [e]
      exact mul_le_mul_of_nonneg_left h (hπ0 l)
    calc kEnergy π P (y g) ≤ ∑ l, π l * (4 * wvar (L l) (y g) (y (g + 1) l)) :=
          Finset.sum_le_sum fun l _ => h1 l
      _ = 4 * q g := by
          simp only [q]
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun l _ => by ring
  refine ⟨y g, ?_⟩
  show u g + _ ≤ _
  have h2 : ((2 * s : ℕ) : ℝ) = 2 * s := by push_cast; ring
  rw [h2]
  have h3 := mul_le_mul_of_nonneg_left hEP (by positivity : (0 : ℝ) ≤ 2 * s)
  have := hu0 g
  linarith

theorem smoothing_pair {P : Matrix U U ℝ} (hP : IsStoch P) {π : U → ℝ} (hπ0 : ∀ i, 0 ≤ π i)
    (hπP : IsStat π P) {s : ℕ} (hs : 1 ≤ s) {D : U × U → ℝ} (hD0 : ∀ p, 0 ≤ D p)
    (hDl : ∀ i, ∑ j, D (i, j) = π i) (hDr : ∀ j, ∑ i, D (i, j) = π j) {β : ℝ} (hβ : 0 ≤ β)
    (hDP : ∀ y : U → X, energy D y ≤ β * kEnergy π P y) (x : U → X) :
    energy D x ≤ 96 * (1 + β / (2 * s)) * kEnergy π (cesaro P (2 * s)) x := by
  obtain ⟨y, hy⟩ := smoothing hP hπ0 hπP hs x
  have hE0 : 0 ≤ kEnergy π (cesaro P (2 * s)) x :=
    kEnergy_nonneg hπ0 (isStoch_cesaro hP (by omega)).1 x
  have hu0 : 0 ≤ ∑ i, π i * dist (x i) (y i) ^ 2 :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hπ0 i) (sq_nonneg _)
  have hEP0 : 0 ≤ kEnergy π P y := kEnergy_nonneg hπ0 hP.1 y
  have h2 : ((2 * s : ℕ) : ℝ) = 2 * s := by push_cast; ring
  rw [h2] at hy
  have hs1 : (0 : ℝ) < s := by exact_mod_cast hs
  have hx : energy D x ≤ 3 * (2 * ∑ i, π i * dist (x i) (y i) ^ 2 + energy D y) := by
    have h1 : ∀ i j, D (i, j) * dist (x i) (x j) ^ 2 ≤
        3 * (D (i, j) * dist (x i) (y i) ^ 2 + D (i, j) * dist (y i) (y j) ^ 2 +
          D (i, j) * dist (x j) (y j) ^ 2) := by
      intro i j
      have h := sq_dist_le_three (x i) (y i) (y j) (x j)
      rw [dist_comm (y j) (x j)] at h
      have h0 := hD0 (i, j)
      nlinarith
    have h3 : ∑ i, ∑ j, D (i, j) * dist (x i) (y i) ^ 2 = ∑ i, π i * dist (x i) (y i) ^ 2 :=
      Finset.sum_congr rfl fun i _ => by rw [← Finset.sum_mul, hDl i]
    have h4 : ∑ i, ∑ j, D (i, j) * dist (x j) (y j) ^ 2 = ∑ i, π i * dist (x i) (y i) ^ 2 := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => by rw [← Finset.sum_mul, hDr j]
    calc energy D x = ∑ i, ∑ j, D (i, j) * dist (x i) (x j) ^ 2 := rfl
      _ ≤ ∑ i, ∑ j, 3 * (D (i, j) * dist (x i) (y i) ^ 2 + D (i, j) * dist (y i) (y j) ^ 2 +
          D (i, j) * dist (x j) (y j) ^ 2) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h1 i j
      _ = 3 * (∑ i, ∑ j, D (i, j) * dist (x i) (y i) ^ 2 + energy D y +
          ∑ i, ∑ j, D (i, j) * dist (x j) (y j) ^ 2) := by
          simp only [← Finset.mul_sum, Finset.sum_add_distrib]
          rfl
      _ = 3 * (2 * ∑ i, π i * dist (x i) (y i) ^ 2 + energy D y) := by
          rw [h3, h4]
          ring
  have hyD := hDP y
  have hsEP : 0 ≤ (s : ℝ) * kEnergy π P y := mul_nonneg hs1.le hEP0
  have hEPs : (s : ℝ) * kEnergy π P y ≤ 8 * kEnergy π (cesaro P (2 * s)) x := by linarith
  have hk : 3 * (β * kEnergy π P y) ≤ 48 * (β * kEnergy π (cesaro P (2 * s)) x) / s := by
    rw [le_div_iff₀ hs1]
    nlinarith [mul_le_mul_of_nonneg_left hEPs hβ, mul_nonneg hβ hE0]
  have e : 96 * (1 + β / (2 * s)) * kEnergy π (cesaro P (2 * s)) x =
      96 * kEnergy π (cesaro P (2 * s)) x + 48 * (β * kEnergy π (cesaro P (2 * s)) x) / s := by
    ring
  rw [e]
  linarith

end Smoothing

end

end B0039
