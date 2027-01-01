module

public import B0194.Rank.ToeplitzSection
public import B0194.Rank.DivisionGraph

@[expose] public noncomputable section

namespace B0194

variable {U : Type*} [Ring U] (p : SylvesterRank U)

def HasToeplitzApproximation (M : ∀ n : ℕ, Mat U (n + 1) (n + 1)) (x : ℤ → U) : Prop :=
  ∃ K : ℝ, ∀ n, p.rank (toeplitzSection x (n + 1) - M n) ≤ K

theorem SylvesterRank.rank_sub_comm {m n : ℕ} (X Y : Mat U m n) :
    p.rank (X - Y) = p.rank (Y - X) := by
  have hl (A B : Mat U m n) : p.rank (A - B) ≤ p.rank (B - A) := by
    have hh := p.rank_mul_le_right (-1 : Mat U m m) (B - A)
    rwa [Matrix.neg_mul, Matrix.one_mul, neg_sub] at hh
  exact le_antisymm (hl X Y) (hl Y X)

namespace HasToeplitzApproximation

variable {p} {M N : ∀ n : ℕ, Mat U (n + 1) (n + 1)} {x y : ℤ → U}

theorem add (h : HasToeplitzApproximation p M x) (h' : HasToeplitzApproximation p N y) :
    HasToeplitzApproximation p (fun n => M n + N n) (x + y) := by
  obtain ⟨K, hK⟩ := h
  obtain ⟨L, hL⟩ := h'
  refine ⟨K + L, fun n => ?_⟩
  have he : toeplitzSection (x + y) (n + 1) =
      toeplitzSection x (n + 1) + toeplitzSection y (n + 1) := rfl
  rw [he, add_sub_add_comm]
  exact (p.rank_add_le _ _).trans (add_le_add (hK n) (hL n))

theorem mul (h : HasToeplitzApproximation p M x) (h' : HasToeplitzApproximation p N y)
    (a b : ℕ) (hx : ∀ i : ℤ, i < -(a : ℤ) → x i = 0)
    (hy : ∀ i : ℤ, i < -(b : ℤ) → y i = 0) :
    HasToeplitzApproximation p (fun n => M n * N n) (laurentProduct x y a b) := by
  obtain ⟨K, hK⟩ := h
  obtain ⟨L, hL⟩ := h'
  refine ⟨(a : ℝ) + b + (K + L), fun n => ?_⟩
  exact (p.rank_sub_le_sum _ (toeplitzSection x (n + 1) * toeplitzSection y (n + 1)) _).trans
    (add_le_add (rank_toeplitzSection_mul p x y a b hx hy _)
      ((p.rank_sub_mul_le _ _ _ _).trans (add_le_add (hK n) (hL n))))

theorem inv (h : HasToeplitzApproximation p M x) (hNM : ∀ n, N n * M n = 1)
    (a b : ℕ) (hx : ∀ i : ℤ, i < -(a : ℤ) → x i = 0)
    (hy : ∀ i : ℤ, i < -(b : ℤ) → y i = 0)
    (hxy : ∀ d : ℤ, laurentProduct x y a b d = if d = 0 then 1 else 0) :
    HasToeplitzApproximation p N y := by
  obtain ⟨K, hK⟩ := h
  refine ⟨K + ((a : ℝ) + b), fun n => ?_⟩
  let X := toeplitzSection x (n + 1)
  let Y := toeplitzSection y (n + 1)
  have he : toeplitzSection (laurentProduct x y a b) (n + 1) = 1 := by
    ext i j
    simp [toeplitzSection, hxy, Matrix.one_apply, sub_eq_zero, Fin.ext_iff]
  have hl := rank_toeplitzSection_mul p x y a b hx hy (n + 1)
  rw [he, p.rank_sub_comm] at hl
  have hh : Y - N n = N n * (M n * Y - 1) := by
    rw [mul_sub, ← mul_assoc, hNM, one_mul, mul_one]
  rw [hh]
  refine (p.rank_mul_le_right _ _).trans ((p.rank_sub_le_sum _ (X * Y) _).trans
    (add_le_add ?_ hl))
  rw [← sub_mul]
  refine (p.rank_mul_le_left _ _).trans ?_
  rw [p.rank_sub_comm]
  exact hK n

theorem lower (h : HasToeplitzApproximation p M x) {r : ℝ}
    (hr : ∀ n, p.rank (M n) = ((n + 1 : ℕ) : ℝ) * r)
    (d : ℤ) (hx : ∀ i : ℤ, i < d → x i = 0) : p.scalarRank (x d) ≤ r := by
  obtain ⟨K, hK⟩ := h
  by_contra! hlt
  have hp := sub_pos.mpr hlt
  obtain ⟨l, hl⟩ := exists_nat_gt ((K + d.natAbs * p.scalarRank (x d)) /
    (p.scalarRank (x d) - r))
  let n := l + d.natAbs
  have hu : K + d.natAbs * p.scalarRank (x d) <
      ((n + 1 : ℕ) : ℝ) * (p.scalarRank (x d) - r) :=
    (div_lt_iff₀ hp).mp (hl.trans (by exact_mod_cast (show l < n + 1 by dsimp [n]; omega)))
  have hb := rank_toeplitzSection_lower p x d hx (n + 1) (by dsimp [n]; omega)
  have ha := p.rank_add_le (toeplitzSection x (n + 1) - M n) (M n)
  rw [sub_add_cancel, hr] at ha
  linarith [hK n]

theorem zero (h : HasToeplitzApproximation p M 0) {r : ℝ}
    (hr : ∀ n, p.rank (M n) = ((n + 1 : ℕ) : ℝ) * r) : r = 0 := by
  obtain ⟨K, hK⟩ := h
  have hn := p.rank_nonneg (M 0)
  rw [hr] at hn
  norm_num at hn
  refine le_antisymm ?_ hn
  by_contra! hp
  obtain ⟨n, hn'⟩ := exists_nat_gt (K / r)
  have hl := hK n
  rw [p.rank_sub_comm, show toeplitzSection (0 : ℤ → U) (n + 1) = 0 from rfl, sub_zero, hr] at hl
  push_cast at hl
  linarith [(div_lt_iff₀ hp).mp hn']

end HasToeplitzApproximation

end B0194
