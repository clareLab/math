module

public import B0194.Rank.BoundaryRank

@[expose] public noncomputable section

namespace B0194

open Matrix

variable {U : Type*} [Ring U] (p : SylvesterRank U)

def toeplitzSection (x : ℤ → U) (n : ℕ) : Mat U n n :=
  Matrix.of fun i j => x ((i.val : ℤ) - j.val)

def laurentProduct (x y : ℤ → U) (a b : ℕ) (d : ℤ) : U :=
  ∑ k ∈ Finset.Icc (-(b : ℤ)) (d + a), x (d - k) * y k

theorem toeplitzSection_mul_apply (x y : ℤ → U) (a b : ℕ)
    (hx : ∀ i : ℤ, i < -(a : ℤ) → x i = 0) (hy : ∀ i : ℤ, i < -(b : ℤ) → y i = 0)
    {n : ℕ} (i j : Fin n) (hi : i.val + a < n) (hj : b ≤ j.val) :
    toeplitzSection (laurentProduct x y a b) n i j =
      (toeplitzSection x n * toeplitzSection y n) i j := by
  let d := (i.val : ℤ) - j.val
  let S := Finset.Icc (-(b : ℤ)) (d + a)
  let T := Finset.univ.filter fun k : Fin n => (k.val : ℤ) - j.val ∈ S
  rw [Matrix.mul_apply]
  have ht : ∑ k ∈ T, toeplitzSection x n i k * toeplitzSection y n k j =
      ∑ k, toeplitzSection x n i k * toeplitzSection y n k j := by
    refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk => ?_
    simp only [T, S, d, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Icc] at hk
    simp only [toeplitzSection, Matrix.of_apply]
    by_cases h : (k.val : ℤ) - j.val < -(b : ℤ)
    · rw [hy _ h, mul_zero]
    · rw [hx _ (by omega), zero_mul]
  rw [← ht]
  symm
  change ∑ k ∈ T, toeplitzSection x n i k * toeplitzSection y n k j =
    ∑ k ∈ S, x (d - k) * y k
  refine Finset.sum_bij (fun (k : Fin n) _ => (k.val : ℤ) - j.val)
    (fun _ hk => (Finset.mem_filter.mp hk).2) ?_ ?_ ?_
  · intro k _ l _ he
    exact Fin.ext (by omega)
  · intro k hk
    have hh := Finset.mem_Icc.mp hk
    dsimp only [d] at hh
    let l : Fin n := ⟨(k + j.val).toNat, by omega⟩
    have he : (l.val : ℤ) - j.val = k := by dsimp [l]; omega
    exact ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [he]; exact hk⟩, he⟩
  · intro k _
    simp only [toeplitzSection, Matrix.of_apply, d, sub_sub_sub_cancel_right]

theorem rank_toeplitzSection_mul (x y : ℤ → U) (a b : ℕ)
    (hx : ∀ i : ℤ, i < -(a : ℤ) → x i = 0) (hy : ∀ i : ℤ, i < -(b : ℤ) → y i = 0)
    (n : ℕ) :
    p.rank (toeplitzSection (laurentProduct x y a b) n -
      toeplitzSection x n * toeplitzSection y n) ≤ (a : ℝ) + b := by
  refine p.rank_le_boundary _ a b fun i j hi hj => ?_
  rw [Matrix.sub_apply, toeplitzSection_mul_apply x y a b hx hy i j hi hj, sub_self]

theorem SylvesterRank.rank_ge_of_upperTriangular (z : U) {n : ℕ} (A : Mat U n n)
    (hd : ∀ i, A i i = z) (ht : ∀ i j, j < i → A i j = 0) :
    (n : ℝ) * p.scalarRank z ≤ p.rank A := by
  induction n with
  | zero =>
    rw [Nat.cast_zero, zero_mul]
    exact p.rank_nonneg _
  | succ n ih =>
    let B := A.submatrix (Fin.castAdd 1) (Fin.castAdd 1)
    let X := A.submatrix (Fin.castAdd 1) (Fin.natAdd n)
    let D : Mat U 1 1 := Matrix.of fun _ _ => z
    have he : upperTriangular B X D = A := by
      ext i j
      induction i using Fin.addCases with
      | left i =>
        induction j using Fin.addCases with
        | left j => rw [upperTriangular_apply_castAdd_castAdd]; rfl
        | right j => rw [upperTriangular_apply_castAdd_natAdd]; rfl
      | right i =>
        induction j using Fin.addCases with
        | left j =>
          rw [upperTriangular_apply_natAdd_castAdd, ht]
          simp only [Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd]
          omega
        | right j =>
          rw [upperTriangular_apply_natAdd_natAdd, Subsingleton.elim j i, hd]
          rfl
    have hl := p.le_rank_upperTriangular B X D
    rw [he] at hl
    have hb := ih B (fun i => hd _) (fun i j h => ht _ _ h)
    rw [Nat.cast_succ, add_mul, one_mul]
    exact (add_le_add hb le_rfl).trans hl

theorem rank_toeplitzSection_lower (x : ℤ → U) (d : ℤ) (hx : ∀ i : ℤ, i < d → x i = 0)
    (n : ℕ) (hn : d.natAbs ≤ n) :
    ((n : ℝ) - d.natAbs) * p.scalarRank (x d) ≤ p.rank (toeplitzSection x n) := by
  let m := n - d.natAbs
  let u : Fin m → Fin n := fun i => ⟨m - 1 - i.val + d.toNat, by dsimp [m] at *; omega⟩
  let v : Fin m → Fin n := fun i => ⟨m - 1 - i.val + (-d).toNat, by dsimp [m] at *; omega⟩
  rw [← Nat.cast_sub hn]
  refine le_trans ?_ (p.rank_submatrix_le (toeplitzSection x n) u v)
  refine p.rank_ge_of_upperTriangular (x d) _ ?_ ?_
  · intro i
    change x (((u i).val : ℤ) - (v i).val) = x d
    congr 1
    dsimp [u, v]
    omega
  · intro i j h
    apply hx
    dsimp [u, v]
    omega

end B0194
