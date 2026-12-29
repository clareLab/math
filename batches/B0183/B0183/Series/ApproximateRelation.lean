module

public import B0183.Series.RankSupremum

@[expose] public section

open B0176 B0176.Series

noncomputable section

namespace B0183.Series.FiniteAction

open LinearMap Module

universe u w

variable {k : Type u} [Field k] {X : Type w} (P : FiniteAction k X)
  [Fintype X] {a c l : ℕ} (A : Mat (Series k X) a c)
  (u : Fin l → Fin a → Series k X)

def combination (d : Fin l → k) : Fin a → Series k X := fun i => ∑ j, u j i * C (d j)

def derivative (x : X) (d : Fin l → k) : Fin a → Series k X :=
  fun i => rightQuotient x (combination u d i)

def relations (ε : ℝ) : Set (Fin l → k) :=
  {d | coeffVec (combination u d) [] = 0 ∧
    ∀ x, P.augmentedRatio A (derivative u x d) ≤ supRank A + ε}

def multiple (n : ℕ) : FiniteAction k X :=
  P.tensor ((trivial k X).extend (fun _ : Fin n => fun _ => 0))

theorem dim_multiple (n : ℕ) : (P.multiple n).dim = P.dim * (1 + n) := by
  rw [multiple, dim_tensor, dim_extend]
  change P.dim * (finrank k k + n) = _
  rw [Module.finrank_self]

theorem multiple_ratio (n : ℕ) : P.ratio A ≤ (P.multiple n).ratio A :=
  P.ratio_tensor_left _ A

theorem exists_multiple (ε : ℝ) (hε : 0 < ε) (hl : supRank A < l) :
    ∃ (R : FiniteAction k X) (t : ℕ),
      (∀ {b : ℕ} (B : Mat (Series k X) a b), P.ratio B ≤ R.ratio B) ∧
      (l * l + t * l : ℝ) ≤ ε * R.dim ∧
      supRank A * (R.dim + (t : ℝ)) < R.rank A + (t : ℝ) * l := by
  obtain ⟨n, hn⟩ := exists_nat_gt (((l : ℝ) * l + l) / ε)
  have hn' := (div_lt_iff₀ hε).mp hn
  have hn0 : (0 : ℝ) < 1 + n := by positivity
  obtain ⟨Q, hQ⟩ := exists_ratio_gt A
    (sub_lt_self _ (div_pos (sub_pos.mpr hl) hn0))
  let S := P.tensor Q
  let R := S.multiple n
  refine ⟨R, S.dim, fun B => (P.ratio_tensor_left Q B).trans (S.multiple_ratio B n), ?_, ?_⟩
  · have hm : (1 : ℝ) ≤ S.dim := by exact_mod_cast S.dim_pos
    have h1 := mul_le_mul_of_nonneg_right hm
      (show (0 : ℝ) ≤ (l : ℝ) * l by positivity)
    have h2 := mul_le_mul_of_nonneg_left hn'.le S.dim_pos_real.le
    rw [show R.dim = _ from S.dim_multiple n, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    nlinarith [mul_pos hε S.dim_pos_real]
  · have h := hQ.trans_le ((P.ratio_tensor_right Q A).trans (S.multiple_ratio A n))
    have hr : (supRank A - (l - supRank A) / (1 + n)) * R.dim < R.rank A :=
      (lt_div_iff₀ R.dim_pos_real).mp h
    have he : (R.dim : ℝ) = S.dim * (1 + (n : ℝ)) := by
      exact_mod_cast S.dim_multiple n
    rw [sub_mul, he, mul_comm (S.dim : ℝ), ← mul_assoc, ← mul_assoc,
      div_mul_cancel₀ _ hn0.ne'] at hr
    rw [he]
    linarith

theorem exists_relation (hu : ∀ i, u i ∈ columns A) (hl : supRank A < l)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ d ∈ P.relations A u ε, d ≠ 0 := by
  obtain ⟨R, t, hR, ht, hr⟩ := P.exists_multiple A ε hε hl
  let B := adjoin A u
  have he (z : Fin t → X → R.V) : (R.extend z).rank B < R.rank B + t * l := by
    have h := (div_le_iff₀ (R.extend z).dim_pos_real).mp ((R.extend z).ratio_adjoin_le A u hu)
    rw [dim_extend, Nat.cast_add] at h
    have h' : (R.rank A : ℝ) ≤ R.rank B := by
      exact (div_le_div_iff_of_pos_right R.dim_pos_real).mp (R.ratio_le_adjoin A u)
    exact_mod_cast ((h.trans_lt hr).trans_le (add_le_add_left h' ((t : ℝ) * l)))
  obtain ⟨d, hd, hc, hx⟩ := exists_column_relation R.action R.scalar B (Fin.natAdd c) t he
  have hy : (fun i => ∑ r, B i (Fin.natAdd c r) * C (d r)) = combination u d := by
    simp [B, adjoin_right]
    rfl
  rw [hy] at hc hx
  refine ⟨d, ⟨hc, fun x => ?_⟩, hd⟩
  let y := derivative u x d
  rw [augmentedRatio_eq]
  refine (hR _).trans ?_
  rw [← augmentedRatio_eq]
  have hi : R.augmentedRank A y ≤ R.augmentedRank B y := by
    refine Submodule.finrank_mono (sup_le_sup_right ?_ _)
    rw [show B = adjoin A u from rfl, imageSpace_adjoin]
    exact le_sup_left
  have h1 : R.augmentedRank A y ≤ (l * l + t * l) + R.rank B :=
    hi.trans ((R.augmentedRank_le B y).trans (Nat.add_le_add_right (hx x) _))
  have h2 : (R.rank B : ℝ) ≤ supRank A * R.dim :=
    (div_le_iff₀ R.dim_pos_real).mp (R.ratio_adjoin_le A u hu)
  apply (div_le_iff₀ R.dim_pos_real).mpr
  rw [add_mul, add_comm]
  exact le_trans (by exact_mod_cast h1 : (R.augmentedRank A y : ℝ) ≤
    (l * l + (t : ℝ) * l) + R.rank B) (add_le_add ht h2)

end B0183.Series.FiniteAction
