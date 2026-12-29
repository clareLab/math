module

public import B0187.Rank.Commutator
public import B0187.Rank.Ultraproduct

@[expose] public section

namespace B0187

noncomputable section

open Statements Filter Topology

variable {k : Type*} [Field k] {n : ℕ → ℕ} {ω : Ultrafilter ℕ}

def scalarSequence (n : ℕ → ℕ) (c : ℕ → k) : MatrixSequence k n :=
  fun i => c i • (1 : Matrix (Fin (n i)) (Fin (n i)) k)

theorem mem_center_rankUltraproduct_iff (x : RankUltraproduct k n ω) :
    x ∈ Set.center (RankUltraproduct k n ω) ↔
      ∃ c : ℕ → k, projection k n ω (scalarSequence n c) = x := by
  rw [Semigroup.mem_center_iff]
  constructor
  · intro hx
    let X := representative x
    choose c B hb using fun i => exists_matrix_commutator_bound (X i)
    have hzero : IsNegligible ω (B * X - X * B) := by
      rw [← projection_eq_zero_iff, map_sub, map_mul, map_mul]
      unfold X
      rw [projection_representative, hx, sub_self]
    have ht := (show Tendsto (expandedRank (B * X - X * B)) ω (𝓝 0) from hzero).const_mul 4
    rw [mul_zero] at ht
    have hh : IsNegligible ω (X - scalarSequence n c) := by
      refine squeeze_zero (expandedRank_nonneg _) (fun i => ?_) ht
      rw [expandedRank, expandedRank, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hb i) (Nat.cast_nonneg _)
    rw [← projection_eq_zero_iff, map_sub, sub_eq_zero] at hh
    exact ⟨c, hh.symm.trans (projection_representative x)⟩
  · rintro ⟨c, rfl⟩ y
    have he : representative y * scalarSequence n c = scalarSequence n c * representative y := by
      funext i
      simp [scalarSequence]
    simpa using congrArg (projection k n ω) he

end

end B0187
