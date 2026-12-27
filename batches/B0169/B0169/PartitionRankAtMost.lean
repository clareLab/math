module

public import B0169.ExplicitRank
public import B0169.OrderFive
public import B0169.Statements.Main

public section

namespace B0169

theorem symmetrisedProductsBound_of_fixedLength {d : ℕ} {f : ℕ → ℕ}
    (h : FixedLength.SymmetrisedProductsBound d f) (hf : Monotone f) :
    Statements.SymmetrisedProductsBound d f := by
  rintro p _ V _ _ _ T r hTs ⟨s, hs, hT⟩
  obtain ⟨m, M, ℓ, k, S, c, hb, hrest⟩ := h p V T s hTs hT
  exact ⟨m, M, ℓ, k, S, c, hb.trans (hf hs), hrest⟩

theorem fixedLength_of_symmetrisedProductsBound {d : ℕ} {f : ℕ → ℕ}
    (h : Statements.SymmetrisedProductsBound d f) : FixedLength.SymmetrisedProductsBound d f :=
  fun p _ V _ _ _ T r hTs hT => h p V T r hTs ⟨r, le_rfl, hT⟩

theorem rankBound_of_fixedLength {d : ℕ} {f : ℕ → ℕ} (h : FixedLength.RankBound d f)
    (hf : Monotone f) : Statements.RankBound d f := by
  rintro p n R P T hp hP ⟨s, hs, hT⟩ hc
  obtain ⟨m, Q, F, hm, hQ, hPF⟩ := h p n s P T hp hP hT hc
  exact ⟨m, Q, F, hm.trans (hf hs), hQ, hPF⟩

theorem symmetrisedProductsBound_linear : Statements.LinearSymmetrisedProducts :=
  ⟨symmetrisedProductsBound_of_fixedLength (symmetrisedProductsBound_of_le_three (d := 2)
      (by norm_num)) fun _ _ h => h,
    symmetrisedProductsBound_of_fixedLength (symmetrisedProductsBound_of_le_three (d := 3)
      (by norm_num)) fun _ _ h => h,
    symmetrisedProductsBound_of_fixedLength symmetrisedProductsBound_four
      fun _ _ h => Nat.mul_le_mul_left 4 h,
    symmetrisedProductsBound_of_fixedLength (linearSymmetrisedProducts 5 (by norm_num) le_rfl)
      fun _ _ h => Nat.mul_le_mul_left 20491 h⟩

theorem rankBound_linear : Statements.LinearNonclassicalPolynomialRank := by
  obtain ⟨C, hC⟩ := linearNonclassicalPolynomialRank
  exact ⟨C, fun d hd => rankBound_of_fixedLength (hC d hd)
    fun _ _ h => Nat.add_le_add_right (Nat.mul_le_mul_left C h) 1⟩

theorem rankBound_of_linearDecompositions : Statements.LinearRankOfLinearDecompositions := by
  intro d c hH
  have hH' : ∀ e, 2 ≤ e → e ≤ d + 1 →
      FixedLength.SymmetrisedProductsBound e (fun r => max c 20491 * (r + 1)) := by
    intro e he2 he
    rcases Nat.lt_or_ge e 6 with h6 | h6
    · exact SymmetrisedProductsBound.mono (linearSymmetrisedProducts e he2 (by omega))
        fun r => Nat.mul_le_mul (le_max_right c 20491) (Nat.le_succ r)
    · exact SymmetrisedProductsBound.mono (fixedLength_of_symmetrisedProductsBound (hH e h6 he))
        fun r => Nat.mul_le_mul_right (r + 1) (le_max_left c 20491)
  obtain ⟨C, hC⟩ := linearRankOfLinearDecompositions d (max c 20491) hH'
  exact ⟨C, rankBound_of_fixedLength hC
    fun _ _ h => Nat.add_le_add_right (Nat.mul_le_mul_left C h) 1⟩

theorem symmetrisedProducts_explicit : Statements.ExplicitSymmetrisedProducts := by
  rintro d K V _ _ _ T r hTs ⟨s, hs, hT⟩
  obtain ⟨m, M, ℓ, k, S, c, hm, hM, hrest⟩ := explicitSymmetrisedProducts d K V T s hTs hT
  have hle : 2 ^ (2 * 4 ^ d) * (1 + s) ^ 2 ^ (2 * 4 ^ d) ≤
      2 ^ (2 * 4 ^ d) * (1 + r) ^ 2 ^ (2 * 4 ^ d) :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
  exact ⟨m, M, ℓ, k, S, c, hm.trans hle, hM.trans hle, hrest⟩

theorem rankBound_explicit : Statements.ExplicitNonclassicalPolynomialRank := fun d =>
  rankBound_of_fixedLength (explicitNonclassicalPolynomialRank d)
    fun _ _ h => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)

end B0169
