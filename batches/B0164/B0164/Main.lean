module

public import B0164.BlockDiagonal
public import B0164.Centralizer
public import B0164.Statements.Main
public import B0099.Main
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

namespace B0164

open B0099 B0044

universe u

theorem nilpotent_centralizer_distance_exact (F : Type*) [Field F] (q r : ℕ) (hq : 1 ≤ q)
    (hr : 1 ≤ r) :
    ∃ A B : Matrix (Fin (r * q * (q + 1))) (Fin (r * q * (q + 1))) F,
      minpoly F A = Polynomial.X ^ (2 * q) ∧ (A * B - B * A).rank = r ∧
      IsLeast {k : ℕ | ∃ B' : Matrix (Fin (r * q * (q + 1))) (Fin (r * q * (q + 1))) F,
        A * B' = B' * A ∧ (B - B').rank = k} (r * q * (q + 1) / 2) ∧
      ∃ A' : Matrix (Fin (r * q * (q + 1))) (Fin (r * q * (q + 1))) F, A' * B = B * A' ∧
        (A - A').rank = r * q := by
  let e : JordanBasis r q ≃ Fin (r * q * (q + 1)) := Fintype.equivFinOfCardEq card_jordanBasis
  have key : ∀ (M : Matrix (JordanBasis r q) (JordanBasis r q) F)
      (X : Matrix (Fin (r * q * (q + 1))) (Fin (r * q * (q + 1))) F),
      (M.submatrix e.symm e.symm - X).rank = (M - X.submatrix e e).rank := fun M X => by
    rw [← Matrix.rank_submatrix (_ - X) e e]
    congr 1
    ext i j
    simp
  have hsub : ∀ M : Matrix (JordanBasis r q) (JordanBasis r q) F,
      (M.submatrix e.symm e.symm).submatrix e e = M := fun M => by
    rw [Matrix.submatrix_submatrix, Equiv.symm_comp_self, Matrix.submatrix_id_id]
  have hcomm : ∀ (M : Matrix (JordanBasis r q) (JordanBasis r q) F)
      (X : Matrix (Fin (r * q * (q + 1))) (Fin (r * q * (q + 1))) F),
      M.submatrix e.symm e.symm * X = X * M.submatrix e.symm e.symm →
        M * X.submatrix e e = X.submatrix e e * M := fun M X h => by
    have h2 := congrArg (fun Y => Y.submatrix e e) h
    rw [← Matrix.submatrix_mul_equiv _ _ e e e, ← Matrix.submatrix_mul_equiv _ _ e e e,
      hsub] at h2
    exact h2
  have hcard : r * q * (q + 1) / 2 = Fintype.card {x : JordanBasis r q // weight x < 0} := by
    have h := two_mul_card_negativeWeight (r := r) (q := q)
    rw [card_jordanBasis] at h
    omega
  refine ⟨(jordanMatrix r q F).submatrix e.symm e.symm,
    (weightPreservingMatrix r q F).submatrix e.symm e.symm, ?_, ?_,
    ⟨⟨(negOddBlockProjection r q F).submatrix e.symm e.symm, ?_, ?_⟩, ?_⟩,
    ⟨(truncatedJordanMatrix r q F).submatrix e.symm e.symm, ?_, ?_⟩⟩
  · have h := minpoly.algEquiv_eq (Matrix.reindexAlgEquiv F F e) (jordanMatrix r q F)
    have he : Matrix.reindexAlgEquiv F F e (jordanMatrix r q F) =
        (jordanMatrix r q F).submatrix e.symm e.symm := by
      rw [Matrix.coe_reindexAlgEquiv]
      rfl
    rw [he, minpoly_jordanMatrix hr hq] at h
    exact h
  · rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
    exact (Matrix.rank_submatrix (jordanMatrix r q F * weightPreservingMatrix r q F -
      weightPreservingMatrix r q F * jordanMatrix r q F) e.symm e.symm).trans
        (rank_jordanMatrix_commutator hq)
  · rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, negOddBlockProjection_commute]
  · rw [hcard]
    exact (Matrix.rank_submatrix (weightPreservingMatrix r q F - negOddBlockProjection r q F)
      e.symm e.symm).trans rank_weightPreservingMatrix_sub_negOddBlockProjection
  · rintro k ⟨B', hB', rfl⟩
    rw [hcard, key]
    exact card_negativeWeight_le_rank_sub (hcomm _ _ hB')
  · rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, truncatedJordanMatrix_commute]
  · exact (Matrix.rank_submatrix (jordanMatrix r q F - truncatedJordanMatrix r q F) e.symm
      e.symm).trans rank_jordanMatrix_sub_truncated

theorem nilpotentCentralizerDistanceExact : Statements.NilpotentCentralizerDistanceExact.{u} :=
  fun F _ q r hq hr => nilpotent_centralizer_distance_exact F q r hq hr

theorem two_mul_mul_le_mul_div_two (q r : ℕ) : 2 * r * (q ^ 2 / 4) ≤ r * q * (q + 1) / 2 := by
  have h1 : 4 * (q ^ 2 / 4) ≤ q ^ 2 := Nat.mul_div_le (q ^ 2) 4
  have h2 : r * (4 * (q ^ 2 / 4)) ≤ r * (q * (q + 1)) :=
    Nat.mul_le_mul_left r (h1.trans (by nlinarith))
  rw [Nat.le_div_iff_mul_le (by norm_num)]
  nlinarith

theorem nilpotentCentralizerDistance_of_exact :
    Statements.NilpotentCentralizerDistanceExact.{u} →
      B0099.Statements.NilpotentCentralizerDistance.{u} := by
  intro H F _ q r hq hr
  obtain ⟨A, B, h1, h2, ⟨⟨B₀, hB₀, hB₀r⟩, hlow⟩, h4⟩ := H F q r hq hr
  have hlow' : ∀ B' : Matrix (Fin (r * q * (q + 1))) (Fin (r * q * (q + 1))) F,
      A * B' = B' * A → r * q * (q + 1) / 2 ≤ (B - B').rank :=
    fun B' hB' => hlow ⟨B', hB', rfl⟩
  have heven : 2 * (r * q * (q + 1) / 2) = r * q * (q + 1) := by
    refine Nat.mul_div_cancel' ?_
    rw [mul_assoc]
    exact Dvd.dvd.mul_left (Nat.even_mul_succ_self q).two_dvd r
  have h6 : ((r * q * (q + 1) : ℕ) : ℝ) = 2 * ((r * q * (q + 1) / 2 : ℕ) : ℝ) := by
    exact_mod_cast heven.symm
  refine ⟨A, B, h1, h2, fun B' hB' => (two_mul_mul_le_mul_div_two q r).trans (hlow' B' hB'),
    fun hr1 B' hB' => ?_, ⟨B₀, hB₀, ?_⟩, h4⟩
  · have h5 := (Nat.cast_le (α := ℝ)).mpr (hlow' B' hB')
    have h7 : q * (q + 1) = r * q * (q + 1) := by rw [hr1, one_mul]
    rw [h7, h6]
    linarith
  · rw [hB₀r, h6]
    ring

theorem inv_four_mul_le_div (m s M : ℕ) (hm : 1 ≤ m) (hs : 1 ≤ s)
    (h : 2 * s * (m * m) ≤ (m + m) * M) : (1 : ℝ) / (4 * m) ≤ M / (4 * s * m ^ 2) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have h' : ((2 * s * (m * m) : ℕ) : ℝ) ≤ (((m + m) * M : ℕ) : ℝ) := by exact_mod_cast h
  push_cast at h'
  rw [div_le_div_iff₀ (by linarith) (mul_pos (mul_pos (by norm_num) hs') (pow_pos hm' 2))]
  nlinarith

theorem div_eq_inv_four_mul (m s : ℕ) (hm : 1 ≤ m) (hs : 1 ≤ s) :
    ((s * m : ℕ) : ℝ) / (4 * s * m ^ 2) = 1 / (4 * m) := by
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  have hs' : (s : ℝ) ≠ 0 := by exact_mod_cast (show s ≠ 0 by omega)
  push_cast
  rw [div_eq_div_iff (mul_ne_zero (mul_ne_zero four_ne_zero hs') (pow_ne_zero 2 hm'))
    (mul_ne_zero four_ne_zero hm')]
  ring

theorem inv_four_mul_eq_sqrt (m s : ℕ) (hm : 1 ≤ m) (hs : 1 ≤ s) :
    (1 : ℝ) / (4 * m) = Real.sqrt (((2 * s : ℕ) : ℝ) / (4 * s * m ^ 2)) / (2 * Real.sqrt 2) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hm0 : (m : ℝ) ≠ 0 := ne_of_gt hm'
  have hs' : (s : ℝ) ≠ 0 := by exact_mod_cast (show s ≠ 0 by omega)
  have h3 : Real.sqrt 2 ≠ 0 := by positivity
  have h2 : Real.sqrt (((2 * s : ℕ) : ℝ) / (4 * s * m ^ 2)) = Real.sqrt 2 / (2 * m) := by
    rw [Real.sqrt_eq_iff_mul_self_eq_of_pos
      (div_pos (Real.sqrt_pos.mpr (by norm_num)) (mul_pos two_pos hm')), div_mul_div_comm,
      Real.mul_self_sqrt (by norm_num)]
    push_cast
    rw [div_eq_div_iff (mul_ne_zero (mul_ne_zero two_ne_zero hm0) (mul_ne_zero two_ne_zero hm0))
      (mul_ne_zero (mul_ne_zero four_ne_zero hs') (pow_ne_zero 2 hm0))]
    ring
  rw [h2, div_div, div_eq_div_iff (mul_ne_zero four_ne_zero hm0)
    (mul_ne_zero (mul_ne_zero two_ne_zero hm0) (mul_ne_zero two_ne_zero h3))]
  ring

theorem commutingDistance_blockDiagonal :
    (∀ K L : ℕ, 1 ≤ K → 1 ≤ L → ∀ (F : Type u) [Field F],
      let A : Matrix (Fin (2 * K) × Fin L) (Fin (2 * K) × Fin L) F :=
        Matrix.of fun p q => if p.1 = q.1 ∧
          (p.2.val = q.2.val + 1 ∨ q.2.val + 1 = L ∧ q.1.val < K ∧ p.2.val = 0) then 1 else 0
      let B : Matrix (Fin (2 * K) × Fin L) (Fin (2 * K) × Fin L) F :=
        Matrix.of fun p q => if p.1.val = q.1.val + 1 ∧ p.2 = q.2 then 1 else 0
      ∀ r : ℕ,
        let Ar := Matrix.blockDiagonal fun _ : Fin r => A
        let Br := Matrix.blockDiagonal fun _ : Fin r => B
        (∀ A' B' : Matrix ((Fin (2 * K) × Fin L) × Fin r) ((Fin (2 * K) × Fin L) × Fin r) F,
          A' * B' = B' * A' → r * (K * L) ≤ (K + L) * max (Ar - A').rank (Br - B').rank) ∧
        (∀ t : ℕ, t ≤ r → ∃ A' B' :
          Matrix ((Fin (2 * K) × Fin L) × Fin r) ((Fin (2 * K) × Fin L) × Fin r) F,
            A' * B' = B' * A' ∧ (Ar - A').rank = t * K ∧ (Br - B').rank = (r - t) * L) ∧
        ((K + L) ∣ r * L → IsLeast {k : ℕ | ∃ A' B' :
          Matrix ((Fin (2 * K) × Fin L) × Fin r) ((Fin (2 * K) × Fin L) × Fin r) F,
            A' * B' = B' * A' ∧ max (Ar - A').rank (Br - B').rank = k} (r * K * L / (K + L)))) ∧
    ∀ m s : ℕ, 1 ≤ m → 1 ≤ s → ∀ (F : Type u) [Field F],
      let A : Matrix (Fin (2 * m) × Fin m) (Fin (2 * m) × Fin m) F :=
        Matrix.of fun p q => if p.1 = q.1 ∧
          (p.2.val = q.2.val + 1 ∨ q.2.val + 1 = m ∧ q.1.val < m ∧ p.2.val = 0) then 1 else 0
      let B : Matrix (Fin (2 * m) × Fin m) (Fin (2 * m) × Fin m) F :=
        Matrix.of fun p q => if p.1.val = q.1.val + 1 ∧ p.2 = q.2 then 1 else 0
      let Ar := Matrix.blockDiagonal fun _ : Fin (2 * s) => A
      let Br := Matrix.blockDiagonal fun _ : Fin (2 * s) => B
      IsLeast {x : ℝ | ∃ A' B' :
        Matrix ((Fin (2 * m) × Fin m) × Fin (2 * s)) ((Fin (2 * m) × Fin m) × Fin (2 * s)) F,
          A' * B' = B' * A' ∧
            x = ((max (Ar - A').rank (Br - B').rank : ℕ) : ℝ) / (4 * s * m ^ 2)} (1 / (4 * m)) ∧
        (1 / (4 * m) : ℝ) =
          Real.sqrt (((Ar * Br - Br * Ar).rank : ℝ) / (4 * s * m ^ 2)) / (2 * Real.sqrt 2) := by
  refine ⟨fun K L hK hL F _ => ?_, fun m s hm hs F _ => ?_⟩
  · intro A B
    rw [show A = partialMapMatrix F (secondShift K L) from secondShift_matrix_eq K L F,
      show B = partialMapMatrix F (firstShift K L) from firstShift_matrix_eq K L F]
    intro r
    dsimp only
    refine ⟨fun A' B' hc => mul_le_add_mul_max K L F r A' B' hc,
      fun t ht => exists_commuting_split K L F r t ht hK hL, fun hdvd => ?_⟩
    obtain ⟨t, ht⟩ := hdvd
    have htr : t ≤ r := by
      by_contra h
      have h1 : r * L < t * L := mul_lt_mul_of_pos_right (by omega) (by omega)
      have h2 : t * L ≤ (K + L) * t := by
        rw [mul_comm t L]
        exact Nat.mul_le_mul_right t (by omega)
      exact absurd ht (ne_of_lt (h1.trans_le h2))
    have hKt : (K + L) * (K * t) = r * (K * L) := by
      rw [show (K + L) * (K * t) = K * ((K + L) * t) by ring, ← ht]
      ring
    have hval : r * K * L / (K + L) = K * t := by
      rw [show r * K * L = (K + L) * (K * t) by rw [hKt]; ring]
      exact Nat.mul_div_cancel_left _ (by omega)
    have hsplit : (r - t) * L = K * t := by
      rw [Nat.sub_mul, ht, add_mul, mul_comm L t, Nat.add_sub_cancel]
    refine ⟨?_, fun k hk => ?_⟩
    · obtain ⟨A', B', hc, h1, h2⟩ := exists_commuting_split K L F r t htr hK hL
      refine ⟨A', B', hc, ?_⟩
      rw [h1, h2, hsplit, hval, mul_comm t K, max_self]
    · obtain ⟨A', B', hc, rfl⟩ := hk
      rw [hval]
      refine Nat.le_of_mul_le_mul_left ?_ (show 0 < K + L by omega)
      rw [hKt]
      exact mul_le_add_mul_max K L F r A' B' hc
  · intro A B
    rw [show A = partialMapMatrix F (secondShift m m) from secondShift_matrix_eq m m F,
      show B = partialMapMatrix F (firstShift m m) from firstShift_matrix_eq m m F]
    dsimp only
    refine ⟨⟨?_, fun x hx => ?_⟩, ?_⟩
    · obtain ⟨A', B', hc, h1, h2⟩ := exists_commuting_split m m F (2 * s) s (by omega) hm hm
      refine ⟨A', B', hc, ?_⟩
      rw [h1, h2, show 2 * s - s = s by omega, max_self,
        div_eq_inv_four_mul m s hm hs]
    · obtain ⟨A', B', hc, rfl⟩ := hx
      exact inv_four_mul_le_div m s _ hm hs (mul_le_add_mul_max m m F (2 * s) A' B' hc)
    · rw [commutator_rank_blockDiagonal m m F (2 * s) hm hm]
      exact inv_four_mul_eq_sqrt m s hm hs

theorem blockDiagonalCommutingDistance : Statements.BlockDiagonalCommutingDistance.{u} := by
  intro K L hK hL F _ A B r
  exact ((commutingDistance_blockDiagonal.{u}).1 K L hK hL F r).2

end B0164
