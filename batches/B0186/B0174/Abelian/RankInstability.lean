module

public import B0174.Rational.Far
public import B0174.Abelian.Standard

@[expose] public section

namespace B0174

open Matrix Module B0038 Statements

noncomputable section

universe u

theorem rank_map_le {K L : Type*} [Field K] [Field L] (f : K →+* L) {M : ℕ}
    (A : Matrix (Fin M) (Fin M) K) : (A.map f).rank ≤ A.rank := by
  obtain ⟨P, Q, hPQ⟩ := exists_mul_eq_of_rank A
  have h : (A.map f).rank = ((P * Q).map f).rank := by rw [← hPQ]
  rw [h, Matrix.map_mul]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_width _)

theorem rank_sub_comm {K : Type*} [Field K] {M : ℕ} (A B : Matrix (Fin M) (Fin M) K) :
    (B - A).rank = (A - B).rank := by
  have h1 : B - A = (-1 : Matrix (Fin M) (Fin M) K) * (A - B) := by
    rw [neg_one_mul, neg_sub]
  have h2 : A - B = (-1 : Matrix (Fin M) (Fin M) K) * (B - A) := by
    rw [neg_one_mul, neg_sub]
  apply le_antisymm
  · rw [h1]
    exact Matrix.rank_mul_le_right _ _
  · rw [h2]
    exact Matrix.rank_mul_le_right _ _

theorem exists_far_family (F : Type u) [Field F] [CharZero F] (k : ℕ) (hk : 3 ≤ k) (δ : ℝ)
    (hδ : 0 < δ) :
    ∃ (n : ℕ) (A : Fin k → Matrix (Fin n) (Fin n) F), 0 < n ∧ (∀ i, IsUnit (A i)) ∧
      (∀ i j, ((A i * A j - A j * A i).rank : ℝ) < δ * n) ∧
      ∀ (n' : ℕ) (B : Fin k → Matrix (Fin n') (Fin n') F), (∀ i j, B i * B j = B j * B i) →
        ∃ i, (n : ℝ) / (644 * 10 ^ 13) ≤ padDist (A i) (B i) := by
  obtain ⟨p, hp5, hp⟩ := Nat.exists_infinite_primes (⌈2 / (11 * δ)⌉₊ + 5)
  have hp2 : p ≠ 2 := by omega
  obtain ⟨T, X, Y, -, -, -, hTu, hXu, hYu, -, -, hXY, hTY, hrank, hfar⟩ :=
    rationalTriplesFar.{u} p hp hp2
  set A := fun i : Fin k =>
    if (i : ℕ) = 0 then T.map (algebraMap ℚ F) else if (i : ℕ) = 1 then X.map (algebraMap ℚ F)
      else if (i : ℕ) = 2 then Y.map (algebraMap ℚ F) else 1 with hA
  have hNpos : 0 < 11 * (p - 1) * (p ^ 2 + p) :=
    Nat.mul_pos (Nat.mul_pos (by norm_num) (by omega)) (Nat.add_pos_right _ hp.pos)
  have hcommTY : T.map (algebraMap ℚ F) * Y.map (algebraMap ℚ F) =
      Y.map (algebraMap ℚ F) * T.map (algebraMap ℚ F) := by
    rw [← Matrix.map_mul, ← Matrix.map_mul, hTY]
  have hcommXY : X.map (algebraMap ℚ F) * Y.map (algebraMap ℚ F) =
      Y.map (algebraMap ℚ F) * X.map (algebraMap ℚ F) := by
    rw [← Matrix.map_mul, ← Matrix.map_mul, hXY]
  have hTX : (T.map (algebraMap ℚ F) * X.map (algebraMap ℚ F) -
      X.map (algebraMap ℚ F) * T.map (algebraMap ℚ F)).rank ≤ 2 * (p ^ 2 + p) := by
    have e : T.map (algebraMap ℚ F) * X.map (algebraMap ℚ F) -
        X.map (algebraMap ℚ F) * T.map (algebraMap ℚ F) = (T * X - X * T).map (algebraMap ℚ F) := by
      change (algebraMap ℚ F).mapMatrix T * (algebraMap ℚ F).mapMatrix X -
        (algebraMap ℚ F).mapMatrix X * (algebraMap ℚ F).mapMatrix T =
        (algebraMap ℚ F).mapMatrix (T * X - X * T)
      rw [map_sub, map_mul, map_mul]
    rw [e, ← hrank]
    exact rank_map_le _ _
  have hbound : ∀ i j, (A i * A j - A j * A i).rank ≤ 2 * (p ^ 2 + p) := by
    have hz : ∀ P Q : Matrix (Fin (11 * (p - 1) * (p ^ 2 + p)))
        (Fin (11 * (p - 1) * (p ^ 2 + p))) F,
        P * Q = Q * P → (P * Q - Q * P).rank ≤ 2 * (p ^ 2 + p) := by
      intro P Q h
      rw [h, sub_self, Matrix.rank_zero]
      exact Nat.zero_le _
    intro i j
    simp only [hA]
    split_ifs
    all_goals first
      | exact hTX
      | (rw [rank_sub_comm]; exact hTX)
      | exact hz _ _ hcommTY
      | exact hz _ _ hcommTY.symm
      | exact hz _ _ hcommXY
      | exact hz _ _ hcommXY.symm
      | exact hz _ _ (by simp)
  have hNR : ((11 * (p - 1) * (p ^ 2 + p) : ℕ) : ℝ) = 11 * ((p : ℝ) - 1) * ((p : ℝ) ^ 2 + p) := by
    push_cast [Nat.cast_sub (show 1 ≤ p by omega)]
    ring
  refine ⟨11 * (p - 1) * (p ^ 2 + p), A, hNpos, ?_, ?_, ?_⟩
  · intro i
    simp only [hA]
    split_ifs
    · exact hTu.map (algebraMap ℚ F).mapMatrix
    · exact hXu.map (algebraMap ℚ F).mapMatrix
    · exact hYu.map (algebraMap ℚ F).mapMatrix
    · exact isUnit_one
  · intro i j
    have hdiv : (2 / (11 * δ) : ℝ) < (p : ℝ) - 1 := by
      have h1 := Nat.le_ceil (2 / (11 * δ))
      have h2 : ((⌈2 / (11 * δ)⌉₊ + 5 : ℕ) : ℝ) ≤ p := by exact_mod_cast hp5
      push_cast at h2
      linarith
    have h11 : (2 : ℝ) < 11 * δ * ((p : ℝ) - 1) := by
      rw [div_lt_iff₀ (by positivity)] at hdiv
      linarith
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
    have hm : (0 : ℝ) < (p : ℝ) ^ 2 + p := by positivity
    have hb : ((A i * A j - A j * A i).rank : ℝ) ≤ 2 * ((p : ℝ) ^ 2 + p) := by
      exact_mod_cast hbound i j
    rw [hNR]
    nlinarith
  · intro n' B hB
    have h := hfar F n' (B ⟨0, by omega⟩) (B ⟨1, by omega⟩) (B ⟨2, by omega⟩) (hB _ _) (hB _ _)
    rw [← hNR, Nat.cast_max, Nat.cast_max] at h
    rcases le_max_iff.mp h with h0 | h12
    · exact ⟨⟨0, by omega⟩, by simpa [hA] using h0⟩
    · rcases le_max_iff.mp h12 with h1 | h2
      · exact ⟨⟨1, by omega⟩, by simpa [hA] using h1⟩
      · exact ⟨⟨2, by omega⟩, by simpa [hA] using h2⟩


theorem zkNotRankStable : ZkNotRankStable.{u} := by
  intro F _ _ k hk
  refine ⟨1 / 10 ^ 16, by positivity, fun δ hδ => ?_⟩
  obtain ⟨n, A, hn, hu, hc, hfar⟩ := exists_far_family F k hk δ hδ
  refine ⟨n, fun i => (hu i).unit, fun i j => ?_, fun n' B hB => ?_⟩
  · have e : (((hu i).unit * (hu j).unit * ((hu i).unit)⁻¹ * ((hu j).unit)⁻¹ :
        Matrix.GeneralLinearGroup (Fin n) F) : Matrix (Fin n) (Fin n) F) - 1 =
        (A i * A j - A j * A i) * (((hu i).unit⁻¹ : Matrix.GeneralLinearGroup (Fin n) F) :
          Matrix (Fin n) (Fin n) F) *
          (((hu j).unit⁻¹ : Matrix.GeneralLinearGroup (Fin n) F) : Matrix (Fin n) (Fin n) F) := by
      have hi : A i * (((hu i).unit⁻¹ : Matrix.GeneralLinearGroup (Fin n) F) :
          Matrix (Fin n) (Fin n) F) = 1 := (hu i).mul_val_inv
      have hj : A j * (((hu j).unit⁻¹ : Matrix.GeneralLinearGroup (Fin n) F) :
          Matrix (Fin n) (Fin n) F) = 1 := (hu j).mul_val_inv
      simp only [Units.val_mul, IsUnit.unit_spec]
      rw [sub_mul, sub_mul, Matrix.mul_assoc (A j) (A i), hi, Matrix.mul_one, hj]
    refine lt_of_eq_of_lt (congrArg (fun M : Matrix (Fin n) (Fin n) F => (M.rank : ℝ)) e) ?_
    refine lt_of_le_of_lt ?_ (hc i j)
    exact_mod_cast (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_left _ _)
  · obtain ⟨i, hi⟩ := hfar n' (fun i => (B i : Matrix (Fin n') (Fin n') F))
      (fun i j => by
        show (B i : Matrix (Fin n') (Fin n') F) * B j = B j * B i
        rw [← Units.val_mul, ← Units.val_mul, hB])
    refine ⟨i, ?_⟩
    have hi' : (n : ℝ) / (644 * 10 ^ 13) ≤ padDist (A i) (B i : Matrix (Fin n') (Fin n') F) := hi
    show (1 / 10 ^ 16 : ℝ) * n ≤ padDist (A i) (B i : Matrix (Fin n') (Fin n') F)
    linarith [Nat.cast_nonneg (α := ℝ) n]

theorem abelianLieNotFlexiblyStable : AbelianLieNotFlexiblyStable.{u} := by
  intro F _ _ k hk
  refine ⟨1 / (2 * 10 ^ 16), by positivity, fun δ hδ => ?_⟩
  obtain ⟨n, A, hn, -, hc, hfar⟩ := exists_far_family F k hk δ hδ
  refine ⟨n, A, fun i j => (hc i j).le, fun n' B hB => ?_⟩
  obtain ⟨i, hi⟩ := hfar n' B hB
  refine ⟨i, ?_⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  linarith

end

end B0174
