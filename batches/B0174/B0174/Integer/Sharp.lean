module

public import B0174.Integer.Height
public import B0174.Integer.Threshold

@[expose] public section

namespace B0174

open Matrix Module B0038 Polynomial Statements B0034 B0034.Statements NumberField

noncomputable section

variable {p : ℕ} [Fact p.Prime] {s h e : ℕ} [NeZero s]

theorem intT_pad_row (k : Fin e) (y : gradedIndexType p s e) (hy : intT p s e (.inr k) y ≠ 0) :
    y = .inr k := by
  rw [intT, pmat_apply] at hy
  by_contra hne
  refine hy (ite_eq_right fun e' => hne ?_)
  have e2 := Option.some.inj e'
  have : cyclicShift p s e (.inr k) = .inr k := rfl
  exact (cyclicShift p s e).injective (e2.trans this.symm)

theorem intT_pad_col (k : Fin e) (y : gradedIndexType p s e) (hy : intT p s e y (.inr k) ≠ 0) :
    y = .inr k := by
  rw [intT, pmat_apply] at hy
  by_contra hne
  exact hy (ite_eq_right fun e' => hne (Option.some.inj e').symm)

omit [NeZero s] in
theorem one_add_pmat_pad_row (f : gradedIndexType p s e → Option (gradedIndexType p s e))
    (hf : ∀ j k, f j ≠ some (.inr k)) (k : Fin e) (y : gradedIndexType p s e)
    (hy : (1 + pmat ℤ f) (.inr k) y ≠ 0) : y = .inr k := by
  rw [Matrix.add_apply, pmat_apply, ite_eq_right (hf y k)] at hy
  by_contra hne
  apply hy
  rw [Matrix.one_apply_ne (fun e' => hne e'.symm)]
  simp

omit [NeZero s] in
theorem one_add_pmat_pad_col (f : gradedIndexType p s e → Option (gradedIndexType p s e))
    (hf : ∀ k, f (.inr k) = none) (k : Fin e) (y : gradedIndexType p s e)
    (hy : (1 + pmat ℤ f) y (.inr k) ≠ 0) : y = .inr k := by
  rw [Matrix.add_apply, pmat_apply, hf k] at hy
  by_contra hne
  apply hy
  rw [Matrix.one_apply_ne hne]
  simp

omit [NeZero s] in
theorem card_filter_isRight {K : ℕ} (ω : Fin K ≃ gradedIndexType p s e) :
    (Finset.univ.filter fun i : Fin K => (ω i).isRight).card = e := by
  rw [Finset.card_filter]
  rw [Equiv.sum_comp ω (fun x : gradedIndexType p s e => if x.isRight then 1 else 0),
    Fintype.sum_sum_type]
  simp

omit [NeZero s] in
theorem graphHeight_padded_le {K : ℕ} (ω : Fin K ≃ gradedIndexType p s e)
    (Z : Matrix (gradedIndexType p s e) (gradedIndexType p s e) ℤ) (hZ : Z.IsTotallyUnimodular)
    (hrow : ∀ k y, Z (.inr k) y ≠ 0 → y = .inr k) (hcol : ∀ k y, Z y (.inr k) ≠ 0 → y = .inr k) :
    graphHeight ((Z.submatrix ω ω).map (algebraMap ℤ ℚ)) ≤
      (2 * ((K : ℝ) - e) + e) * Real.log 2 / 2 := by
  rw [graphHeight_eq_of_isTotallyUnimodular _ (hZ.submatrix ω ω)]
  set P := Finset.univ.filter fun i : Fin K => (ω i).isRight with hP
  have hPe : P.card = e := card_filter_isRight ω
  have hSe : (Finset.univ \ P).card = K - e := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ P), Finset.card_univ, Fintype.card_fin,
      hPe]
  have hle := minorCount_le_of_identity_rows ((Z.submatrix ω ω).map (algebraMap ℤ ℚ)) P
    (fun i hi j hj => by
      rw [hP, Finset.mem_filter] at hi
      obtain ⟨k, hk⟩ : ∃ k, ω i = .inr k := by
        rcases h' : ω i with x | k
        · rw [h'] at hi; simp at hi
        · exact ⟨k, rfl⟩
      have hj' : Z (ω i) (ω j) ≠ 0 := by
        intro h0
        apply hj
        simp [h0]
      rw [hk] at hj'
      have := hrow k _ hj'
      exact ω.injective (this.trans hk.symm))
    (fun j hj i hi => by
      rw [hP, Finset.mem_filter] at hj
      obtain ⟨k, hk⟩ : ∃ k, ω j = .inr k := by
        rcases h' : ω j with x | k
        · rw [h'] at hj; simp at hj
        · exact ⟨k, rfl⟩
      have hi' : Z (ω i) (ω j) ≠ 0 := by
        intro h0
        apply hi
        simp [h0]
      rw [hk] at hi'
      have := hcol k _ hi'
      exact ω.injective (this.trans hk.symm))
  rw [hSe, hPe] at hle
  have hpos := minorCount_pos ((Z.submatrix ω ω).map (algebraMap ℤ ℚ))
  have hleR : (minorCount ((Z.submatrix ω ω).map (algebraMap ℤ ℚ)) : ℝ) ≤
      (2 : ℝ) ^ (2 * (K - e) + e) := by
    have heq : 2 ^ (K - e) * 2 ^ (K - e) * 2 ^ e = 2 ^ (2 * (K - e) + e) := by
      rw [← pow_add, ← pow_add, two_mul]
    rw [heq] at hle
    exact_mod_cast hle
  have hlog := Real.log_le_log hpos hleR
  rw [Real.log_pow] at hlog
  have hKe : e ≤ K := by
    have := Finset.card_le_univ P
    rw [hPe, Fintype.card_fin] at this
    exact this
  have hcast : ((2 * (K - e) + e : ℕ) : ℝ) = 2 * ((K : ℝ) - e) + e := by
    push_cast [Nat.cast_sub hKe]
    ring
  rw [hcast] at hlog
  linarith

set_option maxHeartbeats 800000 in
theorem heightThresholdSharp : HeightThresholdSharp := by
  intro τ hτ δ hδ L
  set c := ⌈1 / δ⌉₊ with hc
  set h := c + 4 with hhdef
  set s := 2 * h with hsdef
  have hs8 : 8 ≤ s := by omega
  have : NeZero s := ⟨by omega⟩
  have hsδ : (2 : ℝ) ≤ s * δ := by
    have hc1 : 1 / δ ≤ (c : ℝ) := Nat.le_ceil _
    have hsR : (s : ℝ) = 2 * ((c : ℝ) + 4) := by rw [hsdef, hhdef]; push_cast; ring
    rw [hsR]
    have : (1 : ℝ) ≤ c * δ := by
      rw [div_le_iff₀ hδ] at hc1
      linarith
    nlinarith
  obtain ⟨p, hp_ge, hp⟩ := Nat.exists_infinite_primes (32400 * s + L)
  have := Fact.mk hp
  have hmdef : planeCard p = p ^ 2 + p + 1 := card_projPlane p
  have hm32 : 32400 * s ≤ planeCard p := by rw [hmdef]; nlinarith
  set q := ⌈1 / τ⌉₊ with hq
  set K₀ := 11 * s * planeCard p with hK₀
  set e := K₀ * q with he
  have hcard : Fintype.card (gradedIndexType p s e) = K₀ + e := card_gradedIndexType
  set ω : Fin (K₀ + e) ≃ gradedIndexType p s e := (Fintype.equivFinOfCardEq hcard).symm with hω
  have hR : ∀ A : Matrix (gradedIndexType p s e) (gradedIndexType p s e) ℤ,
      A.submatrix ω ω = Matrix.reindexAlgEquiv ℤ ℤ ω.symm A := fun A => rfl
  have hTU := intTriple_unimodular_counts (p := p) (s := s) (h := h) (e := e)
  have hTunit : IsUnit ((intT p s e).submatrix ω ω) := by
    have hmul : intT p s e * pmat ℤ (fun j => some ((cyclicShift p s e).symm j)) = 1 := by
      rw [intT, pmat_mul]
      simp only [Option.bind_some, Equiv.apply_symm_apply]
      exact pmat_some
    have h1 : (intT p s e).submatrix ω ω *
        (pmat ℤ fun j => some ((cyclicShift p s e).symm j)).submatrix ω ω = 1 := by
      rw [submatrix_mul_equiv, hmul, submatrix_one_equiv]
    exact ⟨⟨_, _, h1, mul_eq_one_comm.mp h1⟩, rfl⟩
  have hXnil : ((intX p s h e).submatrix ω ω - 1) ^ 5 = 0 := by
    rw [hR, ← map_one (Matrix.reindexAlgEquiv ℤ ℤ ω.symm), ← map_sub, ← map_pow,
      intX_sub_one_pow, map_zero]
  have hYnil : ((intY p s h e).submatrix ω ω - 1) ^ 5 = 0 := by
    rw [hR, ← map_one (Matrix.reindexAlgEquiv ℤ ℤ ω.symm), ← map_sub, ← map_pow,
      intY_sub_one_pow, map_zero]
  have hXunit : IsUnit ((intX p s h e).submatrix ω ω) := by
    have hu := (show IsNilpotent ((intX p s h e).submatrix ω ω - 1) from
      ⟨5, hXnil⟩).isUnit_one_add
    simpa using hu
  have hYunit : IsUnit ((intY p s h e).submatrix ω ω) := by
    have hu := (show IsNilpotent ((intY p s h e).submatrix ω ω - 1) from
      ⟨5, hYnil⟩).isUnit_one_add
    simpa using hu
  have hXY : (intX p s h e).submatrix ω ω * (intY p s h e).submatrix ω ω =
      (intY p s h e).submatrix ω ω * (intX p s h e).submatrix ω ω := by
    rw [submatrix_mul_equiv, submatrix_mul_equiv, intX_mul_intY]
  have hTY : (intT p s e).submatrix ω ω * (intY p s h e).submatrix ω ω =
      (intY p s h e).submatrix ω ω * (intT p s e).submatrix ω ω := by
    rw [submatrix_mul_equiv, submatrix_mul_equiv, intT_mul_intY]
  have hKR : ((K₀ + e : ℕ) : ℝ) = 11 * s * planeCard p * (1 + q) := by
    rw [he, hK₀]
    push_cast
    ring
  have hTX : (((intT p s e).submatrix ω ω * (intX p s h e).submatrix ω ω -
      (intX p s h e).submatrix ω ω * (intT p s e).submatrix ω ω).rank : ℝ) ≤
      δ * ((K₀ + e : ℕ) : ℝ) := by
    rw [submatrix_mul_equiv, submatrix_mul_equiv]
    have hsub : ((intT p s e * intX p s h e).submatrix ω ω -
        (intX p s h e * intT p s e).submatrix ω ω) =
        (intT p s e * intX p s h e - intX p s h e * intT p s e).submatrix ω ω := rfl
    rw [hsub, rank_submatrix]
    have hrk := rank_intT_commutator_le (p := p) (s := s) (e := e) (h := h) rfl (by omega)
    have hrkR : ((intT p s e * intX p s h e - intX p s h e * intT p s e).rank : ℝ) ≤
        2 * planeCard p := by exact_mod_cast hrk
    rw [hKR]
    have hm0 : (0 : ℝ) ≤ planeCard p := Nat.cast_nonneg _
    have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg _
    have e1 : (2 : ℝ) * planeCard p ≤ 11 * planeCard p * (s * δ) := by nlinarith
    have e2 : 11 * (planeCard p : ℝ) * (s * δ) ≤ 11 * planeCard p * (s * δ) * (1 + q) :=
      le_mul_of_one_le_right (by positivity) (by linarith)
    have e3 : δ * (11 * s * planeCard p * (1 + q)) = 11 * planeCard p * (s * δ) * (1 + q) := by
      ring
    linarith
  have hzero : ∀ A B : Matrix (Fin (K₀ + e)) (Fin (K₀ + e)) ℤ, A * B = B * A →
      ((A * B - B * A).rank : ℝ) ≤ δ * ((K₀ + e : ℕ) : ℝ) := by
    intro A B hAB
    rw [hAB, sub_self, Matrix.rank_zero, Nat.cast_zero]
    positivity
  have hlog2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have hτq : 1 ≤ τ * q := by
    have := Nat.le_ceil (1 / τ)
    rw [← hq, div_le_iff₀ hτ] at this
    linarith
  have harith : (2 * (((K₀ + e : ℕ) : ℝ) - e) + e) * Real.log 2 / 2 ≤
      (Real.log 2 / 2 + τ) * ((K₀ + e : ℕ) : ℝ) := by
    have hK0R : ((K₀ + e : ℕ) : ℝ) - e = K₀ := by push_cast; ring
    rw [hK0R]
    have heR : (e : ℝ) = K₀ * q := by rw [he]; push_cast; ring
    have hK0 : (0 : ℝ) ≤ K₀ := Nat.cast_nonneg _
    push_cast
    rw [heR]
    have hl0 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    nlinarith [mul_le_mul_of_nonneg_left hτq hK0]
  have hm2 : 2 * s ≤ planeCard p := by nlinarith
  have hlarge : L < K₀ + e := by
    have hmL : L < planeCard p := by rw [hmdef]; omega
    have hmul := Nat.mul_le_mul_right (planeCard p) (show 1 ≤ 11 * s by omega)
    rw [one_mul, ← hK₀] at hmul
    omega
  refine ⟨K₀ + e, ![(intT p s e).submatrix ω ω, (intX p s h e).submatrix ω ω,
    (intY p s h e).submatrix ω ω], hlarge, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact ⟨hTunit, (hTU _ (by simp)).1.submatrix ω ω⟩
    · exact ⟨hXunit, (hTU _ (by simp)).1.submatrix ω ω⟩
    · exact ⟨hYunit, (hTU _ (by simp)).1.submatrix ω ω⟩
  · intro i j
    fin_cases i <;> fin_cases j
    · exact hzero _ _ rfl
    · exact hTX
    · exact hzero _ _ hTY
    · show (((intX p s h e).submatrix ω ω * (intT p s e).submatrix ω ω -
        (intT p s e).submatrix ω ω * (intX p s h e).submatrix ω ω).rank : ℝ) ≤ _
      rw [← neg_sub, ← neg_one_mul]
      exact le_trans (by exact_mod_cast Matrix.rank_mul_le_right _ _) hTX
    · exact hzero _ _ rfl
    · exact hzero _ _ hXY
    · exact hzero _ _ hTY.symm
    · exact hzero _ _ hXY.symm
    · exact hzero _ _ rfl
  · intro i
    fin_cases i
    · exact (graphHeight_padded_le ω (intT p s e) (hTU _ (by simp)).1 intT_pad_row
        intT_pad_col).trans
        harith
    · exact (graphHeight_padded_le ω (intX p s h e) (hTU _ (by simp)).1
        (one_add_pmat_pad_row _ (gradedMap_ne_inr xStep (baseMap p s h)))
        (one_add_pmat_pad_col _ fun k => rfl)).trans harith
    · exact (graphHeight_padded_le ω (intY p s h e) (hTU _ (by simp)).1
        (one_add_pmat_pad_row _ (gradedMap_ne_inr yStep (baseMap p s h)))
        (one_add_pmat_pad_col _ fun k => rfl)).trans harith
  · intro N' C' hC'
    by_contra hall
    push Not at hall
    have hNM : K₀ + e ≤ max (K₀ + e) N' := le_max_left _ _
    have hN'M : N' ≤ max (K₀ + e) N' := le_max_right _ _
    set M := max (K₀ + e) N' with hM
    have h0 := hall 0
    have h1 := hall 1
    have h2 := hall 2
    unfold padDist at h0 h1 h2
    rw [← hM] at h0 h1 h2
    set rT := (pad M (((intT p s e).submatrix ω ω).map (Int.castRingHom ℂ)) -
      pad M (C' 0)).rank with hrT
    set rX := (pad M (((intX p s h e).submatrix ω ω).map (Int.castRingHom ℂ)) -
      pad M (C' 1)).rank with hrX
    set rY := (pad M (((intY p s h e).submatrix ω ω).map (Int.castRingHom ℂ)) -
      pad M (C' 2)).rank with hrY
    change (rT : ℝ) < _ at h0
    change (rX : ℝ) < _ at h1
    change (rY : ℝ) < _ at h2
    set r := max rT (max rX rY) with hr
    have hTr : rT ≤ r := le_max_left _ _
    have hXr : rX ≤ r := (le_max_left _ _).trans (le_max_right _ _)
    have hYr : rY ≤ r := (le_max_right _ _).trans (le_max_right _ _)
    have hrlt : (r : ℝ) < min 1 (2 * τ / Real.log (3 / 2)) / (155 * 10 ^ 15) *
        ((K₀ + e : ℕ) : ℝ) := by
      rw [hr, Nat.cast_max, Nat.cast_max]
      exact max_lt h0 (max_lt h1 h2)
    have key := integer_graded_bound (p := p) (s := s) (h := h) (e := e) rfl hm2 ω hNM
      (pad M (C' 0)) (pad M (C' 1)) (pad M (C' 2))
      (by rw [← pad_mul hN'M, ← pad_mul hN'M, hC' 0 1])
      (by rw [← pad_mul hN'M, ← pad_mul hN'M, hC' 0 2]) r (le_trans le_rfl hTr)
      (le_trans le_rfl hXr) (le_trans le_rfl hYr)
    push_cast at key
    have hsR : (8 : ℝ) ≤ s := by exact_mod_cast hs8
    have hmR : (32400 : ℝ) * s ≤ planeCard p := by exact_mod_cast hm32
    have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
    have hsm : (s : ℝ) * planeCard p / 8 ≤
        6 * r * (54.5 + 144 * (6 * (27 * 39600 ^ 2))) := by
      have e1 : (planeCard p : ℝ) / 2 ≤ (s : ℝ) * planeCard p / 16 := by
        have := mul_le_mul_of_nonneg_right hsR (Nat.cast_nonneg (planeCard p))
        linarith
      have e2 : 2025 * (s : ℝ) ^ 2 ≤ (s : ℝ) * planeCard p / 16 := by
        have := mul_le_mul_of_nonneg_left hmR (Nat.cast_nonneg s)
        nlinarith
      linarith
    set cτ := min 1 (2 * τ / Real.log (3 / 2)) with hcτ
    have hlog32 : (1 : ℝ) / 3 ≤ Real.log (3 / 2) := by
      have := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 3 / 2 by norm_num)
      norm_num at this ⊢
      linarith
    have hc0 : 0 ≤ cτ := le_min zero_le_one (by
      have := Real.log_pos (show (1 : ℝ) < 3 / 2 by norm_num)
      positivity)
    have hc6 : cτ ≤ 6 * τ := by
      refine (min_le_right _ _).trans ?_
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    have hc1 : cτ ≤ 1 := min_le_left _ _
    have hqlt : (q : ℝ) < 1 / τ + 1 := Nat.ceil_lt_add_one (by positivity)
    have hcq : cτ * (1 + q) ≤ 8 := by
      have h1' : cτ * q ≤ cτ * (1 / τ + 1) := mul_le_mul_of_nonneg_left hqlt.le hc0
      have h2' : cτ * (1 / τ) ≤ 6 := by
        rw [mul_one_div, div_le_iff₀ hτ]
        linarith
      linarith
    rw [hKR] at hrlt
    have hsm0 : (0 : ℝ) ≤ s * planeCard p := by positivity
    have hΓpos : (0 : ℝ) < 6 * (54.5 + 144 * (6 * (27 * 39600 ^ 2))) := by norm_num
    have hfinal : (s : ℝ) * planeCard p / 8 <
        6 * (54.5 + 144 * (6 * (27 * 39600 ^ 2))) *
          (cτ / (155 * 10 ^ 15) * (11 * s * planeCard p * (1 + q))) := by
      have := mul_lt_mul_of_pos_left hrlt hΓpos
      linarith
    have heq : 6 * (54.5 + 144 * (6 * (27 * 39600 ^ 2))) *
          (cτ / (155 * 10 ^ 15) * (11 * s * planeCard p * (1 + q))) =
        (6 * (54.5 + 144 * (6 * (27 * 39600 ^ 2))) * 11 / (155 * 10 ^ 15)) * (cτ * (1 + q)) *
          (s * planeCard p) := by ring
    have hA0 : (0 : ℝ) ≤ 6 * (54.5 + 144 * (6 * (27 * 39600 ^ 2))) * 11 / (155 * 10 ^ 15) := by
      norm_num
    have hA : (6 * (54.5 + 144 * (6 * (27 * 39600 ^ 2))) * 11 / (155 * 10 ^ 15)) * 8 ≤
        (1 : ℝ) / 8 := by norm_num
    have hle1 := mul_le_mul_of_nonneg_left hcq hA0
    have hle2 := mul_le_mul_of_nonneg_right hle1 hsm0
    have hle3 := mul_le_mul_of_nonneg_right hA hsm0
    rw [heq] at hfinal
    linarith

end

end B0174
