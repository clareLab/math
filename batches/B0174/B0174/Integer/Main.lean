module

public import B0174.Integer.Far
public import Mathlib.NumberTheory.Bertrand

@[expose] public section

namespace B0174

open Matrix Module B0038 Polynomial Statements

noncomputable section

universe u

theorem map_intCast_rat_map {ι : Type*} (F : Type*) [Field F] [CharZero F] (A : Matrix ι ι ℤ) :
    (A.map (Int.castRingHom ℚ)).map (algebraMap ℚ F) = A.map (Int.castRingHom F) := by
  ext i j
  simp

theorem exists_prime_parameters (s K : ℕ) (hs : 8 ≤ s) (hK : 44 * s * (129600 * s) ≤ K) :
    ∃ p : ℕ, p.Prime ∧ 22 * s * (p ^ 2 + p + 1) ≤ K ∧ K < 176 * s * (p ^ 2 + p + 1) ∧
      32400 * s ≤ p ^ 2 + p + 1 := by
  set Q := K / (44 * s) with hQ
  have hs0 : 0 < 44 * s := by omega
  have hQ1 : 129600 * s ≤ Q := by
    rw [hQ, Nat.le_div_iff_mul_le hs0]
    nlinarith
  have hQ2 : Q * (44 * s) ≤ K := Nat.div_mul_le_self K (44 * s)
  have hQ3 : K < Q * (44 * s) + 44 * s := Nat.lt_div_mul_add hs0
  set X₀ := Nat.sqrt Q with hX₀
  have hX1 : X₀ ^ 2 ≤ Q := Nat.sqrt_le' Q
  have hX2 : Q < (X₀ + 1) ^ 2 := Nat.lt_succ_sqrt' Q
  have hX₀2 : 2 ≤ X₀ := by
    by_contra hlt
    have : X₀ + 1 ≤ 2 := by omega
    have : (X₀ + 1) ^ 2 ≤ 4 := by nlinarith
    omega
  set n := X₀ / 2 with hn
  have hn0 : n ≠ 0 := by omega
  obtain ⟨p, hp, hnp, hp2n⟩ := Nat.exists_prime_lt_and_le_two_mul n hn0
  have hp2 := hp.two_le
  have hpX : p ≤ X₀ := by omega
  have hX0p : X₀ + 1 ≤ 2 * p := by omega
  have hpp : p ^ 2 ≤ Q := le_trans (Nat.pow_le_pow_left hpX 2) hX1
  have hm1 : p ^ 2 + p + 1 ≤ 2 * Q := by nlinarith
  have hm2 : Q < 4 * (p ^ 2 + p + 1) := by
    have : (X₀ + 1) ^ 2 ≤ (2 * p) ^ 2 := Nat.pow_le_pow_left hX0p 2
    nlinarith
  refine ⟨p, hp, ?_, ?_, ?_⟩
  · nlinarith
  · nlinarith
  · nlinarith

theorem integerTriplesFar : IntegerTriplesFar.{u} := by
  intro δ hδ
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
  change ∀ K ≥ 44 * s * (129600 * s), _
  intro K hK
  obtain ⟨p, hp, hK1, hK2, hm32⟩ := exists_prime_parameters s K hs8 hK
  have := Fact.mk hp
  have hmdef : planeCard p = p ^ 2 + p + 1 := card_projPlane p
  rw [← hmdef] at hK1 hK2 hm32
  set e := K - 11 * s * planeCard p with he
  have hcard : Fintype.card (gradedIndexType p s e) = K := by
    rw [card_gradedIndexType, he]
    exact Nat.add_sub_cancel' (by nlinarith)
  set ω : Fin K ≃ gradedIndexType p s e := (Fintype.equivFinOfCardEq hcard).symm with hω
  have hR : ∀ A : Matrix (gradedIndexType p s e) (gradedIndexType p s e) ℤ,
      A.submatrix ω ω = Matrix.reindexAlgEquiv ℤ ℤ ω.symm A := fun A => rfl
  have hinv : ∀ A : Matrix (gradedIndexType p s e) (gradedIndexType p s e) ℤ,
      (A.submatrix ω ω)⁻¹ = A⁻¹.submatrix ω ω := fun A => inv_submatrix_equiv A ω ω
  have hgen : ∀ W ∈ ({intT p s e, intX p s h e, intY p s h e, (intT p s e)⁻¹, (intX p s h e)⁻¹,
      (intY p s h e)⁻¹} : Set (Matrix (gradedIndexType p s e) (gradedIndexType p s e) ℤ)),
      (W.submatrix ω ω).IsTotallyUnimodular ∧
      (∀ i, (Finset.univ.filter fun j => W.submatrix ω ω i j ≠ 0).card ≤ 11) ∧
      (∀ j, (Finset.univ.filter fun i => W.submatrix ω ω i j ≠ 0).card ≤ 11) := by
    intro W hW
    obtain ⟨htu, hr, hcol⟩ := intTriple_unimodular_counts W hW
    exact ⟨htu.submatrix ω ω, fun i => (card_filter_submatrix_row ω W i).trans_le (hr _),
      fun j => (card_filter_submatrix_col ω W j).trans_le (hcol _)⟩
  refine ⟨(intT p s e).submatrix ω ω, (intX p s h e).submatrix ω ω,
    (intY p s h e).submatrix ω ω, ?_, fun i j => intX_entries (ω i) (ω j),
    fun i j => intY_entries (ω i) (ω j), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨ω.trans ((cyclicShift p s e).symm.trans ω.symm), ?_⟩
    ext i j
    simp only [submatrix_apply, intT, pmat_apply, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply,
      Equiv.toPEquiv_apply, Option.mem_def, Equiv.trans_apply, Option.some.injEq]
    refine if_congr ⟨fun hij => ?_, fun hij => ?_⟩ rfl rfl
    · rw [← hij]
      simp
    · rw [← hij]
      simp
  · rw [hR, ← map_one (Matrix.reindexAlgEquiv ℤ ℤ ω.symm), ← map_sub, ← map_pow,
      intX_sub_one_pow, map_zero]
  · rw [hR, ← map_one (Matrix.reindexAlgEquiv ℤ ℤ ω.symm), ← map_sub, ← map_pow,
      intY_sub_one_pow, map_zero]
  · intro Z hZ
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hZ
    rcases hZ with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hgen _ (by simp)
    · exact hgen _ (by simp)
    · exact hgen _ (by simp)
    · rw [hinv]
      exact hgen _ (by simp)
    · rw [hinv]
      exact hgen _ (by simp)
    · rw [hinv]
      exact hgen _ (by simp)
  · rw [submatrix_mul_equiv, submatrix_mul_equiv, intX_mul_intY]
  · rw [submatrix_mul_equiv, submatrix_mul_equiv, intT_mul_intY]
  · rw [submatrix_mul_equiv, submatrix_mul_equiv]
    have hsub : ((intT p s e * intX p s h e).submatrix ω ω -
        (intX p s h e * intT p s e).submatrix ω ω) =
        (intT p s e * intX p s h e - intX p s h e * intT p s e).submatrix ω ω := rfl
    rw [hsub, rank_submatrix]
    have hrk := rank_intT_commutator_le (p := p) (s := s) (e := e) (h := h) rfl (by omega)
    have hrkR : ((intT p s e * intX p s h e - intX p s h e * intT p s e).rank : ℝ) ≤
        2 * planeCard p := by exact_mod_cast hrk
    have hK1R : (22 * s * planeCard p : ℝ) ≤ K := by exact_mod_cast hK1
    have hm0 : (0 : ℝ) ≤ planeCard p := Nat.cast_nonneg _
    nlinarith
  · intro F _ _ N' T' X' Y' hTX hTY
    have hNM : K ≤ max K N' := le_max_left _ _
    have hN'M : N' ≤ max K N' := le_max_right _ _
    unfold padDist
    generalize max K N' = M at hNM hN'M ⊢
    generalize hrT : (pad M (((intT p s e).submatrix ω ω).map (Int.castRingHom F)) -
      pad M T').rank = rT
    generalize hrX : (pad M (((intX p s h e).submatrix ω ω).map (Int.castRingHom F)) -
      pad M X').rank = rX
    generalize hrY : (pad M (((intY p s h e).submatrix ω ω).map (Int.castRingHom F)) -
      pad M Y').rank = rY
    have hTr : rT ≤ max rT (max rX rY) := le_max_left _ _
    have hXr : rX ≤ max rT (max rX rY) := (le_max_left _ _).trans (le_max_right _ _)
    have hYr : rY ≤ max rT (max rX rY) := (le_max_right _ _).trans (le_max_right _ _)
    generalize max rT (max rX rY) = r at hTr hXr hYr ⊢
    set Z' : Fin 3 → Matrix (Fin M) (Fin M) F := ![pad M T', pad M X', pad M Y'] with hZ'
    have hcomm' : ∀ x ∈ ({(0, 1), (0, 2)} : Set (Fin 3 × Fin 3)),
        Z' x.1 * Z' x.2 = Z' x.2 * Z' x.1 := by
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl <;> simp [hZ', ← pad_mul hN'M, hTX, hTY]
    obtain ⟨Z'', hZc, hZr⟩ := exists_complex_commuting
      (![pad M (((intT p s e).submatrix ω ω).map (Int.castRingHom ℚ)),
        pad M (((intX p s h e).submatrix ω ω).map (Int.castRingHom ℚ)),
        pad M (((intY p s h e).submatrix ω ω).map (Int.castRingHom ℚ))] :
          Fin 3 → Matrix (Fin M) (Fin M) ℚ) Z' _ hcomm'
    have h0 : ((pad M (((intT p s e).submatrix ω ω).map (Int.castRingHom ℚ))).map
        (algebraMap ℚ ℂ) - Z'' 0).rank ≤
        ((pad M (((intT p s e).submatrix ω ω).map (Int.castRingHom ℚ))).map (algebraMap ℚ F) -
          pad M T').rank := hZr 0
    have h1 : ((pad M (((intX p s h e).submatrix ω ω).map (Int.castRingHom ℚ))).map
        (algebraMap ℚ ℂ) - Z'' 1).rank ≤
        ((pad M (((intX p s h e).submatrix ω ω).map (Int.castRingHom ℚ))).map (algebraMap ℚ F) -
          pad M X').rank := hZr 1
    have h2 : ((pad M (((intY p s h e).submatrix ω ω).map (Int.castRingHom ℚ))).map
        (algebraMap ℚ ℂ) - Z'' 2).rank ≤
        ((pad M (((intY p s h e).submatrix ω ω).map (Int.castRingHom ℚ))).map (algebraMap ℚ F) -
          pad M Y').rank := hZr 2
    rw [← pad_map, ← pad_map, map_intCast_rat_map, map_intCast_rat_map, hrT] at h0
    rw [← pad_map, ← pad_map, map_intCast_rat_map, map_intCast_rat_map, hrX] at h1
    rw [← pad_map, ← pad_map, map_intCast_rat_map, map_intCast_rat_map, hrY] at h2
    have key := integer_graded_bound (p := p) (s := s) (h := h) (e := e) rfl (by omega) ω hNM
      (Z'' 0) (Z'' 1) (Z'' 2) (hZc (0, 1) (by simp)) (hZc (0, 2) (by simp)) r (h0.trans hTr)
      (h1.trans hXr) (h2.trans hYr)
    push_cast at key
    by_contra hlt
    push Not at hlt
    have hsR : (8 : ℝ) ≤ s := by exact_mod_cast hs8
    have hmR : (32400 : ℝ) * s ≤ planeCard p := by exact_mod_cast hm32
    have hKR : (K : ℝ) < 176 * s * planeCard p := by exact_mod_cast hK2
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
    have hK' : (K : ℝ) < 8448 * (54.5 + 144 * (6 * (27 * 39600 ^ 2))) * r := by
      nlinarith
    have hΓ : (8448 : ℝ) * (54.5 + 144 * (6 * (27 * 39600 ^ 2))) ≤ 31 * 10 ^ 16 := by norm_num
    have hlt' : (r : ℝ) * (31 * 10 ^ 16) < K := by
      rw [lt_div_iff₀ (by norm_num)] at hlt
      linarith
    nlinarith [mul_le_mul_of_nonneg_right hΓ hr0]

end

end B0174
