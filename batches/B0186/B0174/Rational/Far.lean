module

public import B0174.Rational.Main

@[expose] public section

namespace B0174

open Matrix Module B0038 Statements Polynomial

noncomputable section

universe u

theorem card_filter_blockIndex {p : ℕ} [Fact p.Prime] {s : ℕ} (i : ℕ) (hi1 : 1 ≤ i)
    (his : i ≤ s) :
    (Finset.univ.filter fun x : Monomial × (Fin s × Fin (planeDim p)) =>
      (x.2.1 : ℕ) + 1 = i).card = 11 * planeDim p := by
  have e : (Finset.univ.filter fun x : Monomial × (Fin s × Fin (planeDim p)) =>
      (x.2.1 : ℕ) + 1 = i) = (Finset.univ : Finset Monomial) ×ˢ
        (({⟨i - 1, by omega⟩} : Finset (Fin s)) ×ˢ (Finset.univ : Finset (Fin (planeDim p)))) := by
    ext ⟨t, j, a⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
      Finset.mem_singleton, and_true, Fin.ext_iff]
    constructor <;> intro <;> omega
  rw [e, Finset.card_product, Finset.card_product, Finset.card_singleton, Finset.card_univ,
    Finset.card_univ, card_monomial, Fintype.card_fin, one_mul]

theorem rationalTriplesFar : RationalTriplesFar.{u} := by
  intro p hp hp2
  have := Fact.mk hp
  obtain ⟨k, hk⟩ : ∃ k, p = 2 * k + 1 := by
    rcases hp.eq_two_or_odd with h2 | h2
    · exact absurd h2 hp2
    · exact ⟨p / 2, by omega⟩
  have hp2le := hp.two_le
  have hs : p - 1 = 2 * k := by omega
  have hk1 : 1 ≤ k := by omega
  have hN : 11 * ((p - 1) * planeDim p) = 11 * (p - 1) * (p ^ 2 + p) := by
    rw [planeDim_eq]
    ring
  obtain ⟨e, -⟩ : ∃ e : Fin (11 * (p - 1) * (p ^ 2 + p)) ≃
      Monomial × (Fin (p - 1) × Fin (planeDim p)), True := ⟨gradedIndex p (p - 1) _ hN, trivial⟩
  refine ⟨tripleT ℚ e, tripleX ℚ e k, tripleY ℚ e k, ?_, ?_, ?_, isUnit_tripleT ℚ e,
    isUnit_tripleX ℚ e, isUnit_tripleY ℚ e, tripleX_sub_one_pow ℚ e, tripleY_sub_one_pow ℚ e,
    tripleX_mul_tripleY ℚ e, tripleT_mul_tripleY ℚ e, ?_, ?_⟩
  · rw [tripleT_eq_diagonal]
    exact isDiag_diagonal _
  · intro x
    have hx := (e x).2.1.isLt
    refine ⟨((e x).2.1 : ℕ) + 1, by omega, by omega, ?_⟩
    rw [tripleT_eq_diagonal, diagonal_apply_eq]
  · intro i hi1 hi2
    have hfilter : (Finset.univ.filter fun x => tripleT ℚ e x x = (i : ℚ)) =
        Finset.univ.filter fun x => ((e x).2.1 : ℕ) + 1 = i := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, tripleT_eq_diagonal,
        diagonal_apply_eq]
      exact Nat.cast_inj
    rw [hfilter, Finset.card_equiv e (s := Finset.univ.filter fun x => ((e x).2.1 : ℕ) + 1 = i)
      (t := Finset.univ.filter
        fun x : Monomial × (Fin (p - 1) × Fin (planeDim p)) => (x.2.1 : ℕ) + 1 = i) (by simp),
      card_filter_blockIndex i hi1 hi2, planeDim_eq]
  · rw [rank_tripleT_commutator ℚ e hk1 hs, planeDim_eq]
  · intro F _ _ N' T' X' Y' hTX hTY
    have hNM : 11 * (p - 1) * (p ^ 2 + p) ≤ max (11 * (p - 1) * (p ^ 2 + p)) N' :=
      le_max_left _ _
    have hN'M : N' ≤ max (11 * (p - 1) * (p ^ 2 + p)) N' := le_max_right _ _
    unfold padDist
    generalize max (11 * (p - 1) * (p ^ 2 + p)) N' = M at hNM hN'M ⊢
    generalize hrT : (pad M ((tripleT ℚ e).map (algebraMap ℚ F)) - pad M T').rank = rT
    generalize hrX : (pad M ((tripleX ℚ e k).map (algebraMap ℚ F)) - pad M X').rank = rX
    generalize hrY : (pad M ((tripleY ℚ e k).map (algebraMap ℚ F)) - pad M Y').rank = rY
    have hTr : rT ≤ max rT (max rX rY) := le_max_left _ _
    have hXr : rX ≤ max rT (max rX rY) := (le_max_left _ _).trans (le_max_right _ _)
    have hYr : rY ≤ max rT (max rX rY) := (le_max_right _ _).trans (le_max_right _ _)
    generalize max rT (max rX rY) = r at hTr hXr hYr ⊢
    by_contra hlt
    push Not at hlt
    rcases Nat.eq_zero_or_pos r with hr0 | hrpos
    · have hT0' := hrT.trans (show rT = 0 by omega)
      have hX0' := hrX.trans (show rX = 0 by omega)
      have hT0 := sub_eq_zero.mp (eq_zero_of_rank_eq_zero _ hT0')
      have hX0 := sub_eq_zero.mp (eq_zero_of_rank_eq_zero _ hX0')
      have hpad : pad M ((tripleT ℚ e * tripleX ℚ e k).map (algebraMap ℚ F)) =
          pad M ((tripleX ℚ e k * tripleT ℚ e).map (algebraMap ℚ F)) := by
        rw [Matrix.map_mul, Matrix.map_mul, pad_mul hNM, pad_mul hNM, hT0, hX0,
          ← pad_mul hN'M, ← pad_mul hN'M, hTX]
      have hcomm := Matrix.map_injective (algebraMap ℚ F).injective (pad_injective hNM hpad)
      have hrank := rank_tripleT_commutator ℚ e hk1 hs
      rw [hcomm, sub_self, Matrix.rank_zero] at hrank
      have : 0 < planeDim p := by rw [planeDim_eq]; positivity
      omega
    · by_cases hp3 : p = 3
      · have h1 : (11 * ((p : ℝ) - 1) * ((p : ℝ) ^ 2 + p)) / (644 * 10 ^ 13) < 1 := by
          rw [hp3]
          norm_num
        have h2 : (1 : ℝ) ≤ r := by exact_mod_cast hrpos
        linarith
      · have hk2 : 2 ≤ k := by
          rcases Nat.lt_or_ge k 2 with hk' | hk'
          · exact absurd (by omega : p = 3) hp3
          · exact hk'
        set Z' : Fin 3 → Matrix (Fin M) (Fin M) F := ![pad M T', pad M X', pad M Y'] with hZ'
        have hcomm' : ∀ x ∈ ({(0, 1), (0, 2)} : Set (Fin 3 × Fin 3)),
            Z' x.1 * Z' x.2 = Z' x.2 * Z' x.1 := by
          intro x hx
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
          rcases hx with rfl | rfl <;> simp [hZ', ← pad_mul hN'M, hTX, hTY]
        obtain ⟨Z'', hZc, hZr⟩ := exists_complex_commuting
          (![pad M (tripleT ℚ e), pad M (tripleX ℚ e k), pad M (tripleY ℚ e k)] :
            Fin 3 → Matrix (Fin M) (Fin M) ℚ) Z' _ hcomm'
        have h0 : ((pad M (tripleT ℚ e)).map (algebraMap ℚ ℂ) - Z'' 0).rank ≤
            ((pad M (tripleT ℚ e)).map (algebraMap ℚ F) - pad M T').rank := hZr 0
        have h1 : ((pad M (tripleX ℚ e k)).map (algebraMap ℚ ℂ) - Z'' 1).rank ≤
            ((pad M (tripleX ℚ e k)).map (algebraMap ℚ F) - pad M X').rank := hZr 1
        have h2 : ((pad M (tripleY ℚ e k)).map (algebraMap ℚ ℂ) - Z'' 2).rank ≤
            ((pad M (tripleY ℚ e k)).map (algebraMap ℚ F) - pad M Y').rank := hZr 2
        rw [← pad_map, ← pad_map, tripleT_map ℂ e, hrT] at h0
        rw [← pad_map, ← pad_map, tripleX_map ℂ e, hrX] at h1
        rw [← pad_map, ← pad_map, tripleY_map ℂ e, hrY] at h2
        have key := graded_rank_bound_complex hs hk2 (by omega) e hNM (Z'' 0) (Z'' 1) (Z'' 2)
          (hZc (0, 1) (by simp)) (hZc (0, 2) (by simp)) r (h0.trans hTr) (h1.trans hXr)
          (h2.trans hYr)
        have hsR : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega)]
          simp
        have hmR : ((planeDim p : ℕ) : ℝ) = (p : ℝ) ^ 2 + p := by
          rw [planeDim_eq]
          push_cast
          ring
        have hsm : (((p - 1) * planeDim p : ℕ) : ℝ) = ((p : ℝ) - 1) * ((p : ℝ) ^ 2 + p) := by
          rw [Nat.cast_mul, hsR, hmR]
        rw [hsm, hmR] at key
        push_cast at key hlt
        have hp5 : (5 : ℝ) ≤ p := by exact_mod_cast (show 5 ≤ p by omega)
        have hm0 : (0 : ℝ) ≤ (p : ℝ) ^ 2 + p := by positivity
        have hprod : ((p : ℝ) ^ 2 + p) / 2 ≤ ((p : ℝ) - 1) * ((p : ℝ) ^ 2 + p) / 8 := by
          nlinarith
        have hX0 : (0 : ℝ) ≤ ((p : ℝ) - 1) * ((p : ℝ) ^ 2 + p) := by nlinarith
        linarith

end

end B0174
