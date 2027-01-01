module

public import B0198.RamifiedCharacters.Core.FarRectangle
public import B0198.RamifiedCharacters.Core.PairReversal

@[expose] public section

noncomputable section

namespace B0198.Moment

open B0198.Arithmetic B0198.Twists NumberField

theorem complex_sign_add (a b : ZMod 2) :
    (if a + b = 0 then (1 : ℂ) else -1) =
      (if a = 0 then (1 : ℂ) else -1) * (if b = 0 then (1 : ℂ) else -1) := by
  rcases zmod_two_cases a with rfl | rfl <;> rcases zmod_two_cases b with rfl | rfl <;>
    simp [zmod_two_one_add_one]

theorem norm_complex_sign (a : ZMod 2) : ‖(if a = 0 then (1 : ℂ) else -1)‖ = 1 := by
  split_ifs <;> simp

theorem norm_sum_le_sum_fibres {ι κ ρ σ : Type} [DecidableEq ρ] [DecidableEq σ] (R : Finset ι)
    (Q : Finset κ) (s : Finset ρ) (t : Finset σ) (f : ι → ρ) (g : κ → σ)
    (hf : ∀ p ∈ R, f p ∈ s) (hg : ∀ q ∈ Q, g q ∈ t) (F : ι → κ → ℂ) :
    ‖∑ p ∈ R, ∑ q ∈ Q, F p q‖ ≤
      ∑ r ∈ s, ∑ r' ∈ t, ‖∑ p ∈ R with f p = r, ∑ q ∈ Q with g q = r', F p q‖ := by
  have e : ∑ p ∈ R, ∑ q ∈ Q, F p q =
      ∑ r ∈ s, ∑ r' ∈ t, ∑ p ∈ R with f p = r, ∑ q ∈ Q with g q = r', F p q := by
    rw [← Finset.sum_fiberwise_of_maps_to hf]
    refine Finset.sum_congr rfl fun r _ => ?_
    calc ∑ p ∈ R with f p = r, ∑ q ∈ Q, F p q
        = ∑ p ∈ R with f p = r, ∑ r' ∈ t, ∑ q ∈ Q with g q = r', F p q :=
          Finset.sum_congr rfl fun p _ => (Finset.sum_fiberwise_of_maps_to hg _).symm
      _ = _ := Finset.sum_comm
  rw [e]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ => norm_sum_le _ _)

variable {D : Datum}

theorem pair_rectangle (hrect : B0198.Moment.Arith.GaloisRectangleDyadic)
    (hrow : Means.RowCharacters) (hbig : B0198.Moment.Arith.IsEnlargedAll) (D : Datum)
    (d : LowDatum D) (c : ℝ) (hc : 0 < c) :
    ∃ (n : ℕ) (E K : ℝ), 0 ≤ E ∧ 0 < K ∧
    ∀ (lr lc : Residue D d.lattice 1 × ZMod 2 →+ ZMod 2)
      (mr mc : Residue D d.lattice 1 × ZMod 2) (A B : ℝ), 2 ≤ A → A ^ E ≤ B → 2 ≤ B →
    ∀ rows cols : Finset (PrimeIdeal D.F),
      (∀ p ∈ rows, ((2 : 𝓞 D.F) ∉ p.asIdeal ∧ p ∉ enlargedSet D) ∧ primeNorm p ≤ A ∧
        extendedDualAction d (selPhi D.L p) lr = lr ∧ extendedAction d (selPhi D.L p) mr = mr) →
      (∀ q ∈ cols, ((2 : 𝓞 D.F) ∉ q.asIdeal ∧ q ∉ enlargedSet D) ∧ q ∉ rows ∧
        primeNorm q ∈ Set.Icc B (2 * B) ∧
        extendedDualAction d (selPhi D.L q) lc = lc ∧ extendedAction d (selPhi D.L q) mc = mc) →
      (∀ p ∈ rows, ∀ p' ∈ rows, ∀ w : Place D.F, IsOld (enlargedSet D) w →
        ∃ x : Residue D d.lattice 1 × ZMod 2 →+ ZMod 2, ∀ g ∈ decomposition D.L w,
          sectionExtendedDual d p lr g - sectionExtendedDual d p' lr g =
            extendedDualAction d g x - x) →
      (∀ q ∈ cols, ∀ q' ∈ cols, ∀ w : Place D.F, IsOld (enlargedSet D) w →
        ∃ x : Residue D d.lattice 1 × ZMod 2, ∀ g ∈ decomposition D.L w,
          sectionExtended d q mc g - sectionExtended d q' mc g = extendedAction d g x - x) →
      (∃ k, lc (extendedAction d k mr) + lr (extendedAction d k⁻¹ mc) ≠ 0) →
      (rows.card : ℝ) ≤ c * A → (cols.card : ℝ) ≤ c * B →
    ∀ u v : PrimeIdeal D.F → ℂ, (∀ p ∈ rows, ‖u p‖ ≤ 1) → (∀ q ∈ cols, ‖v q‖ ≤ 1) →
      ‖∑ p ∈ rows, ∑ q ∈ cols, u p * v q *
        (if lr (sectionExtended d q mc (selPhi D.L p)) +
            lc (sectionExtended d p mr (selPhi D.L q)) = 0 then (1 : ℂ) else -1)‖ ≤
        K * A * B * (1 + Real.log B) ^ n / Real.sqrt A := by
  obtain ⟨n, E, K, hE, hK, h⟩ := far_rectangle hrect hrow hbig D d c hc
  refine ⟨n, E, K, hE, hK, ?_⟩
  intro lr lc mr mc A B hA hAB hB rows cols hrows hcols hcolR hcolC h5 hr hs u v hu hv
  have hA0 : 0 < A := by linarith
  have hB0 : 0 < B := by linarith
  have hL : 0 ≤ 1 + Real.log B := by linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ B)]
  have hbound : 0 ≤ K * A * B * (1 + Real.log B) ^ n / Real.sqrt A :=
    div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hK.le hA0.le) hB0.le) (pow_nonneg hL n))
      (Real.sqrt_nonneg A)
  rcases rows.eq_empty_or_nonempty with hR | ⟨p₀, hp₀⟩
  · rw [hR, Finset.sum_empty, norm_zero]
    exact hbound
  rcases cols.eq_empty_or_nonempty with hQ | ⟨q₀, hq₀⟩
  · simp only [hQ, Finset.sum_empty, Finset.sum_const_zero, norm_zero]
    exact hbound
  obtain ⟨c₀, hc₀⟩ : ∃ c₀, c₀ = lr (sectionExtended d q₀ mc (selPhi D.L p₀)) +
      sectionExtendedDual d p₀ lr (selPhi D.L q₀) mc := ⟨_, rfl⟩
  have hne : ∀ {x y : PrimeIdeal D.F}, x ∈ rows → y ∉ rows → x ≠ y :=
    fun hx hy e => hy (e ▸ hx)
  have key : ∀ p ∈ rows, ∀ q ∈ cols,
      (if lr (sectionExtended d q mc (selPhi D.L p)) +
          lc (sectionExtended d p mr (selPhi D.L q)) = 0 then (1 : ℂ) else -1) =
        (if lc (sectionExtended d p mr (selPhi D.L q)) +
            sectionExtendedDual d p lr (selPhi D.L q) mc = 0 then (1 : ℂ) else -1) *
          (if c₀ = 0 then (1 : ℂ) else -1) := by
    intro p hp q hq
    obtain ⟨hpa, -, hlp, -⟩ := hrows p hp
    obtain ⟨hp₀a, -, hlp₀, -⟩ := hrows p₀ hp₀
    obtain ⟨hqa, hqR, -, -, hmq⟩ := hcols q hq
    obtain ⟨hq₀a, hq₀R, -, -, hmq₀⟩ := hcols q₀ hq₀
    rw [hc₀, pair_phase_reversal hrow d (lq := lc) (mp := mr) hpa hqa hp₀a hq₀a (hne hp hqR)
      (hne hp hq₀R) (hne hp₀ hqR) (hne hp₀ hq₀R) hlp hlp₀ hmq hmq₀ (hcolR p hp p₀ hp₀)
      (hcolC q hq q₀ hq₀)]
    exact complex_sign_add _ _
  calc ‖∑ p ∈ rows, ∑ q ∈ cols, u p * v q *
        (if lr (sectionExtended d q mc (selPhi D.L p)) +
            lc (sectionExtended d p mr (selPhi D.L q)) = 0 then (1 : ℂ) else -1)‖
      = ‖(if c₀ = 0 then (1 : ℂ) else -1) * ∑ p ∈ rows, ∑ q ∈ cols, u p * v q *
          (if lc (sectionExtended d p mr (selPhi D.L q)) +
            sectionExtendedDual d p lr (selPhi D.L q) mc = 0 then (1 : ℂ) else -1)‖ := by
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p hp => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun q hq => ?_
        rw [key p hp q hq]
        ring
    _ = ‖∑ p ∈ rows, ∑ q ∈ cols, u p * v q *
          (if lc (sectionExtended d p mr (selPhi D.L q)) +
            sectionExtendedDual d p lr (selPhi D.L q) mc = 0 then (1 : ℂ) else -1)‖ := by
        rw [norm_mul, norm_complex_sign, one_mul]
    _ ≤ _ := h lr lc mr mc A B hA hAB hB rows cols hrows hcols h5 hr hs u v hu hv

theorem coloured_pair_rectangle (hrect : B0198.Moment.Arith.GaloisRectangleDyadic)
    (hrow : Means.RowCharacters) (hbig : B0198.Moment.Arith.IsEnlargedAll) (D : Datum)
    (d : LowDatum D) (c : ℝ) (hc : 0 < c) :
    ∃ (n : ℕ) (E K : ℝ), 0 ≤ E ∧ 0 < K ∧
    ∀ {ι κ : Type} [DecidableEq ι] [DecidableEq κ] (colR : PrimeIdeal D.F → ι)
      (colC : PrimeIdeal D.F → κ) (sR : Finset ι) (sC : Finset κ)
      (lr lc : Residue D d.lattice 1 × ZMod 2 →+ ZMod 2)
      (mr mc : Residue D d.lattice 1 × ZMod 2) (A B : ℝ), 2 ≤ A → A ^ E ≤ B → 2 ≤ B →
    ∀ rows cols : Finset (PrimeIdeal D.F),
      (∀ p ∈ rows, ((2 : 𝓞 D.F) ∉ p.asIdeal ∧ p ∉ enlargedSet D) ∧ primeNorm p ≤ A ∧
        extendedDualAction d (selPhi D.L p) lr = lr ∧ extendedAction d (selPhi D.L p) mr = mr) →
      (∀ q ∈ cols, ((2 : 𝓞 D.F) ∉ q.asIdeal ∧ q ∉ enlargedSet D) ∧ q ∉ rows ∧
        primeNorm q ∈ Set.Icc B (2 * B) ∧
        extendedDualAction d (selPhi D.L q) lc = lc ∧ extendedAction d (selPhi D.L q) mc = mc) →
      (∀ p ∈ rows, colR p ∈ sR) → (∀ q ∈ cols, colC q ∈ sC) →
      (∀ p ∈ rows, ∀ p' ∈ rows, colR p = colR p' → ∀ w : Place D.F, IsOld (enlargedSet D) w →
        ∃ x : Residue D d.lattice 1 × ZMod 2 →+ ZMod 2, ∀ g ∈ decomposition D.L w,
          sectionExtendedDual d p lr g - sectionExtendedDual d p' lr g =
            extendedDualAction d g x - x) →
      (∀ q ∈ cols, ∀ q' ∈ cols, colC q = colC q' → ∀ w : Place D.F, IsOld (enlargedSet D) w →
        ∃ x : Residue D d.lattice 1 × ZMod 2, ∀ g ∈ decomposition D.L w,
          sectionExtended d q mc g - sectionExtended d q' mc g = extendedAction d g x - x) →
      (∃ k, lc (extendedAction d k mr) + lr (extendedAction d k⁻¹ mc) ≠ 0) →
      (rows.card : ℝ) ≤ c * A → (cols.card : ℝ) ≤ c * B →
    ∀ u v : PrimeIdeal D.F → ℂ, (∀ p ∈ rows, ‖u p‖ ≤ 1) → (∀ q ∈ cols, ‖v q‖ ≤ 1) →
      ‖∑ p ∈ rows, ∑ q ∈ cols, u p * v q *
        (if lr (sectionExtended d q mc (selPhi D.L p)) +
            lc (sectionExtended d p mr (selPhi D.L q)) = 0 then (1 : ℂ) else -1)‖ ≤
        sR.card * sC.card * (K * A * B * (1 + Real.log B) ^ n / Real.sqrt A) := by
  obtain ⟨n, E, K, hE, hK, h⟩ := pair_rectangle hrect hrow hbig D d c hc
  refine ⟨n, E, K, hE, hK, ?_⟩
  intro ι κ _ _ colR colC sR sC lr lc mr mc A B hA hAB hB rows cols hrows hcols hR hC hcolR
    hcolC h5 hr hs u v hu hv
  refine (norm_sum_le_sum_fibres rows cols sR sC colR colC hR hC _).trans ?_
  calc ∑ r ∈ sR, ∑ r' ∈ sC, ‖∑ p ∈ rows with colR p = r, ∑ q ∈ cols with colC q = r',
        u p * v q * (if lr (sectionExtended d q mc (selPhi D.L p)) +
          lc (sectionExtended d p mr (selPhi D.L q)) = 0 then (1 : ℂ) else -1)‖
      ≤ ∑ r ∈ sR, ∑ r' ∈ sC, K * A * B * (1 + Real.log B) ^ n / Real.sqrt A := by
        refine Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun r' _ => ?_
        refine h lr lc mr mc A B hA hAB hB _ _ (fun p hp => hrows p (Finset.mem_filter.1 hp).1)
          (fun q hq => ?_) (fun p hp p' hp' => ?_) (fun q hq q' hq' => ?_) h5
          (le_trans (by exact_mod_cast Finset.card_filter_le _ _) hr)
          (le_trans (by exact_mod_cast Finset.card_filter_le _ _) hs) u v
          (fun p hp => hu p (Finset.mem_filter.1 hp).1)
          (fun q hq => hv q (Finset.mem_filter.1 hq).1)
        · obtain ⟨h1, h2, h3, h4, h6⟩ := hcols q (Finset.mem_filter.1 hq).1
          exact ⟨h1, fun hm => h2 (Finset.mem_filter.1 hm).1, h3, h4, h6⟩
        · obtain ⟨hp1, hp2⟩ := Finset.mem_filter.1 hp
          obtain ⟨hp1', hp2'⟩ := Finset.mem_filter.1 hp'
          exact hcolR p hp1 p' hp1' (hp2.trans hp2'.symm)
        · obtain ⟨hq1, hq2⟩ := Finset.mem_filter.1 hq
          obtain ⟨hq1', hq2'⟩ := Finset.mem_filter.1 hq'
          exact hcolC q hq1 q' hq1' (hq2.trans hq2'.symm)
    _ = sR.card * sC.card * (K * A * B * (1 + Real.log B) ^ n / Real.sqrt A) := by
        rw [Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
        ring

end B0198.Moment
