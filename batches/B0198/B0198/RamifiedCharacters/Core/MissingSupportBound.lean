module

public import B0198.RamifiedCharacters.Core.MissingCellRectangle
public import B0198.RamifiedCharacters.Core.SupportOffMatchingLimit
public import B0198.RamifiedCharacters.Matching.MissingOffMatching

@[expose] public section

noncomputable section

namespace B0198.Moment

open B0198.Arithmetic B0198.Twists NumberField Filter Topology

variable {D : Datum}

open scoped Classical in
def missingConst (D : Datum) (hS : IsEnlargedSet D (enlargedSet D)) (d : LowDatum D) (k : ℕ) :
    ℝ :=
  pairDeletionConst D hS d * ((2 : ℝ) ^ (levelFields' D (k + 1)).toFinset.card) ^ 2

open scoped Classical in
theorem card_missingIndex_mul (hS : IsEnlargedSet D (enlargedSet D)) (d : LowDatum D) (k : ℕ)
    (U : Finset (PrimeIdeal D.F)) :
    (((finite_unramifiedCocycles hS d).toFinset ×ˢ
        (Finset.univ : Finset ((↥U → Residue D d.lattice 1 × ZMod 2) ×
          (Residue D d.lattice 1 × ZMod 2) × (Residue D d.lattice 1 × ZMod 2))) ×ˢ
        (Finset.univ : Finset ((↥U → (Residue D d.lattice 1 →+ ZMod 2)) ×
          (Residue D d.lattice 1 →+ ZMod 2) × (Residue D d.lattice 1 →+ ZMod 2)))).card : ℝ) *
      (missingRecordValues d k U).card * (missingRecordValues d k U).card =
      missingConst D hS d k * pairDeletionBase D d ^ U.card := by
  have h := card_pairDeletionIndex_mul hS d U
  have e : ((missingRecordValues d k U).card : ℝ) =
      (recordValues d U).card * (2 : ℝ) ^ (levelFields' D (k + 1)).toFinset.card := by
    unfold missingRecordValues
    rw [Finset.card_product, Finset.card_powerset]
    push_cast
    ring
  rw [e, missingConst]
  linear_combination ((2 : ℝ) ^ (levelFields' D (k + 1)).toFinset.card) ^ 2 * h

open scoped Classical in
theorem exists_supportMissing_le (hrect : B0198.Moment.Arith.GaloisRectangleDyadic)
    (hrow : Means.RowCharacters) (hbig : B0198.Moment.Arith.IsEnlargedAll)
    (hsec : Local.SectionFamilies) (D : Datum) (hS : IsEnlargedSet D (enlargedSet D))
    (d : LowDatum D) (k : ℕ) (I : ℝ → ℝ × ℝ) (v : Residue D d.lattice 1) :
    ∃ (n : ℕ) (E K Cc : ℝ), 0 ≤ E ∧ 0 < K ∧ 0 ≤ Cc ∧
    ∀ (X : ℕ) (Dstar : ℝ), Real.log (2 * (E + 1)) ≤ Dstar → 1 ≤ bOf X →
      ∑ᶠ U ∈ levelRegularSupports D k X,
          B0198.Sums.indicator (SmallRank' D X (supportTwist D U)) *
            ∑ zS ∈ (finite_unramifiedCocycles hS d).toFinset,
              offMissing d k X (supportTwist D U) Dstar zS I v /
                ∏ i : LargePosition D X (supportTwist D U), (annihilatorCard d i.1.1 : ℝ) ≤
        missingConst D hS d k * Cc * ((cellSet X).card : ℝ) ^ 2 *
          (K * X * (1 + Real.log X) ^ n / Real.sqrt (Real.exp (bOf X ^ 8))) *
          ∑ U ∈ (triplesAfterDeletion (levelRegularSupports_finite (D := D) k X).toFinset).image
              Prod.fst,
            pairDeletionBase D d ^ U.card * ∏ q ∈ U, (primeNorm q)⁻¹ := by
  obtain ⟨n, E, K, Cc, hE, hK, hCc, h⟩ :=
    exists_missing_cell_rectangle hrect hrow hbig hsec D hS d k I v
  refine ⟨n, E, K, Cc, hE, hK, hCc, fun X Dstar hDs hb => ?_⟩
  have hb0 : 0 < bOf X := by linarith
  have hD0 : 0 < Dstar := lt_of_lt_of_le (Real.log_pos (by linarith)) hDs
  have hP : ∀ p ∈ (levelRegularSupports_finite (D := D) k X).toFinset.biUnion id,
      primeNorm p ≤ X := by
    intro p hp
    obtain ⟨V, hV, hpV⟩ := Finset.mem_biUnion.1 hp
    exact primeNorm_le_of_mem_prod hpV
      (regularSupports_subset X ((Set.Finite.mem_toFinset _).1 hV).1)
  refine (supportMissing_le_sum_pairDeletion d hS hb0 hD0 I v).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun U _ => ?_
  refine le_trans (Finset.sum_le_sum fun w _ =>
    abs_sum_missingPairDeletion_le_cells d hb0 Dstar I v U w.1 w.2.1 w.2.2 _ hP) ?_
  refine le_trans (Finset.sum_le_sum fun w _ => Finset.sum_le_sum fun cp _ =>
    Finset.sum_le_sum fun cq _ => h X Dstar hDs hb U w.1 w.2.1 w.2.2 _ hP cp cq) ?_
  refine le_of_eq ?_
  simp only [Finset.sum_const, nsmul_eq_mul]
  have e1 : (X : ℝ) / ∏ q ∈ U, primeNorm q = X * ∏ q ∈ U, (primeNorm q)⁻¹ := by
    rw [Finset.prod_inv_distrib, div_eq_mul_inv]
  rw [e1]
  linear_combination (Cc * ((cellSet X).card : ℝ) ^ 2 *
    (K * X * (1 + Real.log X) ^ n / Real.sqrt (Real.exp (bOf X ^ 8))) *
      ∏ q ∈ U, (primeNorm q)⁻¹) * card_missingIndex_mul hS d k U

open scoped Classical in
theorem image_triplesAfterDeletion_subset (k X : ℕ) :
    (triplesAfterDeletion (levelRegularSupports_finite (D := D) k X).toFinset).image Prod.fst ⊆
      (triplesAfterDeletion (regularSupports_finite (D := D) X).toFinset).image Prod.fst := by
  intro U hU
  obtain ⟨⟨U', p, q⟩, hx, rfl⟩ := Finset.mem_image.1 hU
  obtain ⟨hp, hq, hpq, hV⟩ := (mem_triplesAfterDeletion_iff _ U' p q).1 hx
  refine Finset.mem_image.2 ⟨⟨U', p, q⟩, (mem_triplesAfterDeletion_iff _ U' p q).2
    ⟨hp, hq, hpq, ?_⟩, rfl⟩
  exact (Set.Finite.mem_toFinset _).2 ((Set.Finite.mem_toFinset _).1 hV).1

theorem bOf_le_one_add_log {X : ℕ} (hb : 0 < bOf X) : bOf X ≤ 1 + Real.log X := by
  have h := Real.add_one_le_exp (bOf X)
  rw [exp_bOf_eq hb] at h
  linarith

open scoped Classical in
theorem missingOffMatchingSums_of_rectangles (hrect : B0198.Moment.Arith.GaloisRectangleDyadic)
    (hrow : Means.RowCharacters) (hbig : B0198.Moment.Arith.IsEnlargedAll)
    (hsec : Local.SectionFamilies) : MissingOffMatchingSums := by
  intro D hS d _ k _ I _ v M
  obtain ⟨n, E, K, Cc, -, hK, hCc, h⟩ := exists_supportMissing_le hrect hrow hbig hsec D hS d k I v
  obtain ⟨c, hc, hU⟩ := exists_sum_pairDeletion_supports_le D
  have hκ0 : 0 ≤ missingConst D hS d k := by
    unfold missingConst pairDeletionConst
    positivity
  have hκ : 0 ≤ missingConst D hS d k * Cc * K := mul_nonneg (mul_nonneg hκ0 hCc) hK.le
  refine ⟨Real.log (2 * (E + 1)), 1, ?_⟩
  filter_upwards [eventually_cell_bound (missingConst D hS d k * Cc * K) (pairDeletionBase D d) c
    (regConst' D).1 (n + M) hκ (one_le_pairDeletionBase D d) hc,
    tendsto_bOf.eventually_ge_atTop 1] with X hX hb
  have hb0 : 0 < bOf X := by linarith
  have hbM : 0 < bOf X ^ M := pow_pos hb0 M
  have hX1 : (1 : ℝ) ≤ X := one_le_natCast_of_bOf hb0
  have hL0 : 0 ≤ 1 + Real.log X := by linarith [Real.log_nonneg hX1]
  have hZ : 0 < Real.sqrt (Real.exp (bOf X ^ 8)) := Real.sqrt_pos.2 (Real.exp_pos _)
  have hγ := one_le_pairDeletionBase D d
  have hsum : ∑ U ∈ (triplesAfterDeletion (levelRegularSupports_finite (D := D) k X).toFinset).image
        Prod.fst, pairDeletionBase D d ^ U.card * ∏ q ∈ U, (primeNorm q)⁻¹ ≤
      pairDeletionBase D d ^ ⌊(regConst' D).1 * bOf X⌋₊ *
        (1 + c * (1 + Real.log X)) ^ ⌊(regConst' D).1 * bOf X⌋₊ :=
    (Finset.sum_le_sum_of_subset_of_nonneg (image_triplesAfterDeletion_subset k X) fun U _ _ =>
      mul_nonneg (pow_nonneg (by linarith) _) (Finset.prod_nonneg fun q _ =>
        inv_nonneg.2 (zero_le_one.trans (one_le_primeNorm q)))).trans
      (hU X hb (pairDeletionBase D d) hγ)
  have hfac : 0 ≤ missingConst D hS d k * Cc * ((cellSet X).card : ℝ) ^ 2 *
      (K * X * (1 + Real.log X) ^ n / Real.sqrt (Real.exp (bOf X ^ 8))) :=
    mul_nonneg (mul_nonneg (mul_nonneg hκ0 hCc) (by positivity))
      (div_nonneg (mul_nonneg (mul_nonneg hK.le (by linarith)) (pow_nonneg hL0 n)) hZ.le)
  have hS0 : 0 ≤ pairDeletionBase D d ^ ⌊(regConst' D).1 * bOf X⌋₊ *
      (1 + c * (1 + Real.log X)) ^ ⌊(regConst' D).1 * bOf X⌋₊ :=
    mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg (by positivity) _)
  have hbL : bOf X ^ M ≤ (1 + Real.log X) ^ M :=
    pow_le_pow_left₀ hb0.le (bOf_le_one_add_log hb0) M
  refine (h X _ le_rfl hb).trans ((mul_le_mul_of_nonneg_left hsum hfac).trans ?_)
  rw [le_div_iff₀ hbM]
  calc missingConst D hS d k * Cc * ((cellSet X).card : ℝ) ^ 2 *
        (K * X * (1 + Real.log X) ^ n / Real.sqrt (Real.exp (bOf X ^ 8))) *
        (pairDeletionBase D d ^ ⌊(regConst' D).1 * bOf X⌋₊ *
          (1 + c * (1 + Real.log X)) ^ ⌊(regConst' D).1 * bOf X⌋₊) * bOf X ^ M
      ≤ missingConst D hS d k * Cc * ((cellSet X).card : ℝ) ^ 2 *
        (K * X * (1 + Real.log X) ^ n / Real.sqrt (Real.exp (bOf X ^ 8))) *
        (pairDeletionBase D d ^ ⌊(regConst' D).1 * bOf X⌋₊ *
          (1 + c * (1 + Real.log X)) ^ ⌊(regConst' D).1 * bOf X⌋₊) * (1 + Real.log X) ^ M :=
        mul_le_mul_of_nonneg_left hbL (mul_nonneg hfac hS0)
    _ = missingConst D hS d k * Cc * K * ((cellSet X).card : ℝ) ^ 2 *
        (1 + Real.log X) ^ (n + M) *
        (pairDeletionBase D d ^ ⌊(regConst' D).1 * bOf X⌋₊ *
          (1 + c * (1 + Real.log X)) ^ ⌊(regConst' D).1 * bOf X⌋₊) * X /
            Real.sqrt (Real.exp (bOf X ^ 8)) := by
        rw [pow_add]
        ring
    _ ≤ Real.sqrt (Real.exp (bOf X ^ 8)) * X / Real.sqrt (Real.exp (bOf X ^ 8)) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hX (by linarith)) hZ.le
    _ = 1 * X := by
        rw [one_mul]
        field_simp

end B0198.Moment
