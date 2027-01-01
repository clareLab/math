module

public import B0198.RamifiedCharacters.Core.CellRectangleBound
public import B0198.RamifiedCharacters.Core.CellSums

@[expose] public section

noncomputable section

namespace B0198.Moment

open B0198.Arithmetic B0198.Twists NumberField

open scoped Classical in
theorem primeNorm_le_of_mem_prod {F : Type} [Field F] [NumberField F]
    {V : Finset (PrimeIdeal F)} {x : PrimeIdeal F} {Y : ℝ} (hx : x ∈ V)
    (h : ∏ q ∈ V, primeNorm q ≤ Y) : primeNorm x ≤ Y := by
  rw [← Finset.mul_prod_erase V _ hx] at h
  refine le_trans ?_ h
  exact le_mul_of_one_le_right (zero_lt_one.trans_le (one_le_primeNorm x)).le
    (Finset.one_le_prod₀ fun q _ => one_le_primeNorm q)

variable {D : Datum}

open scoped Classical in
def pairDeletionConst (D : Datum) (hS : IsEnlargedSet D (enlargedSet D)) (d : LowDatum D) : ℝ :=
  (finite_unramifiedCocycles hS d).toFinset.card *
    (Fintype.card (Residue D d.lattice 1 × ZMod 2) : ℝ) ^ 2 *
    (Fintype.card (Residue D d.lattice 1 →+ ZMod 2) : ℝ) ^ 2 *
    ((2 : ℝ) ^ (referenceFields' D).toFinset.card * 2 ^ Fintype.card (LowDatum D)) ^ 2

open scoped Classical in
def pairDeletionBase (D : Datum) (d : LowDatum D) : ℝ :=
  (Fintype.card (Residue D d.lattice 1 × ZMod 2) : ℝ) *
    Fintype.card (Residue D d.lattice 1 →+ ZMod 2) *
    (Fintype.card ((∀ d' : LowDatum D, Residue D d'.lattice 1 → Residue D d'.lattice 1) ×
      (Residue D d.lattice 1 × ZMod 2)) : ℝ) ^ 2

open scoped Classical in
theorem one_le_pairDeletionBase (D : Datum) (d : LowDatum D) : 1 ≤ pairDeletionBase D d := by
  unfold pairDeletionBase
  have h1 : (1 : ℝ) ≤ Fintype.card (Residue D d.lattice 1 × ZMod 2) := by
    exact_mod_cast Fintype.card_pos
  have h2 : (1 : ℝ) ≤ Fintype.card (Residue D d.lattice 1 →+ ZMod 2) := by
    exact_mod_cast Fintype.card_pos
  have h3 : (1 : ℝ) ≤ Fintype.card ((∀ d' : LowDatum D,
      Residue D d'.lattice 1 → Residue D d'.lattice 1) × (Residue D d.lattice 1 × ZMod 2)) := by
    exact_mod_cast Fintype.card_pos
  have h3' : (1 : ℝ) ≤ (Fintype.card ((∀ d' : LowDatum D,
      Residue D d'.lattice 1 → Residue D d'.lattice 1) ×
        (Residue D d.lattice 1 × ZMod 2)) : ℝ) ^ 2 :=
    one_le_pow₀ h3
  calc (1 : ℝ) = 1 * 1 * 1 := by ring
    _ ≤ _ := mul_le_mul (mul_le_mul h1 h2 zero_le_one (by linarith)) h3' zero_le_one
        (by positivity)

open scoped Classical in
theorem card_pairDeletionIndex_mul (hS : IsEnlargedSet D (enlargedSet D)) (d : LowDatum D)
    (U : Finset (PrimeIdeal D.F)) :
    (((finite_unramifiedCocycles hS d).toFinset ×ˢ
        (Finset.univ : Finset ((↥U → Residue D d.lattice 1 × ZMod 2) ×
          (Residue D d.lattice 1 × ZMod 2) × (Residue D d.lattice 1 × ZMod 2))) ×ˢ
        (Finset.univ : Finset ((↥U → (Residue D d.lattice 1 →+ ZMod 2)) ×
          (Residue D d.lattice 1 →+ ZMod 2) × (Residue D d.lattice 1 →+ ZMod 2)))).card : ℝ) *
      (recordValues d U).card * (recordValues d U).card =
      pairDeletionConst D hS d * pairDeletionBase D d ^ U.card := by
  unfold pairDeletionConst pairDeletionBase recordValues
  simp only [Finset.card_product, Finset.card_univ, Fintype.card_prod, Fintype.card_fun,
    Fintype.card_coe, Finset.card_powerset]
  push_cast
  ring

open scoped Classical in
theorem exists_supportOffMatching_le (hrect : B0198.Moment.Arith.GaloisRectangleDyadic)
    (hrow : Means.RowCharacters) (hbig : B0198.Moment.Arith.IsEnlargedAll)
    (hsec : Local.SectionFamilies) (D : Datum) (hS : IsEnlargedSet D (enlargedSet D))
    (d : LowDatum D) :
    ∃ (n : ℕ) (E K Cc : ℝ), 0 ≤ E ∧ 0 < K ∧ 0 ≤ Cc ∧
    ∀ (X : ℕ) (Dstar : ℝ), Real.log (2 * (E + 1)) ≤ Dstar → 1 ≤ bOf X →
      ∑ᶠ U ∈ regularSupports D X,
          B0198.Sums.indicator (SmallRank' D X (supportTwist D U)) *
            ∑ zS ∈ (finite_unramifiedCocycles hS d).toFinset,
              offMatching d X (supportTwist D U) Dstar zS /
                ∏ i : LargePosition D X (supportTwist D U), (annihilatorCard d i.1.1 : ℝ) ≤
        pairDeletionConst D hS d * Cc * ((cellSet X).card : ℝ) ^ 2 *
          (K * X * (1 + Real.log X) ^ n / Real.sqrt (Real.exp (bOf X ^ 8))) *
          ∑ U ∈ (triplesAfterDeletion (regularSupports_finite (D := D) X).toFinset).image Prod.fst,
            pairDeletionBase D d ^ U.card * ∏ q ∈ U, (primeNorm q)⁻¹ := by
  obtain ⟨n, E, K, Cc, hE, hK, hCc, h⟩ := exists_cell_rectangle hrect hrow hbig hsec D hS d
  refine ⟨n, E, K, Cc, hE, hK, hCc, fun X Dstar hDs hb => ?_⟩
  have hb0 : 0 < bOf X := by linarith
  have hD0 : 0 < Dstar := lt_of_lt_of_le (Real.log_pos (by linarith)) hDs
  have hP : ∀ p ∈ (regularSupports_finite (D := D) X).toFinset.biUnion id,
      primeNorm p ≤ X := by
    intro p hp
    obtain ⟨V, hV, hpV⟩ := Finset.mem_biUnion.1 hp
    exact primeNorm_le_of_mem_prod hpV
      (regularSupports_subset X ((Set.Finite.mem_toFinset _).1 hV))
  refine (supportOffMatching_le_sum_pairDeletion d hS hb0 hD0).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun U _ => ?_
  refine le_trans (Finset.sum_le_sum fun w _ =>
    abs_sum_pairDeletion_le_cells d hb0 Dstar U w.1 w.2.1 w.2.2 _ hP) ?_
  refine le_trans (Finset.sum_le_sum fun w _ => Finset.sum_le_sum fun cp _ =>
    Finset.sum_le_sum fun cq _ => h X Dstar hDs hb U w.1 w.2.1 w.2.2 _ hP cp cq) ?_
  refine le_of_eq ?_
  simp only [Finset.sum_const, nsmul_eq_mul]
  have e1 : (X : ℝ) / ∏ q ∈ U, primeNorm q = X * ∏ q ∈ U, (primeNorm q)⁻¹ := by
    rw [Finset.prod_inv_distrib, div_eq_mul_inv]
  rw [e1]
  linear_combination (Cc * ((cellSet X).card : ℝ) ^ 2 *
    (K * X * (1 + Real.log X) ^ n / Real.sqrt (Real.exp (bOf X ^ 8))) *
      ∏ q ∈ U, (primeNorm q)⁻¹) * card_pairDeletionIndex_mul hS d U

open scoped Classical in
theorem exists_sum_pairDeletion_supports_le (D : Datum) :
    ∃ c : ℝ, 0 < c ∧ ∀ X : ℕ, 1 ≤ bOf X → ∀ γ : ℝ, 1 ≤ γ →
      ∑ U ∈ (triplesAfterDeletion (regularSupports_finite (D := D) X).toFinset).image Prod.fst,
          γ ^ U.card * ∏ q ∈ U, (primeNorm q)⁻¹ ≤
        γ ^ ⌊(regConst' D).1 * bOf X⌋₊ *
          (1 + c * (1 + Real.log X)) ^ ⌊(regConst' D).1 * bOf X⌋₊ := by
  obtain ⟨c, hc, h⟩ := exists_sum_subsets_inv_le (F := D.F)
  refine ⟨c, hc, fun X hb γ hγ => ?_⟩
  have hX1 : (1 : ℝ) ≤ X := one_le_natCast_of_bOf (by linarith)
  have hsub : ∀ U ∈
      (triplesAfterDeletion (regularSupports_finite (D := D) X).toFinset).image Prod.fst,
      U ∈ (primesUpTo D.F X).powerset.filter fun U => U.card ≤ ⌊(regConst' D).1 * bOf X⌋₊ := by
    intro U hU
    obtain ⟨⟨U', p, q⟩, hx, rfl⟩ := Finset.mem_image.1 hU
    obtain ⟨hp, hq, hpq, hV⟩ := (mem_triplesAfterDeletion_iff _ U' p q).1 hx
    have hV' := (Set.Finite.mem_toFinset _).1 hV
    have hprod := regularSupports_subset X hV'
    obtain ⟨-, ξ, hreg⟩ := hV'
    obtain ⟨h1, -⟩ := hreg
    rw [Set.ncard_coe_finset, Finset.card_insert_of_notMem (fun h' =>
      (Finset.mem_insert.1 h').elim hpq hp), Finset.card_insert_of_notMem hq] at h1
    refine Finset.mem_filter.2 ⟨Finset.mem_powerset.2 fun x hx => ?_, Nat.le_floor ?_⟩
    · exact (mem_primesUpTo (by linarith)).2
        (primeNorm_le_of_mem_prod (mem_insert_insert_of_mem hx) hprod)
    · push_cast at h1
      change ((U'.card : ℕ) : ℝ) ≤ (regConst' D).1 * Real.log (Real.log X)
      linarith
  calc ∑ U ∈ (triplesAfterDeletion (regularSupports_finite (D := D) X).toFinset).image Prod.fst,
        γ ^ U.card * ∏ q ∈ U, (primeNorm q)⁻¹
      ≤ ∑ U ∈ (triplesAfterDeletion (regularSupports_finite (D := D) X).toFinset).image Prod.fst,
        γ ^ ⌊(regConst' D).1 * bOf X⌋₊ * ∏ q ∈ U, (primeNorm q)⁻¹ :=
        Finset.sum_le_sum fun U hU => mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ hγ (Finset.mem_filter.1 (hsub U hU)).2)
          (Finset.prod_nonneg fun q _ => inv_nonneg.2 (zero_le_one.trans (one_le_primeNorm q)))
    _ = γ ^ ⌊(regConst' D).1 * bOf X⌋₊ *
        ∑ U ∈ (triplesAfterDeletion (regularSupports_finite (D := D) X).toFinset).image Prod.fst,
          ∏ q ∈ U, (primeNorm q)⁻¹ := (Finset.mul_sum _ _ _).symm
    _ ≤ γ ^ ⌊(regConst' D).1 * bOf X⌋₊ *
        ∑ U ∈ (primesUpTo D.F X).powerset with U.card ≤ ⌊(regConst' D).1 * bOf X⌋₊,
          ∏ q ∈ U, (primeNorm q)⁻¹ :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsub fun U _ _ =>
          Finset.prod_nonneg fun q _ => inv_nonneg.2 (zero_le_one.trans (one_le_primeNorm q)))
          (pow_nonneg (by linarith) _)
    _ ≤ _ := mul_le_mul_of_nonneg_left (h X hX1 _) (pow_nonneg (by linarith) _)

end B0198.Moment
