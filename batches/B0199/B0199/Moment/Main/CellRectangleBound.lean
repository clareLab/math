module

public import B0199.Moment.Main.CellRectangles

@[expose] public section

noncomputable section

namespace B0199.Moment.Main

open B0198.Arithmetic B0198.Twists B0199.Cyclic B0199.Moment NumberField Filter Topology

variable {D : Datum}

open scoped Classical

abbrev RowBase (d : LowDatum D) (Ks : List (IntermediateField D.F D.L)) :=
  (Fin Ks.length ⊕ LowDatum D → Bool) ×
    (Gal(D.L/D.F) ⧸ (residualField D d.lattice).fixingSubgroup) ×
    (∀ i : OldIndex D, Option (crossedHomSet (extendedDualActionEnd d (oldPlace i))))

abbrev ColBase (d : LowDatum D) (Ks : List (IntermediateField D.F D.L)) :=
  (Fin Ks.length ⊕ LowDatum D → Bool) ×
    (Gal(D.L/D.F) ⧸ (residualField D d.lattice).fixingSubgroup) ×
    (∀ i : OldIndex D, Option (crossedHomSet (extendedActionEnd d (oldPlace i))))

abbrev RecordTable (d : LowDatum D) :=
  (∀ d' : LowDatum D, Residue D d'.lattice 1 → Residue D d'.lattice 1) ×
    (Residue D d.lattice 1 × ZMod D.p → Residue D d.lattice 1 × ZMod D.p)

def rowRecord (d : LowDatum D) (Ks : List (IntermediateField D.F D.L))
    (U : Finset (PrimeIdeal D.F)) (l : Residue D d.lattice 1 × ZMod D.p →+ ZMod D.p)
    (p : PrimeIdeal D.F) : RowBase d Ks × (↥U → RecordTable d) :=
  ((splitRecord Ks p, QuotientGroup.mk (selPhi D p),
    oldRecord (extendedDualActionEnd d) (sectionExtendedDual d p l)), tableRecord d U p)

def colRecord (d : LowDatum D) (Ks : List (IntermediateField D.F D.L))
    (U : Finset (PrimeIdeal D.F)) (m : Residue D d.lattice 1 × ZMod D.p)
    (q : PrimeIdeal D.F) : ColBase d Ks × (↥U → RecordTable d) :=
  ((splitRecord Ks q, QuotientGroup.mk (selPhi D q),
    oldRecord (extendedActionEnd d) (sectionExtended d q m)), tableRecord d U q)

theorem finite_recordTable (d : LowDatum D) : Finite (RecordTable d) := by
  have : ∀ d' : LowDatum D, Finite (Residue D d'.lattice 1) :=
    fun d' => residue_finite (lattice_stable d') 1
  have := finite_extendedModule d
  infer_instance

theorem finite_rowBase (hloc : Arith.LocalCocycleFiniteness) (d : LowDatum D)
    (Ks : List (IntermediateField D.F D.L)) : Finite (RowBase d Ks) := by
  have : Finite (Gal(D.L/D.F) ⧸ (residualField D d.lattice).fixingSubgroup) :=
    Subgroup.quotient_finite_of_isOpen _ (isOpen_fixingSubgroup_residualField (lattice_stable d))
  have := finite_extendedDual d
  have : ∀ i : OldIndex D, Finite (crossedHomSet (extendedDualActionEnd d (oldPlace i))) :=
    fun i => (finite_crossedHomSet hloc D (oldPlace i) (extendedDualActionEnd d (oldPlace i))
      (card_extendedDual d) fun x =>
        (isLocallyConstant_extendedDualAction d x).comp_continuous
          continuous_subtype_val).to_subtype
  infer_instance

theorem finite_colBase (hloc : Arith.LocalCocycleFiniteness) (d : LowDatum D)
    (Ks : List (IntermediateField D.F D.L)) : Finite (ColBase d Ks) := by
  have : Finite (Gal(D.L/D.F) ⧸ (residualField D d.lattice).fixingSubgroup) :=
    Subgroup.quotient_finite_of_isOpen _ (isOpen_fixingSubgroup_residualField (lattice_stable d))
  have := finite_extendedModule d
  have : ∀ i : OldIndex D, Finite (crossedHomSet (extendedActionEnd d (oldPlace i))) :=
    fun i => (finite_crossedHomSet hloc D (oldPlace i) (extendedActionEnd d (oldPlace i))
      (card_extendedModule d) fun x =>
        (isLocallyConstant_extendedAction d x).comp_continuous continuous_subtype_val).to_subtype
  infer_instance

theorem card_records {α : Type} [Finite α] (T : Type) [Finite T] (U : Finset (PrimeIdeal D.F))
    [Fintype (α × (↥U → T))] :
    ((Finset.univ : Finset (α × (↥U → T))).card : ℝ) = Nat.card α * (Nat.card T : ℝ) ^ U.card := by
  rw [Finset.card_univ, ← Nat.card_eq_fintype_card, Nat.card_prod, Nat.card_fun,
    Nat.card_eq_fintype_card (α := ↥U), Fintype.card_coe]
  push_cast
  ring

set_option linter.deprecated false in
theorem cellRectangleOfFibre : CellRectangleOfFibre := by
  intro hfib _ hbig hloc _ hsec hrow D d Ks Is C₀ w
  obtain ⟨n, E, K, hE, hK, hF⟩ := hfib D d
  have hfRB := finite_rowBase hloc d Ks
  have hfCB := finite_colBase hloc d Ks
  have hfT := finite_recordTable d
  have : Nonempty (RecordTable d) := ⟨(fun _ v => v, id)⟩
  have hM1 : (1 : ℝ) ≤ Nat.card (RecordTable d) := by exact_mod_cast Nat.card_pos
  refine ⟨n, E, K * Nat.card (RowBase d Ks) * Nat.card (ColBase d Ks),
    (Nat.card (RecordTable d) : ℝ) ^ 2, hE, by positivity, one_le_pow₀ hM1, ?_⟩
  intro H Dstar hDs hb hH1 a g zS t t' γ B c₁ c₂ hB
  have hH0 : 0 < H := by linarith
  have hX : 0 ≤ (1 + Real.log H) ^ n := pow_nonneg (by linarith [Real.log_nonneg hH1]) n
  have hN : 0 < Arith.setNorm g.support :=
    Finset.prod_pos fun x _ => zero_lt_one.trans_le (B0198.Moment.one_le_primeNorm x)
  have hZ0 : 0 < Real.exp (Real.log (Real.log H) ^ 8) := Real.exp_pos _
  have hRHS : 0 ≤ K * (Nat.card (RowBase d Ks) : ℝ) * (Nat.card (ColBase d Ks) : ℝ) *
      ((Nat.card (RecordTable d) : ℝ) ^ 2) ^ g.support.card * (H / Arith.setNorm g.support) *
      (1 + Real.log H) ^ n / Real.sqrt (Real.exp (Real.log (Real.log H) ^ 8)) :=
    div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hK
      (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) (by positivity)) (div_nonneg hH0.le hN.le)) hX)
      (Real.sqrt_nonneg _)
  by_cases hz : ∀ p ∈ B.filter (fun p => IsLargePrime H p ∧ cellIndex H p = c₁),
      ∀ q ∈ B.filter (fun q => IsLargePrime H q ∧ cellIndex H q = c₂),
        pairDeletionTerm d H Dstar Ks Is C₀ w a g zS t t' γ p q = 0
  · rw [Finset.sum_eq_zero fun p hp => Finset.sum_eq_zero fun q hq => hz p hp q hq, abs_zero]
    exact hRHS
  push Not at hz
  obtain ⟨p₀, hp₀, q₀, hq₀, hne⟩ := hz
  obtain ⟨-, hp₀L, hp₀c⟩ := Finset.mem_filter.1 hp₀
  obtain ⟨-, hq₀L, hq₀c⟩ := Finset.mem_filter.1 hq₀
  have hcond : ∀ p q, IsLargePrime H p → IsLargePrime H q →
      pairDeletionTerm d H Dstar Ks Is C₀ w a g zS t t' γ p q ≠ 0 →
        PairCondition d H Dstar Ks Is C₀ w a g zS t t' γ p q := by
    intro p q hpL hqL h
    by_contra hc
    apply h
    rw [pairDeletionTerm_eq_re d hpL hqL, pairWeight, if_neg hc, zero_mul, Complex.zero_re]
  obtain ⟨⟨hp₀U, hq₀U, hpq₀, hγ1, hγ2⟩, ⟨-, hreg₀⟩, -, -, -, hfirst₀⟩ :=
    hcond p₀ q₀ hp₀L hq₀L hne
  rw [shapeEquiv_symm_eq, shapeEquiv_symm_eq] at hfirst₀
  obtain ⟨hlt, hoff, -⟩ := hfirst₀
  obtain ⟨_, _, -, -, hfar0, σ, hσ⟩ := hoff
  simp only [extendPair_left, extendPair_right _ hpq₀, pairUpdate_apply_left,
    pairUpdate_apply_right _ hpq₀] at hσ
  have hW : ∃ k : Gal(D.L/D.F), γ.1 * dualLift d t.2.2 t'.2.2 (extendedAction d k (t.2.1, 1)) +
      γ.2 * (cyclotomicModP D k * dualLift d t.2.1 t'.2.1 (extendedAction d k⁻¹ (t.2.2, 1))) ≠ 0 :=
    ⟨σ, by rw [← mul_assoc]; exact hσ⟩
  have hllp : logLevel H p₀ = Real.log (Real.log (Real.exp (Real.log (Real.log H) ^ 8) *
      (1 + Real.exp (-Real.log (Real.log H) ^ 2)) ^ c₁)) := by
    rw [logLevel_of_large hp₀L, hp₀c]
  have hllq : logLevel H q₀ = Real.log (Real.log (Real.exp (Real.log (Real.log H) ^ 8) *
      (1 + Real.exp (-Real.log (Real.log H) ^ 2)) ^ c₂)) := by
    rw [logLevel_of_large hq₀L, hq₀c]
  have hfarC : Real.log (2 * (E + 1)) ≤
      Real.log (Real.log (Real.exp (Real.log (Real.log H) ^ 8) *
        (1 + Real.exp (-Real.log (Real.log H) ^ 2)) ^ c₂)) -
      Real.log (Real.log (Real.exp (Real.log (Real.log H) ^ 8) *
        (1 + Real.exp (-Real.log (Real.log H) ^ 2)) ^ c₁)) := by
    unfold IsFarP at hfar0
    rw [hllp, hllq] at hfar0 hlt
    rw [abs_sub_comm, abs_of_pos (sub_pos.2 hlt)] at hfar0
    linarith
  have hcc : c₁ ≠ c₂ := by
    intro e
    rw [hllp, hllq, e] at hlt
    exact lt_irrefl _ hlt
  have hAB := cellStart_mul_le_of_regularSet hp₀U hq₀U hpq₀ hp₀L hq₀L
    (by rw [← support_pairUpdate hγ1 hγ2]; exact hreg₀)
  rw [hp₀c, hq₀c] at hAB
  have hc₁ : 0 ≤ c₁ := hp₀c ▸ cellIndex_nonneg_of_large hp₀L
  have hZA : Real.exp (Real.log (Real.log H) ^ 8) ≤ Real.exp (Real.log (Real.log H) ^ 8) *
      (1 + Real.exp (-Real.log (Real.log H) ^ 2)) ^ c₁ :=
    le_mul_of_one_le_right hZ0.le (one_le_zpow₀ (by
      linarith [Real.exp_pos (-Real.log (Real.log H) ^ 2)]) hc₁)
  have hBpos : 0 ≤ Real.exp (Real.log (Real.log H) ^ 8) *
      (1 + Real.exp (-Real.log (Real.log H) ^ 2)) ^ c₂ :=
    mul_nonneg hZ0.le (zpow_nonneg (by positivity) _)
  have hne0 : ∀ p ∈ B.filter (fun p => IsLargePrime H p ∧ cellIndex H p = c₁),
      ∀ q ∈ B.filter (fun q => IsLargePrime H q ∧ cellIndex H q = c₂),
      pairDeletionTerm d H Dstar Ks Is C₀ w a g zS t t' γ p q ≠ 0 →
        IsPairRow d a g.support t.2.1 t'.2.1 p ∧ IsPairRow d a g.support t.2.2 t'.2.2 q := by
    intro p hp q hq h
    obtain ⟨-, hpL, -⟩ := Finset.mem_filter.1 hp
    obtain ⟨-, hqL, -⟩ := Finset.mem_filter.1 hq
    exact isPairRow_of_pairCondition d hpL hqL (hcond p q hpL hqL h)
  set R := (B.filter (fun p => IsLargePrime H p ∧ cellIndex H p = c₁)).filter
    (fun p => IsPairRow d a g.support t.2.1 t'.2.1 p) with hRdef
  set Q := (B.filter (fun q => IsLargePrime H q ∧ cellIndex H q = c₂)).filter
    (fun q => IsPairRow d a g.support t.2.2 t'.2.2 q) with hQdef
  have hsum : ∑ p ∈ B.filter (fun p => IsLargePrime H p ∧ cellIndex H p = c₁),
      ∑ q ∈ B.filter (fun q => IsLargePrime H q ∧ cellIndex H q = c₂),
        pairDeletionTerm d H Dstar Ks Is C₀ w a g zS t t' γ p q =
      ∑ p ∈ R, ∑ q ∈ Q, pairDeletionTerm d H Dstar Ks Is C₀ w a g zS t t' γ p q :=
    calc ∑ p ∈ B.filter (fun p => IsLargePrime H p ∧ cellIndex H p = c₁),
          ∑ q ∈ B.filter (fun q => IsLargePrime H q ∧ cellIndex H q = c₂),
            pairDeletionTerm d H Dstar Ks Is C₀ w a g zS t t' γ p q
        = ∑ p ∈ R, ∑ q ∈ B.filter (fun q => IsLargePrime H q ∧ cellIndex H q = c₂),
            pairDeletionTerm d H Dstar Ks Is C₀ w a g zS t t' γ p q :=
          (Finset.sum_filter_of_ne fun p hp hpne => by
            obtain ⟨q, hq, hqne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpne
            exact (hne0 p hp q hq hqne).1).symm
      _ = ∑ p ∈ R, ∑ q ∈ Q, pairDeletionTerm d H Dstar Ks Is C₀ w a g zS t t' γ p q :=
          Finset.sum_congr rfl fun p hp => (Finset.sum_filter_of_ne fun q hq hqne =>
            (hne0 p (Finset.mem_filter.1 hp).1 q hq hqne).2).symm
  have hRf : ∀ p ∈ R, p ∈ B ∧ IsLargePrime H p ∧ cellIndex H p = c₁ ∧
      IsPairRow d a g.support t.2.1 t'.2.1 p := fun p hp => by
    obtain ⟨hp1, hp2⟩ := Finset.mem_filter.1 hp
    obtain ⟨hp3, hp4, hp5⟩ := Finset.mem_filter.1 hp1
    exact ⟨hp3, hp4, hp5, hp2⟩
  have hQf : ∀ q ∈ Q, q ∈ B ∧ IsLargePrime H q ∧ cellIndex H q = c₂ ∧
      IsPairRow d a g.support t.2.2 t'.2.2 q := fun q hq => by
    obtain ⟨hq1, hq2⟩ := Finset.mem_filter.1 hq
    obtain ⟨hq3, hq4, hq5⟩ := Finset.mem_filter.1 hq1
    exact ⟨hq3, hq4, hq5, hq2⟩
  have hRQ : ∀ p ∈ R, ∀ q ∈ Q, p ≠ q := fun p hp q hq e =>
    hcc ((hRf p hp).2.2.1.symm.trans (by rw [e]; exact (hQf q hq).2.2.1))
  have hterm : ∑ p ∈ R, ∑ q ∈ Q, pairDeletionTerm d H Dstar Ks Is C₀ w a g zS t t' γ p q =
      (∑ p ∈ R, ∑ q ∈ Q, pairWeight d H Dstar Ks Is C₀ w a g zS t t' γ p q *
        (rowWeight d g zS t.1 t'.1 p γ.1 t.2.1 t'.2.1 *
          rowWeight d g zS t.1 t'.1 q γ.2 t.2.2 t'.2.2 *
          (ZMod.stdAddChar (rowValue d γ (dualLift d t.2.1 t'.2.1) (dualLift d t.2.2 t'.2.2)
            (t.2.1, 1) (t.2.2, 1) p (selPhi D q)) : ℂ))).re := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Complex.re_sum]
    exact Finset.sum_congr rfl fun q hq => pairDeletionTerm_eq_re d (hRf p hp).2.1 (hQf q hq).2.1
  rw [hsum, hterm]
  refine (Complex.abs_re_le_norm _).trans ?_
  have hfixR : ∀ p ∈ R, extendedDualAction d (selPhi D p) (dualLift d t.2.1 t'.2.1) =
      dualLift d t.2.1 t'.2.1 ∧ extendedAction d (selPhi D p) (t.2.1, 1) = (t.2.1, 1) :=
    fun p hp => fixes_of_isPairRow hbig d (hRf p hp).2.2.2
  have hfixQ : ∀ q ∈ Q, extendedDualAction d (selPhi D q) (dualLift d t.2.2 t'.2.2) =
      dualLift d t.2.2 t'.2.2 ∧ extendedAction d (selPhi D q) (t.2.2, 1) = (t.2.2, 1) :=
    fun q hq => fixes_of_isPairRow hbig d (hQf q hq).2.2.2
  let : Fintype (RowBase d Ks × (↥g.support → RecordTable d)) := Fintype.ofFinite _
  let : Fintype (ColBase d Ks × (↥g.support → RecordTable d)) := Fintype.ofFinite _
  have hJ : ∀ p ∈ R, ∀ p' ∈ R, ∀ q ∈ Q, ∀ q' ∈ Q,
      rowRecord d Ks g.support (dualLift d t.2.1 t'.2.1) p =
        rowRecord d Ks g.support (dualLift d t.2.1 t'.2.1) p' →
      colRecord d Ks g.support (t.2.2, 1) q = colRecord d Ks g.support (t.2.2, 1) q' →
      pairWeight d H Dstar Ks Is C₀ w a g zS t t' γ p q =
        pairWeight d H Dstar Ks Is C₀ w a g zS t t' γ p' q' := by
    intro p hp p' hp' q hq q' hq' er ec
    have es : splitRecord Ks p = splitRecord Ks p' := congrArg (fun r => r.1.1) er
    have eo : oldRecord (extendedDualActionEnd d)
        (sectionExtendedDual d p (dualLift d t.2.1 t'.2.1)) =
      oldRecord (extendedDualActionEnd d) (sectionExtendedDual d p' (dualLift d t.2.1 t'.2.1)) :=
      congrArg (fun r => r.1.2.2) er
    have et : tableRecord d g.support p = tableRecord d g.support p' := congrArg (fun r => r.2) er
    have es' : splitRecord Ks q = splitRecord Ks q' := congrArg (fun r => r.1.1) ec
    have eo' : oldRecord (extendedActionEnd d) (sectionExtended d q (t.2.2, 1)) =
        oldRecord (extendedActionEnd d) (sectionExtended d q' (t.2.2, 1)) :=
      congrArg (fun r => r.1.2.2) ec
    have et' : tableRecord d g.support q = tableRecord d g.support q' := congrArg (fun r => r.2) ec
    obtain ⟨-, hpL, hpc, hpr⟩ := hRf p hp
    obtain ⟨-, hp'L, hp'c, hp'r⟩ := hRf p' hp'
    obtain ⟨-, hqL, hqc, hqr⟩ := hQf q hq
    obtain ⟨-, hq'L, hq'c, hq'r⟩ := hQf q' hq'
    have hiff : PairCondition d H Dstar Ks Is C₀ w a g zS t t' γ p q ↔
        PairCondition d H Dstar Ks Is C₀ w a g zS t t' γ p' q' :=
      ⟨fun h => pairCondition_transport d hpL hqL hp'L hq'L (hp'c.trans hpc.symm)
          (hq'c.trans hqc.symm) (hRQ p' hp' q' hq') hp'r hq'r es.symm es'.symm et.symm
          et'.symm h,
        fun h => pairCondition_transport d hp'L hq'L hpL hqL (hpc.trans hp'c.symm)
          (hqc.trans hq'c.symm) (hRQ p hp q hq) hpr hqr es es' et et' h⟩
    have hΩ := pairOffset_congr hsec hrow d hpr.2.1 hp'r.2.1 hqr.2.1 hq'r.2.1 (hRQ p hp q hq)
      (hRQ p hp q' hq') (hRQ p' hp' q hq) (hRQ p' hp' q' hq') (hfixR p hp).1 (hfixR p' hp').1
      (hfixQ q hq).2 (hfixQ q' hq').2 eo eo'
    unfold pairWeight
    by_cases hc : PairCondition d H Dstar Ks Is C₀ w a g zS t t' γ p q
    · rw [if_pos hc, if_pos (hiff.1 hc), hΩ]
    · rw [if_neg hc, if_neg (fun h => hc (hiff.2 h))]
  have hJ1 : ∀ p ∈ R, ∀ q ∈ Q, ‖pairWeight d H Dstar Ks Is C₀ w a g zS t t' γ p q‖ ≤ 1 := by
    intro p _ q _
    unfold pairWeight
    split_ifs
    · have hP : (1 : ℝ) ≤ ∏ x ∈ g.support.filter (fun x => IsLargePrime H x),
          (kernelCard d x : ℝ) := Finset.one_le_prod₀ fun x _ => one_le_kernelCard d x
      rw [norm_div, norm_stdAddChar, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (zero_lt_one.trans_le hP)]
      exact (div_le_one (zero_lt_one.trans_le hP)).2 hP
    · rw [norm_zero]
      exact zero_le_one
  have hfibre : ∀ r r', ‖∑ p ∈ R with rowRecord d Ks g.support (dualLift d t.2.1 t'.2.1) p = r,
      ∑ q ∈ Q with colRecord d Ks g.support (t.2.2, 1) q = r',
        rowWeight d g zS t.1 t'.1 p γ.1 t.2.1 t'.2.1 *
          rowWeight d g zS t.1 t'.1 q γ.2 t.2.2 t'.2.2 *
          (ZMod.stdAddChar (rowValue d γ (dualLift d t.2.1 t'.2.1) (dualLift d t.2.2 t'.2.2)
            (t.2.1, 1) (t.2.2, 1) p (selPhi D q)) : ℂ)‖ ≤
        K * (Real.exp (Real.log (Real.log H) ^ 8) *
            (1 + Real.exp (-Real.log (Real.log H) ^ 2)) ^ c₁) *
          (Real.exp (Real.log (Real.log H) ^ 8) *
            (1 + Real.exp (-Real.log (Real.log H) ^ 2)) ^ c₂) * (1 + Real.log H) ^ n /
          Real.sqrt (Real.exp (Real.log (Real.log H) ^ 8) *
            (1 + Real.exp (-Real.log (Real.log H) ^ 2)) ^ c₁) := by
    intro r r'
    refine hF H hb (dualLift d t.2.1 t'.2.1) (dualLift d t.2.2 t'.2.2) (t.2.1, 1) (t.2.2, 1)
      γ.1 γ.2 _ _ c₁ c₂ (fun p => rowWeight d g zS t.1 t'.1 p γ.1 t.2.1 t'.2.1)
      (fun q => rowWeight d g zS t.1 t'.1 q γ.2 t.2.2 t'.2.2) hfarC (fun p hp => ?_)
      (fun q hq => ?_) (fun q hq q' hq' x hx => ?_) hW (fun p => norm_rowWeight_le ..)
      (fun q => norm_rowWeight_le ..)
    · obtain ⟨hpR, -⟩ := Finset.mem_filter.1 hp
      obtain ⟨-, hpL, hpc, hpr⟩ := hRf p hpR
      exact ⟨hpr.2.1.1, hpr.2.1.2, hpL, hpc, (hfixR p hpR).1, (hfixR p hpR).2⟩
    · obtain ⟨hqQ, -⟩ := Finset.mem_filter.1 hq
      obtain ⟨hqB, hqL, hqc, hqr⟩ := hQf q hqQ
      exact ⟨hqr.2.1.1, hqr.2.1.2, hqL, hqc, hB q hqB, (hfixQ q hqQ).1, (hfixQ q hqQ).2⟩
    · have e1 := (Finset.mem_filter.1 hq).2
      have e2 := (Finset.mem_filter.1 hq').2
      have ecl : (QuotientGroup.mk (selPhi D q) :
          Gal(D.L/D.F) ⧸ (residualField D d.lattice).fixingSubgroup) =
          QuotientGroup.mk (selPhi D q') := congrArg (fun r => r.1.2.1) (e1.trans e2.symm)
      have hmem := QuotientGroup.eq.1 ecl
      have h1 := (IntermediateField.mem_fixingSubgroup_iff _ _).1 hmem x hx
      rw [AlgEquiv.mul_apply] at h1
      calc selPhi D q x = selPhi D q ((selPhi D q)⁻¹ (selPhi D q' x)) := by rw [h1]
        _ = selPhi D q' x := by rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]
  have hmain := B0198.Moment.norm_sum_le_of_records R Q Finset.univ Finset.univ
    (rowRecord d Ks g.support (dualLift d t.2.1 t'.2.1)) (colRecord d Ks g.support (t.2.2, 1))
    (fun _ _ => Finset.mem_univ _) (fun _ _ => Finset.mem_univ _) _ _ hJ hJ1 _ hfibre
  refine hmain.trans ?_
  rw [card_records (RecordTable d) g.support, card_records (RecordTable d) g.support]
  have hfin := total_bound (C := (Nat.card (RowBase d Ks) : ℝ) *
      (Nat.card (RecordTable d) : ℝ) ^ g.support.card *
      ((Nat.card (ColBase d Ks) : ℝ) * (Nat.card (RecordTable d) : ℝ) ^ g.support.card))
    hK (by positivity) hZ0 hZA hBpos hX hN hAB
  refine hfin.trans (le_of_eq ?_)
  ring

end B0199.Moment.Main
