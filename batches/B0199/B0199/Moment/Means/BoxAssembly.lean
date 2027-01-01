module

public import B0199.Moment.Cube.LabelConditions
public import B0199.Moment.Means.ExpansionSum
public import B0199.Moment.Means.BadCount

@[expose] public section

noncomputable section

namespace B0199.Moment.Means

open B0198.Arithmetic B0198.Twists B0199.Cyclic B0199.Moment B0199.Moment.Cube B0198.Sums
open NumberField B0199.Moment.Algebra Filter Topology

variable {D : Datum} {d : LowDatum D} {m : ℕ}

theorem ite_of_true {α : Type} {c : Prop} [Decidable c] (h : c) (a b : α) :
    (if c then a else b) = a :=
  ite_eq_left_of_eq_true a b (eq_true h)

theorem ite_of_false {α : Type} {c : Prop} [Decidable c] (h : ¬ c) (a b : α) :
    (if c then a else b) = b :=
  ite_eq_right_of_eq_false a b (eq_false h)

def badFactor (D : Datum) (m R : ℕ) (H : ℝ) : ℝ :=
  (|(regConst D).1| * Real.log (Real.log H)) ^ Fintype.card (Position m) *
    Fintype.card (Position m → ZMod D.p) * R

def paddedCard (fr : Shape D d m) : ℝ :=
  ((Fintype.card (Points fr.prefixAxes) * Fintype.card fr.axisA.carrier *
    Fintype.card fr.axisB.carrier : ℕ) : ℝ)

open scoped Classical in
theorem boxDecomposition_of_universes (htame : Local.TameGeneratorP)
    (hES : Arith.EnlargedSetSpec)
    (hsec : ∀ (D : Datum) (d : LowDatum D), IsSectionData d (sectionData d))
    (hfacts : StrictLabelFactsP) (hPT : PowerTruncation) (hCF : Arith.CharacterFibres)
    (hm : 3 ≤ m) (R : ℕ) (H : ℝ) (hH : 1 < H) (hb : 0 ≤ Real.log (Real.log H)) (C₀ Cc : ℝ)
    (F₀ : B0198.Cohomology.RelativeGroup (localL D.F D.L) →+ B0198.Cohomology.Circle)
    (c : ZMod D.p) (J : Finset (Triple D d m))
    (hJ : ∀ j ∈ J, j.1.H = H ∧ j.1.R = R ∧
      (j.1.inactive.card : ℝ) ≤ C₀ * (1 + Real.log (Real.log H)))
    (hgood : ∑ᶠ i ∈ liftSet d R (m - 1) H ∩ {i | i.1.1 ∈ Good D m H},
        toComplex (c.val • phaseValueP d i.1.1 m F₀ i.2.1) =
      ∑ j ∈ J, ∑ t ∈ candTuples j.1, if GoodLift R H j t then phaseAt j.1 F₀ c j.2.2 t else 0)
    (T : (j : Triple D d m) → Finset (j.1.StrictLabel (m - 1))) (n : Triple D d m → ℕ)
    (hT : ∀ j, (T j).card ≤ D.p ^ n j)
    (hTmem : ∀ j t, BaseFixed j.1 j.2.1 j.2.2 t → ∀ ℓ', LiftRealised j.1 j.2.2 t ℓ' → ℓ' ∈ T j)
    (hsize : ∑ j ∈ J, (∑ f : Fin (n j + 1) → Option (T j), |expansionWeight D.p f|) *
      paddedCard j.1 ≤ sc D H * Real.exp (Cc * (1 + Real.log (Real.log H)) ^ 3)) :
    BoxDecomposition d R m F₀ c C₀ Cc (badFactor D m R H *
      ({χ | χ ∈ charSample D.p D.L (enlargedSet D) H ∧ χ ∉ Good D m H}.ncard : ℝ) / sc D H) H := by
  have hsc := sc_pos (D := D) H hH
  refine ⟨(j : J) × (Fin (n j.1 + 1) → Option (T j.1)), inferInstance, fun x => x.1.1.1,
    fun x => expandedSpec x.1.1.1 x.1.1.2.1 x.1.1.2.2 x.2,
    fun x => (expansionWeight D.p x.2 : ℂ), fun x => ⟨(hJ _ x.1.2).1, (hJ _ x.1.2).2.2⟩, ?_, ?_⟩
  · rw [Fintype.sum_sigma]
    refine le_trans (le_of_eq ?_) hsize
    rw [← Finset.sum_coe_sort J]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [Complex.norm_real, Real.norm_eq_abs]
    rfl
  · have hexp : ∑ x : (j : J) × (Fin (n j.1 + 1) → Option (T j.1)),
        (expansionWeight D.p x.2 : ℂ) * ∑ a, ∑ b, ∑ e,
          specifiedPhase x.1.1.1 (expandedSpec x.1.1.1 x.1.1.2.1 x.1.1.2.2 x.2) F₀ c a b e =
        ∑ j ∈ J, ∑ t ∈ candTuples j.1, if BaseFixed j.1 j.2.1 j.2.2 t ∧
          HasLift D d.lattice 2 (m - 1) (j.1.twistAt t) (j.1.labelledRep t 2 j.2.2) then
            phaseAt j.1 F₀ c j.2.2 t else 0 := by
      rw [Fintype.sum_sigma, ← Finset.sum_coe_sort J]
      refine Finset.sum_congr rfl fun j _ => ?_
      exact expansion_sum hPT hfacts hm j.1.1 j.1.2.1 j.1.2.2 (n j.1) (T j.1) (hT j.1)
        (hTmem j.1) F₀ c
    rw [hgood, hexp, ← Finset.sum_sub_distrib]
    have hterm : ∀ j ∈ J, ∀ t, ‖(if GoodLift R H j t then phaseAt j.1 F₀ c j.2.2 t else 0) -
        (if BaseFixed j.1 j.2.1 j.2.2 t ∧
          HasLift D d.lattice 2 (m - 1) (j.1.twistAt t) (j.1.labelledRep t 2 j.2.2) then
            phaseAt j.1 F₀ c j.2.2 t else 0)‖ ≤
        if BaseFixed j.1 j.2.1 j.2.2 t ∧ j.1.twistAt t ∉ Good D m H then 1 else 0 := by
      intro j hj t
      obtain ⟨hH', hR', -⟩ := hJ j hj
      by_cases hB : BaseFixed j.1 j.2.1 j.2.2 t
      · by_cases hL : HasLift D d.lattice 2 (m - 1) (j.1.twistAt t) (j.1.labelledRep t 2 j.2.2)
        · by_cases hG : j.1.twistAt t ∈ Good D m H
          · rw [ite_of_true ⟨hH', hR', hB, hL, hG⟩, ite_of_true ⟨hB, hL⟩, sub_self, norm_zero]
            split_ifs <;> norm_num
          · rw [ite_of_false fun h => hG h.2.2.2.2, ite_of_true ⟨hB, hL⟩,
              ite_of_true ⟨hB, hG⟩, zero_sub, norm_neg]
            exact (norm_toComplex _).le
        · rw [ite_of_false fun h => hL h.2.2.2.1, ite_of_false fun h => hL h.2, sub_self,
            norm_zero]
          split_ifs <;> norm_num
      · rw [ite_of_false fun h => hB h.2.2.1, ite_of_false fun h => hB h.1, sub_self, norm_zero]
        split_ifs <;> norm_num
    have hbound := bad_count_le htame hES hsec hfacts.1 hCF H R J
      (fun j hj => ⟨(hJ j hj).1, (hJ j hj).2.1⟩) hb (m := m)
    rw [div_mul_cancel₀ _ hsc.ne']
    refine (norm_sum_le _ _).trans ?_
    refine le_trans ?_ hbound
    rw [Finset.card_sigma]
    push_cast
    refine Finset.sum_le_sum fun j hj => ?_
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum fun t _ => hterm j hj t).trans ?_
    rw [Finset.sum_boole]

end B0199.Moment.Means
