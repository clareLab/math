module

public import B0199.Moment.Means.GoodBound
public import Mathlib.Algebra.BigOperators.Expect

@[expose] public section

noncomputable section

namespace B0199.Moment.Means

open B0198.Arithmetic B0198.Twists B0199.Cyclic B0199.Moment B0199.Moment.Cube B0198.Sums
open NumberField Filter Topology
open scoped BigOperators

variable {D : Datum} {d : LowDatum D} {m : ℕ}

open scoped Classical in
def specifiedPhase (fr : Shape D d m) (spec : fr.Specification)
    (F₀ : B0198.Cohomology.RelativeGroup (localL D.F D.L) →+ B0198.Cohomology.Circle)
    (c : ZMod D.p) (x : Points fr.prefixAxes) (a : fr.axisA.carrier) (b : fr.axisB.carrier) : ℂ :=
  match fr.tupleAt x a b with
  | some t =>
    if fr.SatisfiesFixed spec t then
      toComplex (c.val • phaseValueP d (fr.twistAt t) m F₀ (fr.labelledRep t 2 spec.column))
    else 0
  | none => 0

def PaddedMeanBound : Prop :=
  ∀ (D : Datum) (d : LowDatum D) (m : ℕ), 3 ≤ m → (-1 : ℤˣ) ^ m = levelSign D d.lattice →
    ∀ C₀ : ℝ, ∀ᶠ H : ℝ in atTop, ∀ (fr : Shape D d m) (spec : fr.Specification)
      (c₀ : (ZMod D.p)ˣ)
      (F₀ : B0198.Cohomology.RelativeGroup (localL D.F D.L) →+ B0198.Cohomology.Circle)
      (c : ZMod D.p), Local.RelationErrorCharacter D c₀ F₀ → c ≠ 0 → fr.H = H →
      (fr.inactive.card : ℝ) ≤ C₀ * (1 + Real.log (Real.log H)) →
      ‖mean fr.prefixAxes (specifiedPhase fr spec F₀ c)‖ ≤
        Real.exp (-Real.exp (Real.log (Real.log H) ^ (0.35 : ℝ)) / 2 ^ (2 * (m - 2) + 3))

def BoxDecomposition (d : LowDatum D) (R m : ℕ)
    (F₀ : B0198.Cohomology.RelativeGroup (localL D.F D.L) →+ B0198.Cohomology.Circle)
    (c : ZMod D.p) (C₀ Cc ε H : ℝ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (fr : ι → Shape D d m) (spec : ∀ i, (fr i).Specification)
    (κ : ι → ℂ),
    (∀ i, (fr i).H = H ∧
      ((fr i).inactive.card : ℝ) ≤ C₀ * (1 + Real.log (Real.log H))) ∧
    ∑ i, ‖κ i‖ * ((Fintype.card (Points (fr i).prefixAxes) * Fintype.card (fr i).axisA.carrier *
      Fintype.card (fr i).axisB.carrier : ℕ) : ℝ) ≤
        sc D H * Real.exp (Cc * (1 + Real.log (Real.log H)) ^ 3) ∧
    ‖(∑ᶠ i ∈ liftSet d R (m - 1) H ∩ {i | i.1.1 ∈ Good D m H},
        toComplex (c.val • phaseValueP d i.1.1 m F₀ i.2.1)) -
      ∑ i, κ i * ∑ x, ∑ a, ∑ b, specifiedPhase (fr i) (spec i) F₀ c x a b‖ ≤ ε * sc D H

theorem sum_three_eq {P A B : Type} [Fintype P] [Fintype A] [Fintype B] [Nonempty P]
    [Nonempty A] [Nonempty B] (F : P → A → B → ℂ) :
    ∑ x, ∑ a, ∑ b, F x a b =
      ((Fintype.card P * Fintype.card A * Fintype.card B : ℕ) : ℂ) * 𝔼 x, 𝔼 a, 𝔼 b, F x a b := by
  have hP : (Fintype.card P : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hA : (Fintype.card A : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hB : (Fintype.card B : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [Finset.expect_eq_sum_div_card, Finset.card_univ, ← Finset.sum_div]
  push_cast
  field_simp

theorem phaseSums_of_boxDecomposition (hFM : Main.FirstMomentBoundsP)
    (hCF : Arith.CharacterFibres) (hES : Arith.EnlargedSetSpec) (hmean : PaddedMeanBound)
    (hdec : ∀ (D : Datum) (d : LowDatum D) (R m : ℕ), 1 ≤ R → 3 ≤ m →
      (-1 : ℤˣ) ^ m = levelSign D d.lattice → ∀ (c₀ : (ZMod D.p)ˣ)
      (F₀ : B0198.Cohomology.RelativeGroup (localL D.F D.L) →+ B0198.Cohomology.Circle),
      Local.RelationErrorCharacter D c₀ F₀ → ∀ c : ZMod D.p, c ≠ 0 →
      ∃ C₀ Cc : ℝ, ∃ ε : ℝ → ℝ, Tendsto ε atTop (𝓝 0) ∧
        ∀ᶠ H in atTop, BoxDecomposition d R m F₀ c C₀ Cc (ε H) H) :
    PhaseSumsP := by
  intro D d R m hR hm hsign c₀ F₀ hrel c hc
  refine tendsto_of_good hFM hCF hES d R (m - 1) m hm _ (fun H i => (norm_toComplex _).le) ?_
  obtain ⟨C₀, Cc, ε, hε, hev⟩ := hdec D d R m hR hm hsign c₀ F₀ hrel c hc
  have hmb := hmean D d m hm hsign C₀
  have hdecay := (tendsto_exp_decay (m - 2) 3 (by norm_num) Cc)
  refine tendsto_norm_div_of_bound (e := fun H => ε H + Real.exp (Cc *
      (1 + Real.log (Real.log H)) ^ 3) * Real.exp (-Real.exp (Real.log (Real.log H) ^
        (0.35 : ℝ)) / 2 ^ (2 * (m - 2) + 3))) ?_ ?_ ?_
  · filter_upwards [eventually_gt_atTop 1] with H hH
    exact sc_pos H hH
  · simpa using hε.add hdecay
  filter_upwards [hev, hmb, eventually_gt_atTop 1] with H hdecH hmH hH
  obtain ⟨ι, _, fr, spec, κ, hfr, hsize, hdiff⟩ := hdecH
  set δ : ℝ := Real.exp (-Real.exp (Real.log (Real.log H) ^ (0.35 : ℝ)) / 2 ^ (2 * (m - 2) + 3))
  have hsc := sc_pos (D := D) H hH
  have hbox : ∀ i, ‖∑ x, ∑ a, ∑ b, specifiedPhase (fr i) (spec i) F₀ c x a b‖ ≤
      ((Fintype.card (Points (fr i).prefixAxes) * Fintype.card (fr i).axisA.carrier *
        Fintype.card (fr i).axisB.carrier : ℕ) : ℝ) * δ := by
    intro i
    have hm' := hmH (fr i) (spec i) c₀ F₀ c hrel hc (hfr i).1 (hfr i).2
    rw [sum_three_eq, norm_mul, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left hm' (Nat.cast_nonneg _)
  have hsum : ‖∑ i, κ i * ∑ x, ∑ a, ∑ b, specifiedPhase (fr i) (spec i) F₀ c x a b‖ ≤
      sc D H * Real.exp (Cc * (1 + Real.log (Real.log H)) ^ 3) * δ := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ i, ‖κ i * ∑ x, ∑ a, ∑ b, specifiedPhase (fr i) (spec i) F₀ c x a b‖
        ≤ ∑ i, ‖κ i‖ * (((Fintype.card (Points (fr i).prefixAxes) *
            Fintype.card (fr i).axisA.carrier * Fintype.card (fr i).axisB.carrier : ℕ) : ℝ) *
            δ) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (hbox i) (norm_nonneg _)
      _ = (∑ i, ‖κ i‖ * ((Fintype.card (Points (fr i).prefixAxes) *
            Fintype.card (fr i).axisA.carrier * Fintype.card (fr i).axisB.carrier : ℕ) : ℝ)) *
            δ := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ => by ring
      _ ≤ sc D H * Real.exp (Cc * (1 + Real.log (Real.log H)) ^ 3) * δ :=
          mul_le_mul_of_nonneg_right hsize (Real.exp_pos _).le
  calc ‖∑ᶠ i ∈ liftSet d R (m - 1) H ∩ {i | i.1.1 ∈ Good D m H},
        toComplex (c.val • phaseValueP d i.1.1 m F₀ i.2.1)‖
      ≤ ‖(∑ᶠ i ∈ liftSet d R (m - 1) H ∩ {i | i.1.1 ∈ Good D m H},
          toComplex (c.val • phaseValueP d i.1.1 m F₀ i.2.1)) -
          ∑ i, κ i * ∑ x, ∑ a, ∑ b, specifiedPhase (fr i) (spec i) F₀ c x a b‖ +
        ‖∑ i, κ i * ∑ x, ∑ a, ∑ b, specifiedPhase (fr i) (spec i) F₀ c x a b‖ :=
        norm_le_norm_sub_add _ _
    _ ≤ ε H * sc D H + sc D H * Real.exp (Cc * (1 + Real.log (Real.log H)) ^ 3) * δ :=
        add_le_add hdiff hsum
    _ = (ε H + Real.exp (Cc * (1 + Real.log (Real.log H)) ^ 3) * δ) * sc D H := by ring

end B0199.Moment.Means
