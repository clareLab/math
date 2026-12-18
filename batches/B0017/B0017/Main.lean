module

public import B0017.Statements.Main
public import B0017.Balanced
public import B0017.Subgroups
public import B0017.Multiplier
public import B0017.TorsionCount
public import B0017.Threshold
public import B0017.DigitChart
public import B0017.IndexTwo

@[expose] public section

namespace B0017

open Statements

theorem abelianEntropyEscapes : AbelianEntropyEscapes :=
  ⟨fun _ _ _ _ _ _ A B C D E F G X => rank_score_nonpos A B C D E F G X, mixed_nonpos,
    Witness.separated.1, Witness.separated.2, Subgroups.strict_eight⟩

theorem balancedSeparation : BalancedSeparation :=
  ⟨fun i => Balanced.on_atom functional i,
    fun _ hg => Balanced.nonpos functional (fun _ rep => rank_function_nonpos rep) hg,
    fun i => by
      have h := Balanced.drop_witness i
      rw [Balanced.drop] at h
      linarith,
    Balanced.balanced_witness, Balanced.outside_shifted⟩

theorem rankInequalityFamily : RankInequalityFamily :=
  fun _ _ _ _ _ _ _ _ A D G X a l ne => Multiplier.all_multipliers A D G X a l ne

theorem torsionCount : TorsionCount :=
  fun _ _ _ _ _ m count a l ne => Torsion.card_identity m count a l ne

theorem eightThreshold : EightThreshold :=
  fun _ _ _ exp => Threshold.threshold exp

theorem sixRecode : SixRecode :=
  fun _ _ _ _ exp small H => Threshold.at_most_six exp small H

theorem carryChart : CarryChart :=
  fun _ _ _ _ _ _ _ _ _ _ _ pos kill zero add exp H =>
    Threshold.Chart.with_tail ⟨pos, kill, zero, add⟩ exp H

theorem indexTwoSplit : IndexTwoSplit :=
  fun _ _ _ _ bit onto H => Threshold.coset_charge bit H onto

end B0017
