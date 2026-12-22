module

public import B0017.Statements.Main
public import B0017.Balanced
public import B0017.Subgroups
public import B0017.RankFamily
public import B0017.TorsionCount
public import B0017.EightSubgroups
public import B0017.CarryEquiv
public import B0017.IndexTwo

@[expose] public section

namespace B0017

open Statements

theorem abelianEntropyEscapes : AbelianEntropyEscapes :=
  ⟨fun _ _ _ _ _ _ A B C D E F G X => rank_ineqT_nonpos A B C D E F G X, mixed_nonpos,
    Witness.separated.1, Witness.separated.2, Subgroups.fq_ssubset_abelian⟩

theorem balancedSeparation : BalancedSeparation :=
  ⟨fun i => Balanced.on_atom functional i,
    fun _ hg => Balanced.nonpos functional (fun _ rep => rank_function_nonpos rep) hg,
    fun i => by
      have h := Balanced.drop_witness i
      rw [Balanced.drop] at h
      linarith,
    Balanced.balanced_witness, Balanced.outside_shifted⟩

theorem rankInequalityFamily : RankInequalityFamily :=
  fun _ _ _ _ _ _ _ _ A D G X a l ne => RankFamily.rankInequalityFamily_of_any_char A D G X a l ne

theorem torsionCount : TorsionCount :=
  fun _ _ _ _ _ m count a l ne => Torsion.card_identity m count a l ne

theorem eightThreshold : EightThreshold :=
  fun _ _ _ exp => Z4Cube.seven_mixed_eight_not exp

theorem sixRecode : SixRecode :=
  fun _ _ _ _ exp small H => Z4Cube.at_most_six exp small H

theorem carryChart : CarryChart :=
  fun _ _ _ _ _ _ _ _ _ _ _ pos torsion zero add exp H =>
    Z4Cube.CarryCompatibleEquiv.with_tail ⟨pos, torsion, zero, add⟩ exp H

theorem indexTwoSplit : IndexTwoSplit :=
  fun _ _ _ _ bit onto H => Z4Cube.logIndex_eq_kernelPart_add bit H onto

end B0017
