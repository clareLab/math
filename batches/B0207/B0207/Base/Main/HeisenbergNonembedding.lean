module

public import B0207.Base.Heisenberg.BlowUpLimit
public import B0207.Base.Heisenberg.VerticalDisplacement
public import B0207.Base.Main.HeisenbergReductions

@[expose] public section

namespace B0207

open Statements ComplexConjugate
open scoped ENNReal

theorem heisenbergCarnotNoSelfAdjointDualEmbedding :
    HeisenbergCarnotNoSelfAdjointDualEmbedding := by
  intro B _ f hsa D hdist
  obtain ⟨c, hc, hf⟩ := hdist
  set g : ℝ × ℝ × ℝ → StrongDual ℂ B := fun p => f (toHeisenbergAlgebra p) with hgdef
  have hup : ∀ a b, ‖g a - g b‖ ≤ D * c * heisenbergDistance a b := fun a b =>
    (hf _ trivial _ trivial).2
  have hlow : ∀ a b, c * heisenbergDistance a b ≤ ‖g a - g b‖ := fun a b =>
    (hf _ trivial _ trivial).1
  have h1 : 1 ≤ heisenbergDistance 0 (realHeisenbergMul 0 (0, 0, 1)) :=
    one_le_heisenbergDistance_vertical 0
  have hpos : 0 < ‖g 0 - g (realHeisenbergMul 0 (0, 0, 1))‖ :=
    lt_of_lt_of_le (by nlinarith) (hlow _ _)
  have hD : 0 ≤ D * c := by
    have := (hlow 0 (realHeisenbergMul 0 (0, 0, 1))).trans (hup _ _)
    nlinarith
  have hB : Nontrivial B := by
    by_contra hnt
    rw [not_nontrivial_iff_subsingleton] at hnt
    have h0 : g 0 - g (realHeisenbergMul 0 (0, 0, 1)) = 0 :=
      ContinuousLinearMap.ext fun b => by
        rw [Subsingleton.elim b 0, map_zero, _root_.zero_apply]
    rw [h0, norm_zero] at hpos
    exact lt_irrefl 0 hpos
  let _ : PartialOrder B := CStarAlgebra.spectralOrder B
  let _ : StarOrderedRing B := CStarAlgebra.spectralOrderedRing B
  obtain ⟨F, u, κ, hFc, hFsa, hFlow, hA⟩ :=
    exists_columnNormAttained hD hup hlow fun x b => hsa _ b
  let _ : PartialOrder (lp (fun _ : ℕ => B) ∞) := CStarAlgebra.spectralOrder _
  let _ : StarOrderedRing (lp (fun _ : ℕ => B) ∞) := CStarAlgebra.spectralOrderedRing _
  refine false_of_columnNormAttained hA hFc hFsa hc fun x => ?_
  have h := hFlow (realHeisenbergMul x (0, 0, 1)) x
  rw [heisenbergDistance_comm] at h
  have hv := one_le_heisenbergDistance_vertical x
  nlinarith

theorem heisenbergCarnotNoDualEmbedding : HeisenbergCarnotNoDualEmbedding :=
  heisenbergCarnotNoDualEmbedding_of_heisenbergCarnotNoSelfAdjointDualEmbedding
    heisenbergCarnotNoSelfAdjointDualEmbedding

theorem heisenbergBallsDualDistortion : HeisenbergBallsDualDistortion :=
  heisenbergBallsDualDistortion_of_heisenbergCarnotNoDualEmbedding heisenbergCarnotNoDualEmbedding

end B0207
