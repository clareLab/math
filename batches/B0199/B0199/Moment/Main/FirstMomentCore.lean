module

public import B0199.Moment.Main.LiftSets
public import B0199.Moment.MomentConditions

@[expose] public section

noncomputable section

namespace B0199.Moment.Main

open B0198.Arithmetic B0198.Twists B0199.Cyclic B0199.Moment NumberField Filter Topology

open scoped Classical in
def FirstMomentCoreP : Prop :=
  (∀ (D : Datum) (d : LowDatum D), ∃ C : ℝ, ∀ R : ℕ, 1 ≤ R → ∀ j, 2 ≤ j →
    Algebra.upperBoundR (fun H =>
      ({χ | χ ∈ charSample D.p D.L (enlargedSet D) H ∧ liftableGenerating d H χ}.ncard : ℝ) /
        sc D H - ((liftSet d R j H).ncard : ℝ) / sc D H) (C / R)) ∧
  (∀ (D : Datum) (m : ℕ), 3 ≤ m → ∀ M : ℕ, ∃ C : ℝ, ∀ᶠ H in atTop,
    ({χ | χ ∈ charSample D.p D.L (enlargedSet D) H ∧ χ ∉ Good D m H}.ncard : ℝ) *
      Real.log (Real.log H) ^ M ≤ C * sc D H) ∧
  (∀ D : Datum, ∃ C : ℝ, ∀ᶠ H in atTop, (∑ᶠ χ ∈ charSample D.p D.L (enlargedSet D) H,
    if χ ∈ LowGood D H ∧ IsGeneratingP D.p D.L D.ρ D.Z D.S D.C χ then
      (D.p : ℝ) ^ ((selmerRankP D.p D.L D.ρ D.Z D.S D.C χ : ℝ) / (D.p - 1)) else 0) ≤
      C * sc D H) ∧
  ∀ D : Datum, ∀ᶠ H in atTop, ∀ χ, χ ∈ LowGood D H → IsGeneratingP D.p D.L D.ρ D.Z D.S D.C χ →
    ∃ d : LowDatum D, liftableGenerating d H χ

theorem charSample_finite (hfib : Arith.CharacterFibres) (hbig : Arith.EnlargedSetSpec)
    (D : Datum) (H : ℝ) : (charSample D.p D.L (enlargedSet D) H).Finite := by
  obtain ⟨E, C, -, hS, -⟩ := hfib D.p D.F D.L (enlargedSet D) (hbig D).2.1
  exact hS H

theorem firstMomentBounds_of_core (hfib : Arith.CharacterFibres) (hbig : Arith.EnlargedSetSpec)
    (hcore : FirstMomentCoreP) : FirstMomentBoundsP :=
  ⟨fun D d => ⟨fun R j H => liftSet_finite d R j H (charSample_finite hfib hbig D H),
      fun R _ H => liftSet_ncard_real d R 2 H (charSample_finite hfib hbig D H),
      hcore.1 D d, fun R j H hj => liftSet_succ_subset d R j H hj,
      fun R j H χ => liftSet_fibre_ncard d R j H χ⟩,
    fun D => ⟨fun m hm => ⟨fun H => good_subset_lowGood m H, hcore.2.1 D m hm⟩,
      hcore.2.2.1 D, hcore.2.2.2 D⟩⟩

end B0199.Moment.Main
