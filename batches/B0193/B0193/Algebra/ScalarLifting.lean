module

public import B0193.Statements.Main
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Topology.Maps.Proper.Basic

public section

namespace B0193

open MvPolynomial MvPowerSeries.WithPiTopology

theorem scalar_lifting : Statements.ScalarLifting := by
  intro p d hp R M Y _ _ _ _ _ _ _ _ _ _ _ _ _ f hc hx
  let S := Series p d
  let G : Set (S × R) := {z | ∀ x : M, f (z.2 • x) = z.1 • f x}
  have hg : IsClosed G := by
    unfold G
    rw [Set.ofPred_forall]
    apply isClosed_iInter
    intro x
    exact isClosed_eq (hc.comp (continuous_snd.smul continuous_const))
      (continuous_fst.smul continuous_const)
  let A : Set S := {t | ∃ r : R, ∀ x, f (r • x) = t • f x}
  have ha : IsClosed A := by
    have e : A = Prod.fst '' G := by
      ext t
      constructor
      · rintro ⟨r, hr⟩
        exact ⟨(t, r), hr, rfl⟩
      · rintro ⟨⟨u, r⟩, h, rfl⟩
        exact ⟨r, h⟩
    rw [e]
    exact isClosedMap_fst_of_compactSpace G hg
  have hC (a : PadicInt p) : (MvPowerSeries.C a : S) ∈ A := by
    refine PadicInt.denseRange_natCast.induction_on a (ha.preimage continuous_C) ?_
    intro n
    exact ⟨(n : R), fun x => by simp only [map_natCast, Nat.cast_smul_eq_nsmul, map_nsmul]⟩
  intro t
  change t ∈ A
  refine denseRange_toMvPowerSeries.induction_on t ha ?_
  intro g
  change (g : S) ∈ A
  induction g using MvPolynomial.induction_on with
  | C a => rw [coe_C]; exact hC a
  | add g h hg hh =>
    obtain ⟨r, hr⟩ := hg
    obtain ⟨s, hs⟩ := hh
    exact ⟨r + s, fun x => by rw [coe_add, add_smul, map_add, hr, hs, add_smul]⟩
  | mul_X g i hg =>
    obtain ⟨r, hr⟩ := hg
    obtain ⟨s, hs⟩ := hx i
    exact ⟨r * s, fun x => by rw [coe_mul, coe_X, mul_smul, hr, hs, mul_smul]⟩

end B0193
