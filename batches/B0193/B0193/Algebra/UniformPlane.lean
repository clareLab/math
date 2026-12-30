module

public import B0193.Algebra.PlaneAvoidance
public import B0193.Algebra.CyclotomicSpecialization
public import B0193.Algebra.UniformCyclicNorm
public import B0193.Algebra.PrincipalSupport
import Mathlib.Topology.Algebra.Ring.Compact

public section

namespace B0193

open IsLocalRing
open scoped MvPowerSeries.WithPiTopology

theorem uniform_plane : Statements.UniformPlane := by
  intro p d hp X _ _ _ s i S hs hdim
  let R := Series p (d + 2)
  have : CompactSpace (Series p (d + 2)) :=
    inferInstanceAs (CompactSpace ((Fin (d + 2) →₀ ℕ) → PadicInt p))
  constructor
  · intro hx
    obtain ⟨a, b, hr, hd, hw, hl, hf, n, hn⟩ :=
      plane_avoidance p d X hx s i S hs hdim
    refine ⟨a, b, hr, hd, hw, hl, hf, ⟨n, hn⟩, ?_⟩
    let J := Ideal.span (Set.range fun l => generatorProduct p (s l) (a l) - 1)
    let M := X ⧸ (J • (⊤ : Submodule R X))
    let h := generatorProduct p i b
    let t := cyclotomicValue p n h
    have ht : t ∈ maximalIdeal R := by
      change ¬ IsUnit t
      rw [MvPowerSeries.isUnit_iff_constantCoeff]
      simpa [t, cyclotomicValue, h, generatorProduct] using
        (show ¬ IsUnit (p : PadicInt p) from PadicInt.p_nonunit)
    have ht' := finite_successive_quotient (M := X) J (Ideal.span {t}) (hn n le_rfl)
    exact uniform_cyclic_norm p R M h (minimal_of_finite_principal_quotient t ht ht')
      (finite_successive_quotient (M := X) J (Ideal.span {(p : R), h - 1}) hf)
  · rintro ⟨a, b, _, _, _, _, _, ⟨n, hn⟩, _⟩
    exact (cyclotomic_specialization p d X s i).1.mpr ⟨a, b, n, hn n le_rfl⟩

end B0193
