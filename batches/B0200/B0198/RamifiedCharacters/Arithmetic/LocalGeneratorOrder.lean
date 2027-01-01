module

public import B0198.RamifiedCharacters.Algebra.LocalGeneratorFormula
public import B0198.RamifiedCharacters.Arithmetic.AffineLocalOrder

public section

namespace B0198.RamifiedCharacters

theorem local_generator_order : Statements.LocalGeneratorOrder := by
  intro F L _ _ _ _ _ p P odd prime lies d card K D x y hx mx hy M _ _ _
    j σ base cs act k hk π px py V _ h4 q v b lam t u m l hv hq ζ hζ z trivial
  obtain ⟨hz, he⟩ := local_generator_formula k h4 q v b lam t u m l hv hq
  have hp := inertia_product_exponent hk
  have cp := decomposition_automatic_continuity F L p P odd prime lies k hp π
  have dx : π x ^ 2 = 1 := by rw [px, inertia_basis_sq]
  have hc : ∀ g h r, z (π g) (π h) + z (π (g * h)) (π r) =
      z (π h) (π r) + z (π g) (π (h * r)) := by
    intro g h r
    rw [map_mul, map_mul]
    exact hz _ _ _
  obtain ⟨ht, test⟩ := quadratic_inertia_order F L p P odd prime lies d card x y hx mx hy
    M j σ base cs act k hp π cp dx (fun g h => z (π g) (π h)) hc
    (by intro g h a b eg eh; simp only [eg, eh]) ζ hζ
  refine ⟨ht, test.trans ?_⟩
  rw [px, py, eq_comm, ← sub_eq_zero]
  change z (inertiaBasis k) (frobeniusBasis k) - z (frobeniusBasis k) (inertiaBasis k) =
    _ at he
  rw [he]
  cases b <;> simp

end B0198.RamifiedCharacters
