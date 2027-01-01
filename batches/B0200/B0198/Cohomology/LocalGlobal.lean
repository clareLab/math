module

public import B0198.Cohomology.QuadraticFactor
public import B0198.Cohomology.LocalNormObstruction

public section

namespace B0198.Cohomology

theorem localGlobalEquivalence : Statements.LocalGlobalEquivalence := by
  constructor
  · intro inj K _ _ a b h
    obtain ⟨c, hc, h2, eq, loc⟩ := quadraticFactor K a b
    apply eq.mp
    apply inj K c hc 1
    · simpa only [pow_one, two_smul] using h2
    · exact ⟨fun p => (loc _ _).mpr (h.1 p), fun v => (loc _ _).mpr (h.2 v)⟩
  · intro norm K _ _ c hc n hn hl
    by_contra hb
    obtain ⟨E, _, nf, a, b, h, neg⟩ := localNormObstruction K c hc n hn hl hb
    exact neg (norm E a b h)

end B0198.Cohomology
