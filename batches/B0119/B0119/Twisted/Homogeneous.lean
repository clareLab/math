module

public import B0119.Twisted.Step
public import B0063.Filtered.Criterion

@[expose] public section

namespace B0119

open Finset Function B0058 B0063

attribute [local instance] neZero_of_prime

variable {p b : ℕ} [hp : Fact p.Prime]

theorem isHomogeneous_twistedNilspace (hb : 1 ≤ b) :
    (twistedNilspace p b hb).IsHomogeneous p := by
  refine (homogeneousStepNilspaces p hp.out (p + 1 + b) _ _ (isStep_twistedNilspace hb)).2 ?_
  intro c hc
  obtain ⟨q, hq, hcq⟩ := mem_twistedNilspace_iff.1 hc
  obtain ⟨f, hf, hfq⟩ := isWeaklyHomogeneousInDimension_ofFiltration hp.out
    (isFiltration_twistFiltration hb) (isHomogeneousFiltration_twistFiltration b) (p + 1 + b) q
    (mem_filtered_iff.2 hq)
  refine ⟨fun x => twistMap p (f x), fun m d hd => ?_, fun v => ?_⟩
  · exact mem_twistedNilspace_iff.2 ⟨fun v => f (d v), mem_filtered_iff.1 (hf m d hd),
      fun v => rfl⟩
  · show twistMap p (f _) = c v
    rw [hfq v, hcq v]

end B0119
