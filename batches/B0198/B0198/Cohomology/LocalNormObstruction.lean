module

public import B0198.Cohomology.CompletionMaps
public import B0198.Cohomology.FiniteNormDetection

public section

namespace B0198.Cohomology

open NumberField IsDedekindDomain

theorem localNormObstruction : Statements.LocalNormObstruction := by
  intro K _ _ c hc n hn hl hb
  obtain ⟨E, hE, a, b, ng, loc⟩ := finiteNormDetection K c hc n hn hb
  let nf := NumberField.of_module_finite K E
  refine ⟨E, hE, nf, a, b, ⟨?_, ?_⟩, ng⟩
  · intro w
    obtain ⟨v, j, hj⟩ := finite_completion_map (K := K) w
    apply loc _ (algebraMap E (w.adicCompletion E))
    rw [← hj]
    exact splittingTower _ _ _ _ j c (hl.1 v)
  · intro w
    obtain ⟨v, j, hj⟩ := infinite_completion_map (K := K) w
    apply loc _ (algebraMap E w.Completion)
    rw [← hj]
    exact splittingTower _ _ _ _ j c (hl.2 v)

end B0198.Cohomology
