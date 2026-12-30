module

public import B0193.Algebra.CyclicNormStabilization
public import B0193.Algebra.UniformSpecialization

public section

namespace B0193

theorem uniform_cyclic_norm : Statements.UniformCyclicNorm := by
  intro p hp R M _ _ _ _ _ _ _ h hd hf a c
  obtain ⟨b, B, hb⟩ := uniform_specialization p R M h hd hf a c
  refine ⟨max b c, B, ?_⟩
  intro m Y _ _ _ f ht hs hz J hj hr n hn
  have hc : m + c ≤ n := by omega
  have hstep := hb m Y f ht hs hz J hj hr
  obtain ⟨he, hu⟩ := hstep n (by omega)
  refine ⟨he, hu, ?_⟩
  intro k g hk hg hJ P
  have he' := (hstep (n + 1) (by omega)).1
  have hfin := hj (n + 1) (by omega)
  rw [he] at hfin hu
  rw [he', he]
  exact cyclic_norm_stabilization p B k Y (J n) g (hj n hc) hfin hu hk hg hJ

end B0193
