module

public import B0063.Filtered.Quotient

@[expose] public section

namespace B0119

open Function B0058 B0063

variable {X Y Z : Type*}

def transportNilspace (N : Nilspace X) (e : X ≃ Y) : Nilspace Y where
  cube n := {c | (fun w => e.symm (c w)) ∈ N.cube n}
  comp_mem φ hφ c hc := by
    show (fun w => e.symm (c (φ w))) ∈ N.cube _
    exact N.comp_mem φ hφ (fun w => e.symm (c w)) hc
  ergodic c := N.ergodic (fun w => e.symm (c w))
  corner_completion n c hc := by
    obtain ⟨c', hc', h⟩ := N.corner_completion n (fun w => e.symm (c w)) hc
    refine ⟨fun w => e (c' w), ?_, fun w hw => ?_⟩
    · show (fun w => e.symm (e (c' w))) ∈ N.cube (n + 1)
      simpa using hc'
    · simp [h w hw]

theorem isIsomorphism_transportNilspace (N : Nilspace X) (e : X ≃ Y) :
    CubeStructure.IsIsomorphism N.toCubeStructure (transportNilspace N e).toCubeStructure e := by
  refine ⟨fun n c hc => ?_, fun n c hc => hc⟩
  show (fun w => e.symm (e (c w))) ∈ N.cube n
  simpa using hc

theorem isStep_transportNilspace {N : Nilspace X} {k : ℕ} (hk : N.IsStep k) (e : X ≃ Y) :
    (transportNilspace N e).IsStep k := by
  intro c hc c' hc' h
  have hcc := hk (fun w => e.symm (c w)) hc (fun w => e.symm (c' w)) hc' fun v hv => by
    simp only [h v hv]
  funext v
  exact e.symm.injective (congrFun hcc v)

theorem isStep_of_le {N : Nilspace X} {k k' : ℕ} (hk : N.IsStep k) (h : k ≤ k') :
    N.IsStep k' := fun c hc c' hc' hcc =>
  hk.eq (by rw [Fintype.card_fin]; omega) (Nilspace.mem_cubeOn_fin.2 hc)
    (Nilspace.mem_cubeOn_fin.2 hc') hcc

theorem isIsomorphism_trans {S : CubeStructure X} {T : CubeStructure Y} {U : CubeStructure Z}
    {e : X ≃ Y} {e' : Y ≃ Z} (he : CubeStructure.IsIsomorphism S T e)
    (he' : CubeStructure.IsIsomorphism T U e') : CubeStructure.IsIsomorphism S U (e.trans e') :=
  ⟨fun n c hc => he'.1 n _ (he.1 n c hc), fun n c hc => he.2 n _ (he'.2 n c hc)⟩

end B0119
