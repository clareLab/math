module

public import B0193.Algebra.KernelGeneration
public import B0193.Algebra.KernelConjugation
public import B0193.Algebra.SubgroupGeneration

public section

namespace B0193

open scoped MvPowerSeries.WithPiTopology

theorem conjugation_module : Statements.ConjugationModule := by
  intro p d hp G X W ι _ _ _ _ _ _
    _ _ _ _ _ _ _ _
    _ _ _ _ _ _
    π hπ hs e he w hw I hc hi hq
  let f := w.toMonoidHom.comp (QuotientGroup.mk' (commutator G).topologicalClosure)
  have cf : Continuous f := hw.comp QuotientGroup.continuous_mk
  have : Module.Finite (PadicInt p) W :=
    subgroup_generation p d G W ι π f hπ cf I hc hi hq
  let : T2Space (Multiplicative (Fin d → PadicInt p)) :=
    inferInstanceAs (T2Space (Fin d → PadicInt p))
  obtain ⟨ρ, ⟨cρ, hρ⟩, _⟩ := kernel_conjugation p G _ X π hπ hs e he
  have ca : Continuous (fun z : (Fin d → PadicInt p) × X => ρ (.ofAdd z.1) z.2) :=
    cρ.comp ((continuous_ofAdd.comp continuous_fst).prodMk continuous_snd)
  obtain ⟨μ, ⟨hm, ha, hx, hf⟩, hu⟩ := kernel_generation p d G X W π hπ hs e he w hw ρ ca hρ
  refine ⟨μ, ⟨hm, ha, ?_, hf⟩, ?_⟩
  · let := μ
    intro i g hg x
    rw [hx, ← hg, hρ]
  · rintro ν ⟨hn, hb, hy, hk⟩
    let := ν
    refine hu ν ⟨hn, hb, ?_, hk⟩
    intro i x
    obtain ⟨g, hg⟩ := hs (.ofAdd (Pi.single i 1))
    apply Multiplicative.ofAdd.injective
    apply e.injective
    apply Subtype.ext
    rw [hy i g hg, ← hg, hρ]

end B0193
