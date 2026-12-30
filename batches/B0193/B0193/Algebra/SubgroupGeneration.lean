module

public import B0193.Statements.Main
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.Finiteness.Finsupp

public section

namespace B0193

open Submodule

theorem subgroup_generation : Statements.SubgroupGeneration := by
  intro p d hp G W ι _ _ _ _ _ _ _ _ _ _ _ π f hπ hf I hc hi hq
  let V := Fin d → PadicInt p
  let u : G → V × W := fun g => ((π g).toAdd, (f g).toAdd)
  have cu : Continuous u := (continuous_toAdd.comp hπ).prodMk (continuous_toAdd.comp hf)
  let L (i : ι) := span (PadicInt p) (u '' (I i : Set G))
  have hl (i : ι) (z : V × W) (hz : z ∈ L i) : z ∈ u '' (I i : Set G) := by
    change z ∈ span (PadicInt p) (u '' (I i : Set G)) at hz
    induction hz using span_induction with
    | mem _ hx => exact hx
    | zero =>
      refine ⟨1, (I i).one_mem, ?_⟩
      simp [u]
    | add x y _ _ hx hy =>
      obtain ⟨g, hg, rfl⟩ := hx
      obtain ⟨k, hk, rfl⟩ := hy
      exact ⟨g * k, (I i).mul_mem hg hk, by simp [u]⟩
    | smul a x _ hx =>
      refine PadicInt.denseRange_natCast.induction_on a
        (((hc i).image cu).isClosed.preimage (continuous_id.smul continuous_const)) ?_
      intro n
      obtain ⟨g, hg, rfl⟩ := hx
      refine ⟨g ^ n, (I i).pow_mem hg n, ?_⟩
      rw [Nat.cast_smul_eq_nsmul]
      simp [u]
  have hfin (i : ι) : Module.Finite (PadicInt p) (L i) := by
    let a := (LinearMap.fst (PadicInt p) V W).comp (L i).subtype
    apply Module.Finite.of_injective a
    intro x y he
    change x.val.1 = y.val.1 at he
    apply Subtype.ext
    obtain ⟨g, hg, eg⟩ := hl i _ x.property
    obtain ⟨k, hk, ek⟩ := hl i _ y.property
    rw [← eg, ← ek] at he ⊢
    exact congrArg u (hi i hg hk (Multiplicative.toAdd.injective he))
  let D := span (PadicInt p) {w | ∃ i, ∃ g ∈ I i, (f g).toAdd = w}
  have : Module.Finite (PadicInt p) D := by
    choose n b hb using fun i => Module.Finite.exists_fin (R := PadicInt p) (M := L i)
    let v : (Σ i, Fin (n i)) → W := fun t => (b t.1 t.2).val.2
    have hd : D ≤ span (PadicInt p) (Set.range v) := by
      refine span_le.mpr ?_
      rintro _ ⟨i, g, hg, rfl⟩
      let z : L i := ⟨u g, subset_span ⟨g, hg, rfl⟩⟩
      let a := (LinearMap.snd (PadicInt p) V W).comp (L i).subtype
      have hz : z ∈ span (PadicInt p) (Set.range (b i)) := (hb i).ge mem_top
      change a z ∈ _
      refine (show span (PadicInt p) (Set.range (b i)) ≤
        (span (PadicInt p) (Set.range v)).comap a from span_le.mpr ?_) hz
      rintro _ ⟨j, rfl⟩
      exact subset_span ⟨⟨i, j⟩, rfl⟩
    let : Module.Finite (PadicInt p) (span (PadicInt p) (Set.range v)) :=
      Module.Finite.iff_fg.mpr (fg_span (Set.finite_range v))
    exact Module.Finite.of_injective (inclusion hd) (inclusion_injective hd)
  have : Finite (W ⧸ D) := hq
  exact Module.Finite.of_submodule_quotient D

end B0193
