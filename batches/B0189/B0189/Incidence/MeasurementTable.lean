module

public import B0189.Incidence.Separation

@[expose] public section

noncomputable section

namespace B0189.Incidence

open Statements Matrix PlaneConfiguration
open scoped ComplexOrder Classical

abbrev Effect := Matrix (Fin 6) (Fin 6) ℂ

structure MeasurementTable (I L : Type) [Fintype L] where
  row : L → I
  effect : L → Effect
  positive : ∀ i, (effect i).PosSemidef
  total : ∀ v, ∑ i, (if row i = v then effect i else 0) = 1
  X : L → Fin 5 → ℂ
  Y : L → Fin 5 → ℂ
  diagonal : ∀ i, X i ⬝ᵥ Y i ≠ 0
  axis : Fin 5 → L
  off : ∀ i j, i ≠ j → X (axis i) ⬝ᵥ Y (axis j) = 0
  exceptional : I
  projective : ∀ i, row i ≠ exceptional → IsIdempotentElem (effect i)
  outcome : Fin 4 ↪ L
  support : ∀ i, (row i = exceptional ∧ effect i ≠ 0) ↔ i ∈ Set.range outcome
  square : ∀ i, effect (outcome i) * effect (outcome i) = (3 / 4 : ℂ) • effect (outcome i)

namespace MeasurementTable

variable {I L : Type} [Fintype L] (t : MeasurementTable I L)

def Disjoint (v w : I) : Prop :=
  v ≠ w ∧ ∀ i j, t.row i = v → t.row j = w → t.effect i * t.effect j ≠ 0 →
    t.X i ⬝ᵥ t.Y j = 0 ∧ t.X j ⬝ᵥ t.Y i = 0

def Confusable (v w : I) : Prop := ¬ (t.Disjoint v w ∨ t.Disjoint w v)

theorem compatible (i j : L) (h : ¬ t.Confusable (t.row i) (t.row j))
    (he : t.effect i * t.effect j ≠ 0) :
    t.X i ⬝ᵥ t.Y j = 0 ∧ t.X j ⬝ᵥ t.Y i = 0 := by
  rcases not_not.mp h with ha | hb
  · exact ha.2 i j rfl rfl he
  have hn : t.effect j * t.effect i ≠ 0 := by
    intro hz
    have H := congrArg Matrix.conjTranspose hz
    rw [Matrix.conjTranspose_mul, (t.positive i).isHermitian.eq,
      (t.positive j).isHermitian.eq, Matrix.conjTranspose_zero] at H
    exact he H
  exact (hb.2 j i rfl rfl hn).symm

variable [Fintype I]

def graph : Graph :=
  ofRelation t.Confusable (fun _ h => h.elim (fun e => e.1 rfl) (fun e => e.1 rfl))
    (fun _ _ h e => h e.symm)

theorem separation {ι J : Type} {D : ι → ι → Prop} {c : PlaneConfiguration D}
    (a : Configuration c J) (u : ι → I) (hu : ∀ i j, D i j → t.Disjoint (u i) (u j))
    (hi : Fintype.card I = 9630) (hl : Fintype.card L = 27494) :
    HaemersSeparation ∧ SpectrumSeparation ∧ IndependenceSeparation ∧ CapacitySeparation := by
  let f := Fintype.equivFin I
  let g := Fintype.equivFin L
  have hrel (i j : I) : t.graph.rel (f i) (f j) ↔ t.Confusable i j := by
    change t.Confusable (f.symm (f i)) (f.symm (f j)) ↔ _
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  have hv (i j) (h : D i j) : ¬ t.graph.rel (f (u i)) (f (u j)) :=
    fun e => (hrel _ _).mp e (Or.inl (hu _ _ h))
  refine a.separation (G := t.graph) (f ∘ u) hv hi hl (t.X ∘ g.symm) (t.Y ∘ g.symm)
    (fun i => t.diagonal _) (g ∘ t.axis) ?_ (fun i => f (t.row (g.symm i))) (t.effect ∘ g.symm)
    (fun _ => t.positive _) ?_ ?_ (f t.exceptional) ?_ (t.outcome.trans g.toEmbedding) ?_ ?_
  · simpa only [Function.comp_apply, Equiv.symm_apply_apply] using t.off
  · intro v
    obtain ⟨w, rfl⟩ := f.surjective v
    change (∑ i, if f (t.row (g.symm i)) = f w then (t.effect ∘ g.symm) i else 0) = 1
    rw [← g.sum_comp]
    simpa only [Function.comp_apply, Equiv.symm_apply_apply, f.injective.eq_iff] using t.total w
  · intro i j h
    exact t.compatible _ _ (fun e => h ((hrel _ _).mpr e))
  · intro i h
    exact t.projective _ (fun e => h (congrArg f e))
  · intro i
    obtain ⟨j, rfl⟩ := g.surjective i
    change (f (t.row (g.symm (g j))) = f t.exceptional ∧ (t.effect ∘ g.symm) (g j) ≠ 0) ↔ _
    simp only [Function.comp_apply, Equiv.symm_apply_apply, f.injective.eq_iff, t.support,
      Set.mem_range, Function.Embedding.trans_apply, Equiv.toEmbedding_apply, g.injective.eq_iff]
  · intro i
    simpa only [Function.comp_apply, Function.Embedding.trans_apply, Equiv.toEmbedding_apply,
      Equiv.symm_apply_apply] using t.square i

end MeasurementTable

end B0189.Incidence

end
