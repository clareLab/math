module

public import B0047.Cut.Closure
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Topology.Algebra.Module.FiniteDimension

@[expose] public section

namespace B0170

open B0047

variable {L : Type} [Fintype L] [DecidableEq L]

theorem cutWeight_nonneg {V : Type} [Fintype V] [DecidableEq V] {w : V → V → ℝ}
    (hw : ∀ u v, 0 ≤ w u v) (W : Finset V) : 0 ≤ cutWeight w W :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hw _ _

theorem IsMinCutTable.apply_empty {t : Finset L → ℝ} (ht : IsMinCutTable t) : t ∅ = 0 := by
  obtain ⟨X, _, _, w, -, hn, rfl⟩ := ht.exists_minCut
  refine le_antisymm ((minCut_le w ∅ ∅).trans (le_of_eq ?_)) ?_
  · simp [cutWeight]
  · obtain ⟨J, hJ⟩ := exists_minCut_eq w ∅
    rw [← hJ]
    exact cutWeight_nonneg hn _

theorem convex_minCutTables : Convex ℝ {t : Finset L → ℝ | IsMinCutTable t} :=
  fun _ hx _ hy _ _ ha hb _ => (IsMinCutTable.smul hx ha).add (IsMinCutTable.smul hy hb)

theorem mem_closure_of_satisfies {t : Finset L → ℝ}
    (ht : SatisfiesHolographicEntropyInequalities t) :
    t ∈ closure {s : Finset L → ℝ | IsMinCutTable s} := by
  by_contra hn
  obtain ⟨f, u, hfu, hb⟩ :=
    geometric_hahn_banach_point_closed convex_minCutTables.closure isClosed_closure hn
  have h0 : u < 0 := by
    simpa using hb 0 (subset_closure isMinCutTable_zero)
  have hpos : ∀ s, IsMinCutTable s → 0 ≤ f s := by
    intro s hs
    rcases le_or_gt 0 (f s) with hle | hneg
    · exact hle
    exfalso
    have hl : 0 ≤ u / f s := div_nonneg_of_nonpos h0.le hneg.le
    have h1 := hb ((u / f s) • s) (subset_closure (hs.smul hl))
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hneg.ne] at h1
    exact lt_irrefl _ h1
  have hF : IsHolographicEntropyInequality fun s => f s :=
    ⟨⟨fun x y => map_add f x y, fun c x => map_smul f c x⟩, hpos⟩
  linarith [ht _ hF]

theorem SatisfiesHolographicEntropyInequalities.pullback {L' : Type} [Fintype L'] [DecidableEq L']
    {t : Finset L → ℝ} (ht : SatisfiesHolographicEntropyInequalities t) (ψ : L → L') :
    SatisfiesHolographicEntropyInequalities
      fun S' : Finset L' => t (Finset.univ.filter fun a => ψ a ∈ S') := by
  intro F hF
  have hG : IsHolographicEntropyInequality
      fun s : Finset L → ℝ => F fun S' => s (Finset.univ.filter fun a => ψ a ∈ S') :=
    ⟨⟨fun x y => hF.1.map_add _ _, fun c x => hF.1.map_smul _ _⟩,
      fun s hs => hF.2 _ (hs.pullback ψ)⟩
  exact ht _ hG

end B0170
