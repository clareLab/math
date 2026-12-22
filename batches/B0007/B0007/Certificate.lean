module

public import B0007.OuterBound
public import B0007.RankBound
public import B0007.Layers

@[expose] public section

namespace B0007
open Statements Finset

variable {f : CNF} {V : Finset ℕ} {a : Assignment} {K : Finset Clause} {d : ℕ}

theorem MinimalCore.card_outerVars_le (h : MinimalCore f V a K) (width : Width f d) :
    (outerVars V K).card ≤ certificateBound V.card d := by
  rw [← layerSum_eq]
  refine (card_outerVars_le_sum h.subset width).trans ?_
  rw [layer_count K (fun c => (inner V c).length) d]
  apply Finset.sum_le_sum
  intro r _
  change (innerShortClauses V K r).card ≤ _
  have inj : Set.InjOn (inner V) K := fun c hc e he eq => by
    obtain ⟨b, bad, other⟩ := h.exists_critical_assignment hc
    by_contra ne
    exact bad (eq.symm ▸ other e he (Ne.symm ne))
  rw [← card_image_of_injOn (s := innerShortClauses V K r)
    (inj.mono fun _ hc => (mem_filter.mp hc).1)]
  refine card_le_of_critical_assignments V r _ (fun c hc => ?_) (fun c hc => ?_)
  · obtain ⟨e, he, rfl⟩ := mem_image.mp hc
    exact ⟨(mem_filter.mp he).2, fun _ hl => (mem_inner.mp hl).2⟩
  obtain ⟨c0, hc0, rfl⟩ := mem_image.mp hc
  obtain ⟨b, bad, test⟩ := h.exists_critical_assignment (mem_filter.mp hc0).1
  refine ⟨b, bad, fun e he diff => ?_⟩
  obtain ⟨e0, he0, rfl⟩ := mem_image.mp he
  exact test e0 (mem_filter.mp he0).1 (fun eq => diff (congrArg (inner V) eq))

theorem exists_falsifying_subcube (width : Width f d) (bad : ¬ Completes f V a) :
    ∃ I : Finset ℕ, I.card ≤ certificateBound V.card d ∧ Disjoint I V ∧
      (∀ i ∈ I, ∃ c ∈ f, ∃ l ∈ c, l.1 = i) ∧
      ∀ b : Assignment, (∀ i ∈ I, b i = a i) → ¬ Completes f V b := by
  obtain ⟨K,h⟩ := exists_minimalCore bad
  exact ⟨_, h.card_outerVars_le width, disjoint_left.mpr (fun _ hi => (h.outerVars_spec hi).1),
    fun _ hi => (h.outerVars_spec hi).2, fun _ same => h.not_completes same⟩

end B0007
