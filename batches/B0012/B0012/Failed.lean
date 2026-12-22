module

public import B0012.OutsideVars
public import B0012.Irredundant
public import B0012.Layers

@[expose] public section

namespace B0012
open Statements Finset

variable {f : CNF} {V : Finset ℕ} {a : Assignment} {K : Finset Clause} {d : ℕ}

theorem Obstruction.sharp (h : Obstruction f V a K) (width : Width f d) :
    (outsideVars V K).card ≤ radius V.card d := by
  rw [← layers_eq]
  refine (card_outsideVars_le_sum h.mem width).trans ?_
  rw [layer_count K (fun c => (inner V c).length) d]
  apply Finset.sum_le_sum
  intro r _
  change (shortClauses V K r).card ≤ _
  rw [← card_image_of_injOn (s := shortClauses V K r)
    (h.injective.mono fun _ hc => (mem_filter.mp hc).1)]
  refine card_le_of_irredundant V r _ (fun c hc => ?_) (fun c hc => ?_)
  · obtain ⟨e, he, rfl⟩ := mem_image.mp hc
    exact ⟨(mem_filter.mp he).2, fun _ hl => (mem_inner.mp hl).2⟩
  obtain ⟨c0, hc0, rfl⟩ := mem_image.mp hc
  obtain ⟨b, bad, test⟩ := h.unique_test (mem_filter.mp hc0).1
  refine ⟨b, bad, fun e he diff => ?_⟩
  obtain ⟨e0, he0, rfl⟩ := mem_image.mp he
  exact test e0 (mem_filter.mp he0).1 (fun eq => diff (congrArg (inner V) eq))

theorem failed_subcube (width : Width f d) (bad : ¬ Completes f V a) :
    ∃ I : Finset ℕ, I.card ≤ radius V.card d ∧ Disjoint I V ∧
      (∀ i ∈ I, ∃ c ∈ f, ∃ l ∈ c, l.1 = i) ∧
      ∀ b : Assignment, (∀ i ∈ I, b i = a i) → ¬ Completes f V b := by
  obtain ⟨K, h⟩ := obstruction bad
  exact ⟨_, h.sharp width, disjoint_left.mpr (fun _ hi => (h.outside hi).1),
    fun _ hi => (h.outside hi).2, fun _ same => h.blocks same⟩

end B0012
