module

public import B0190.Pictures.LocalEmbeddings
public import B0190.Pictures.Edges

@[expose] public section

namespace B0190.Statements.Diagram

noncomputable section

open scoped Classical

variable {α : Type*} {P : Presentation α} {G H : α → Type*}
  [∀ x, Group (G x)] [∀ x, Group (H x)] {a b c : List α}

def relabel (f : ∀ x, G x → H x) (Δ : Diagram P G a b) : Diagram P H a b where
  cells := Δ.cells
  rule := Δ.rule
  edge := Δ.edge
  label s := ⟨(Δ.label s).1, f _ (Δ.label s).2⟩
  letter_edge := Δ.letter_edge
  letter_label := Δ.letter_label
  acyclic := Δ.acyclic

def labels (Δ : Diagram P G a b) : Finset ((x : α) × G x) :=
  Finset.univ.image Δ.label

omit [∀ x, Group (G x)] in
theorem mem_labels (Δ : Diagram P G a b) (s) : Δ.label s ∈ Δ.labels :=
  Finset.mem_image_of_mem _ (Finset.mem_univ _)

def PreservesProducts (T : Finset ((x : α) × G x)) (f : ∀ x, G x → H x) : Prop :=
  (∀ x, f x 1 = 1) ∧ ∀ x (y z : G x), ⟨x, y⟩ ∈ T → ⟨x, z⟩ ∈ T →
    f x (y * z) = f x y * f x z

variable {f : ∀ x, G x → H x} {T : Finset ((x : α) × G x)}

theorem PreservesProducts.mono {U : Finset ((x : α) × G x)} (h : PreservesProducts T f)
    (hu : U ⊆ T) : PreservesProducts U f :=
  ⟨h.1, fun x y z hy hz => h.2 x y z (hu hy) (hu hz)⟩

def mapLabel (f : ∀ x, G x → H x) (l : (x : α) × G x) : (x : α) × H x :=
  ⟨l.1, f _ l.2⟩

omit [∀ x, Group (G x)] [∀ x, Group (H x)] in
theorem Isomorphic.relabel {Δ Γ : Diagram P G a b} (h : Δ.Isomorphic Γ)
    (f : ∀ x, G x → H x) : (Δ.relabel f).Isomorphic (Γ.relabel f) := by
  obtain ⟨e, he, hw⟩ := h
  refine ⟨e, he, fun s t ht => ⟨(hw s t ht).1, ?_⟩⟩
  exact congrArg (fun l : (x : α) × G x => (⟨l.1, f _ l.2⟩ : (x : α) × H x)) (hw s t ht).2

theorem IsComposite.relabel {Δ : Diagram P G a b} {Γ : Diagram P G b c}
    {Θ : Diagram P G a c} (h : Δ.IsComposite Γ Θ)
    (hf : PreservesProducts (Δ.labels ∪ Γ.labels) f) :
    (Δ.relabel f).IsComposite (Γ.relabel f) (Θ.relabel f) := by
  obtain ⟨e, hl, hr, hu, hv⟩ := h
  refine ⟨e, hl, hr, fun s t ht => ⟨fun hs => ⟨((hu s t ht).1 hs).1, ?_⟩,
    fun hs u hi => ?_⟩, fun s t i hs ht => ⟨(hv s t i hs ht).1, ?_⟩⟩
  · exact congrArg (mapLabel f) ((hu s t ht).1 hs).2
  · obtain ⟨hw, x, y, z, hy, hz, he⟩ := (hu s t ht).2 hs u hi
    have hm := hf.2 x y z (Finset.mem_union_left _ (hy ▸ Δ.mem_labels s))
      (Finset.mem_union_right _ (hz ▸ Γ.mem_labels u))
    refine ⟨hw, x, f x y, f x z, congrArg (mapLabel f) hy, congrArg (mapLabel f) hz, ?_⟩
    rw [← hm]
    exact congrArg (mapLabel f) he
  · exact congrArg (mapLabel f) (hv s t i hs ht).2

theorem IsDipoleDeletion.relabel {Δ Γ : Diagram P G a b} (h : Δ.IsDipoleDeletion Γ)
    (hf : PreservesProducts Δ.labels f) :
    (Δ.relabel f).IsDipoleDeletion (Γ.relabel f) := by
  obtain ⟨i, j, e, hr, hw, hi, hc, he, hd⟩ := h
  refine ⟨i, j, e, hr, fun s hs => ⟨(hw s hs).1, ?_⟩, hi, hc, he, fun s t ht =>
    ⟨fun hs => ⟨((hd s t ht).1 hs).1, ?_⟩, fun hs u hu => ?_⟩⟩
  · exact (congrArg (f _) (hw s hs).2).trans (hf.1 _)
  · exact congrArg (mapLabel f) ((hd s t ht).1 hs).2
  · obtain ⟨hw', x, y, z, hy, hz, he'⟩ := (hd s t ht).2 hs u hu
    have hm := hf.2 x y z (hy ▸ Δ.mem_labels t) (hz ▸ Δ.mem_labels u)
    refine ⟨hw', x, f x y, f x z, congrArg (mapLabel f) hy, congrArg (mapLabel f) hz, ?_⟩
    rw [← hm]
    exact congrArg (mapLabel f) he'

theorem exists_label_test (E : Finset (FreeGroup (Diagram P G a a)))
    (hE : (E : Set _) ⊆ diagramRelations P G a) :
    ∃ T : Finset ((x : α) × G x), ∀ (H : α → Type) [∀ x, Group (H x)]
      (f : ∀ x, G x → H x), PreservesProducts T f → ∀ r ∈ E,
        FreeGroup.map (relabel f) r ∈ diagramRelations P H a := by
  induction E using Finset.induction_on with
  | empty => exact ⟨∅, by simp⟩
  | insert r E hr ih =>
    obtain ⟨U, hU⟩ := ih fun _ h => hE (Finset.mem_insert_of_mem h)
    have aux : ∃ T : Finset ((x : α) × G x), ∀ (H : α → Type) [∀ x, Group (H x)]
        (f : ∀ x, G x → H x), PreservesProducts T f →
          FreeGroup.map (relabel f) r ∈ diagramRelations P H a := by
      rcases hE (Finset.mem_insert_self _ _) with ⟨Δ, Γ, h, rfl⟩ | ⟨Δ, Γ, Θ, h, rfl⟩
      · refine ⟨Δ.labels, fun H _ f hf => Or.inl ⟨Δ.relabel f, Γ.relabel f, ?_, by simp⟩⟩
        exact h.imp (fun hi => hi.relabel f) (fun hd => hd.relabel hf)
      · exact ⟨Δ.labels ∪ Γ.labels, fun H _ f hf =>
          Or.inr ⟨_, _, _, h.relabel hf, by simp⟩⟩
    obtain ⟨T, ht⟩ := aux
    refine ⟨T ∪ U, fun H _ f hf x hx => ?_⟩
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact ht H f (hf.mono Finset.subset_union_left)
    · exact hU H f (hf.mono Finset.subset_union_right) x hx

end

end B0190.Statements.Diagram
