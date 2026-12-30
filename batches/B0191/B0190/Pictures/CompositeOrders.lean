module

public import B0190.Pictures.CompositeSites
public import B0190.Pictures.EdgeValues

@[expose] public section

namespace B0190.Statements.Diagram.CompositeSites

noncomputable section

variable {α : Type*} {V : Type} {P : Presentation α} {G : α → Type*} [∀ x, Group (G x)]
  {a b c : List α} {Δ : Diagram P G a b} {Γ : Diagram P G b c} {Θ : Diagram P G a c}
  (e : CompositeSites Δ Γ Θ)

def lowerCut (T : Finset (Fin Γ.cells)) :=
  Finset.univ.image e.first ∪ T.image e.second

theorem lower_ready {T : Finset (Fin Γ.cells)} {i} (h : Γ.Ready T i) :
    Θ.Ready (e.lowerCut T) (e.second i) := by
  constructor
  · intro hi
    rcases Finset.mem_union.mp hi with hi | hi
    · obtain ⟨j, _, he⟩ := Finset.mem_image.mp hi
      exact e.disjoint j i he
    · obtain ⟨j, hj, he⟩ := Finset.mem_image.mp hi
      exact h.1 (e.second_injective he ▸ hj)
  intro w j hj hi
  obtain ⟨s | t, rfl⟩ := e.source.surjective w
  · rw [e.upper] at hj
    obtain ⟨k, _, rfl⟩ := Option.map_eq_some_iff.mp hj
    exact Finset.mem_union_left _ (Finset.mem_image_of_mem e.first (Finset.mem_univ _))
  · rw [e.lower] at hj
    rw [(e.external t).1] at hi
    obtain ⟨k, hk, he⟩ := Option.map_eq_some_iff.mp hi
    rw [← Option.some.inj hj]
    exact Finset.mem_union_right _ (Finset.mem_image_of_mem e.second
      (h.2 (Site.cell t) t.1 rfl (hk.trans (congrArg some (e.second_injective he)))))

theorem lower_order {T : Finset (Fin Γ.cells)} {r} (hr : Γ.CellOrder T r) :
    Θ.CellOrder (e.lowerCut T) (r.map e.second) := by
  induction hr with
  | nil =>
    have he : e.lowerCut Finset.univ = Finset.univ := by
      ext k
      simp only [Finset.mem_univ, iff_true]
      obtain ⟨i | j, rfl⟩ := e.cell.surjective k
      · exact Finset.mem_union_left _ (Finset.mem_image_of_mem e.first (Finset.mem_univ i))
      · exact Finset.mem_union_right _ (Finset.mem_image_of_mem e.second (Finset.mem_univ j))
    rw [he]
    exact .nil
  | cons hi _ ih =>
    refine .cons (e.lower_ready hi) ?_
    simpa [lowerCut, Finset.union_insert] using ih

theorem order {l r} (hl : Δ.CellOrder ∅ l) (hr : Γ.CellOrder ∅ r) :
    Θ.CellOrder ∅ (l.map e.first ++ r.map e.second) := by
  have aux {S l} (h : Δ.CellOrder S l) :
      Θ.CellOrder (S.image e.first) (l.map e.first ++ r.map e.second) := by
    induction h with
    | nil => simpa [lowerCut] using e.lower_order hr
    | cons hi _ ih =>
      rw [Finset.image_insert] at ih
      exact .cons (e.upper_ready hi) ih
  simpa using aux hl

def join (u : Δ.EdgeValues V) (v : Γ.EdgeValues V) : Θ.EdgeValues V :=
  Sum.elim u (fun t => v (Site.cell t)) ∘ e.source.symm

theorem join_upper (u : Δ.EdgeValues V) (v : Γ.EdgeValues V) (s) :
    e.join u v (e.source (.inl s)) = u s := by simp [join]

theorem join_lower (u : Δ.EdgeValues V) (v : Γ.EdgeValues V) (t) :
    e.join u v (e.source (.inr t)) = v (Site.cell t) := by simp [join]

theorem join_top (u : Δ.EdgeValues V) (v : Γ.EdgeValues V) (j : Fin a.length) :
    e.join u v (Θ.startEquiv j).val = u (Δ.startEquiv j).val := by
  have hh : (Θ.startEquiv j).val = e.source (.inl (Δ.startEquiv j).val) :=
    Subtype.ext (e.upper (Δ.startEquiv j).val).symm
  rw [hh, e.join_upper]

theorem join_first (u : Δ.EdgeValues V) (v : Γ.EdgeValues V) (i : Fin Δ.cells)
    (j : Fin (P.output (Δ.rule i)).length) (k : Fin (P.output (Θ.rule (e.first i))).length)
    (h : j.val = k.val) :
    Δ.outputValues i u j = Θ.outputValues (e.first i) (e.join u v) k := by
  unfold outputValues
  rw [← e.join_upper u v]
  exact congrArg (e.join u v) (Subtype.ext
    ((e.upper ⟨(some i, j), j.isLt⟩).trans (Prod.ext rfl h)))

theorem join_second (u : Δ.EdgeValues V) (v : Γ.EdgeValues V) (i : Fin Γ.cells)
    (j : Fin (P.output (Γ.rule i)).length) (k : Fin (P.output (Θ.rule (e.second i))).length)
    (h : j.val = k.val) :
    Γ.outputValues i v j = Θ.outputValues (e.second i) (e.join u v) k := by
  have hh := e.join_lower u v ⟨i, j⟩
  exact hh.symm.trans (congrArg (e.join u v) (Subtype.ext
    ((e.lower ⟨i, j⟩).trans (Prod.ext rfl h))))

end

end B0190.Statements.Diagram.CompositeSites
