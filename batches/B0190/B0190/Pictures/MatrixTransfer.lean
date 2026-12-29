module

public import B0190.Pictures.StepReindexing

@[expose] public section

namespace B0190.Statements.Diagram

noncomputable section

open scoped Classical
open CutStep

variable {α I k : Type*} [Field k] {P : Presentation α} {G : α → Type*} {a : List α}
  {V : Type} [Fintype V] [DecidableEq V] {M N D : ℕ} [Fintype I] {d : I → Fin (M + 1) → ℕ}
  {Δ : Diagram P G a a} {S T : Finset (Fin Δ.cells)} {i : Fin Δ.cells}
  {B : ∀ i, Δ.CellTable (V × Fin N) d N i} (C : CutPermutations B D)
  (h : Δ.CutStep S i T)

def CutStep.previous (b : Δ.Frontier T → GL V k) (s : Δ.Frontier S) : GL V k :=
  if hs : (Δ.edge s.val).val.1 = some i then 1 else
    b ⟨s.val, fun j hj => by rw [h.eq]; exact Finset.mem_insert_of_mem (s.property.1 _ hj),
      fun j hj hm => by
        rw [h.eq] at hm
        rcases Finset.mem_insert.mp hm with rfl | hj'
        · exact hs hj
        · exact s.property.2 j hj hj'⟩

theorem CutPermutations.transfer (b : Δ.Frontier T → GL V k)
    (hb : ∀ w : Δ.Frontier T, w.val.val.1 = some i → b w = 1) :
    let σ := (pmatHom k).toHomUnits (C.perm S i)
    rankDistance (σ * edgeRepresentation (C.index T) b)
      (edgeRepresentation (C.index S) (h.previous b) * σ) ≤
        Fintype.card Δ.Edge * ((C.forbidden h).card : ℝ) := by
  let U := Finset.univ.image (Subtype.val : Δ.Crossing S T → Δ.Edge)
  let f : Δ.Edge → GL V k := Function.extend (Subtype.val : Δ.Frontier T → Δ.Edge)
    b (fun _ => 1)
  have he (x : Δ.Frontier T) : f x.val = b x :=
    Subtype.val_injective.extend_apply b (fun _ => 1) x
  have ht (w) (hw : w ∈ U) :
      (∀ j, w.val.1 = some j → j ∈ S) ∧ ∀ j, (Δ.edge w).val.1 = some j → j ∉ T := by
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hw
    exact x.property
  have ha : (fun w : Δ.Frontier S => if w.val ∈ U then f w.val else 1) = h.previous b := by
    funext w
    unfold CutStep.previous
    split
    · rename_i hw
      rw [dite_eq_right (fun hh => (ht _ hw).2 i hh (by rw [h.eq]; simp))]
      rw [← he]
    · rename_i hw
      split
      · rfl
      · rename_i hs
        exfalso
        apply hw
        refine Finset.mem_image.mpr ⟨⟨w.val, w.property.1, ?_⟩, Finset.mem_univ _, rfl⟩
        intro j hj hm
        rw [h.eq] at hm
        rcases Finset.mem_insert.mp hm with rfl | hj'
        · exact hs hj
        · exact w.property.2 j hj hj'
  have hc : (fun w : Δ.Frontier T => if w.val ∈ U then f w.val else 1) = b := by
    funext w
    split
    · exact he w
    · rename_i hw
      symm
      apply hb
      by_contra hn
      apply hw
      refine Finset.mem_image.mpr ⟨⟨w.val, ?_, w.property.2⟩, Finset.mem_univ _, rfl⟩
      intro j hj
      have hh := w.property.1 j hj
      rw [h.eq] at hh
      rcases Finset.mem_insert.mp hh with rfl | hj'
      · exact (hn hj).elim
      · exact hj'
  have hu := C.transport_family h U f ht
  dsimp only at hu ⊢
  rw [ha, hc, map_inv, rankDistance_comm] at hu
  rw [← rankDistance_mul_right ((pmatHom k).toHomUnits (C.perm S i))⁻¹, mul_inv_cancel_right]
  refine hu.trans ?_
  gcongr
  exact Finset.card_le_univ _

end

end B0190.Statements.Diagram
