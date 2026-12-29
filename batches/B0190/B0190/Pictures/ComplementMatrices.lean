module

public import B0190.Pictures.ConfigurationUpdates
public import B0190.Pictures.PathCounts

@[expose] public section

namespace B0190.Statements.Diagram

noncomputable section

open scoped Classical
open CutStep

variable {α I k : Type*} [Field k] {P : Presentation α} {G : α → Type*} {a b : List α}
  {Δ : Diagram P G a b} {i : Fin Δ.cells} {S T : Finset (Fin Δ.cells)}
  {M D N : ℕ} [Fintype I] {d : I → Fin (M + 1) → ℕ}

section

variable {V : Type} [Fintype V] {A : Δ.CellTable (V × Fin N) d N i}
  (h : Δ.CutStep S i T)
  {F : Configurations d (Assignments Δ (V × Fin N) S) D ≃
    Configurations d (Assignments Δ (V × Fin N) T) D}

theorem CutStep.update (hf : h.Realizes A.factor A.input A.output A.source A.target F)
    (w : Δ.Crossing S T) (p : Configurations d (Assignments Δ (V × Fin N) S) D)
    (he : (p.1.2 (A.selected h p.1.1)).1 ≠ A.excluded) :
    let j := h.inputs h.ready (.inr w)
    let k := h.outputs h (.inr w)
    (F p).1.1 k = p.1.1 j ∧
      ∀ v, F (updateConfiguration p j v) = updateConfiguration (F p) k v := by
  let e := splitCoordinates (h.inputs h.ready) A.input
  let q := e.symm p.1.1
  obtain ⟨l, hl⟩ := A.covers q.1 q.2.1 (p.1.2 (A.factor q.1)) he
  have hx : p.1.1 = e (q.1, (A.source q.1 l).1, q.2.2) := by
    rw [show (A.source q.1 l).1 = q.2.1 from congrArg Prod.fst hl]
    exact (e.apply_symm_apply _).symm
  have hh := (congrArg Prod.snd hl).symm
  obtain ⟨hy, ht, hc⟩ := hf q.1 l q.2.2 p hx hh
  unfold e at hx
  constructor
  · rw [hy, hx, splitCoordinates_right, splitCoordinates_right]
  · intro v
    let j := h.inputs h.ready (.inr w)
    obtain ⟨hy', ht', hc'⟩ := hf q.1 l (updateValue q.2.2 w v)
      (updateConfiguration p j v) (by
        change updateValue p.1.1 _ _ = _
        rw [hx]
        exact updateValue_split w _ _ _ _ _ _) hh
    refine copies_ext D _ _ (Prod.ext (hy'.trans ?_) (ht'.trans ht.symm)) (hc'.trans hc.symm)
    change _ = updateValue (F p).1.1 _ _
    rw [hy]
    exact (updateValue_split w _ _ _ _ _ _).symm

variable [DecidableEq V] {B : ∀ i, Δ.CellTable (V × Fin N) d N i}
  (C : CutPermutations B D)

private theorem transport_aux {J K : Type} [Fintype J] [DecidableEq J] [Fintype K]
    [DecidableEq K] (a : Configurations d (J → V × Fin N) D ≃ Fin D)
    (b : Configurations d (K → V × Fin N) D ≃ Fin D) (j : J) (r : K)
    (X : GL V k) (σ : Equiv.Perm (Fin D)) (E : Finset (Fin D))
    (he : ∀ x ∉ E, (localCoordinates b r (σ⁻¹ x)).1 = (localCoordinates a j x).1 ∧
      ∀ v, σ⁻¹ (replaceCoordinate (localCoordinates a j) x v) =
        replaceCoordinate (localCoordinates b r) (σ⁻¹ x) v) :
    rankDistance (coordinateMatrix a j X)
      ((pmatHom _).toHomUnits σ * coordinateMatrix b r X *
        (pmatHom _).toHomUnits σ⁻¹) ≤ E.card := by
  have hh := rankDistance_transport (localCoordinates a j) (localCoordinates b r) X σ⁻¹ E he
  rw [inv_inv] at hh
  exact hh

theorem CutPermutations.transport (w : Δ.Crossing S T) (X : GL V k) :
    let j := h.inputs h.ready (.inr w)
    let k := h.outputs h (.inr w)
    let σ := C.perm S i
    rankDistance (coordinateMatrix (C.index S) j X)
      ((pmatHom _).toHomUnits σ * coordinateMatrix (C.index T) k X *
        (pmatHom _).toHomUnits σ⁻¹) ≤ (C.forbidden h).card := by
  let j := h.inputs h.ready (.inr w)
  let r := h.outputs h (.inr w)
  let σ := C.perm S i
  obtain ⟨F, hf, he⟩ := C.action h
  apply transport_aux (C.index S) (C.index T) j r X σ (C.forbidden h)
  intro x hx
  obtain ⟨p, rfl⟩ := (C.index S).surjective x
  have hn : (p.1.2 ((B i).selected h p.1.1)).1 ≠ (B i).excluded := by
    intro ht
    apply hx
    simp only [forbidden, Finset.mem_filter, Finset.mem_univ, true_and, state,
      Equiv.symm_apply_apply]
    erw [Equiv.symm_apply_apply]
    exact ht
  obtain ⟨h₁, h₂⟩ := h.update hf w p hn
  have hu : σ⁻¹ (C.index S p) = C.index T (F p) := he p
  rw [hu]
  constructor
  · change (((C.index T).symm (C.index T (F p))).1.1 r).1 =
      (((C.index S).symm (C.index S p)).1.1 j).1
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    exact congrArg Prod.fst h₁
  · intro v
    rw [replaceCoordinate_eq, replaceCoordinate_eq, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    exact (he _).trans (congrArg (C.index T) (h₂ v))

end

end

end B0190.Statements.Diagram
