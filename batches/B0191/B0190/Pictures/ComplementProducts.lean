module

public import B0190.Pictures.ComplementMatrices

@[expose] public section

namespace B0190.Statements.Diagram

noncomputable section

open scoped Classical
open CutStep

variable {α I k : Type*} [Field k] {P : Presentation α} {G : α → Type*} {a b : List α}
  {Δ : Diagram P G a b} {i : Fin Δ.cells} {S T : Finset (Fin Δ.cells)}
  {M D N : ℕ} [Fintype I] {d : I → Fin (M + 1) → ℕ}
  {V : Type} [Fintype V] [DecidableEq V]
  {B : ∀ i, Δ.CellTable (V × Fin N) d N i} (C : CutPermutations B D)
  (h : Δ.CutStep S i T)

theorem rankDistance_mul (x y z w : GL (Fin D) k) :
    rankDistance (x * y) (z * w) ≤ rankDistance x z + rankDistance y w := by
  apply le_trans (rankDistance_triangle _ (z * y) _)
  rw [rankDistance_mul_right, rankDistance_mul_left]

theorem CutPermutations.transport_family (U : Finset (Site (P.sourceWord a Δ.rule)))
    (f : Site (P.sourceWord a Δ.rule) → GL V k)
    (hu : ∀ w ∈ U, (∀ j, w.val.1 = some j → j ∈ S) ∧
      ∀ j, (Δ.edge w).val.1 = some j → j ∉ T) :
    let a := fun R => edgeRepresentation (C.index R) (fun w => if w.val ∈ U then f w.val else 1)
    let σ := C.perm S i
    rankDistance (a S) ((pmatHom k).toHomUnits σ * a T * (pmatHom k).toHomUnits σ⁻¹) ≤
      U.card * ((C.forbidden h).card : ℝ) := by
  let σ := C.perm S i
  let π := (pmatHom k).toHomUnits σ
  let a (U : Finset (Site (P.sourceWord a Δ.rule))) R :=
    edgeRepresentation (C.index R) (fun w => if w.val ∈ U then f w.val else 1)
  change rankDistance (a U S) (π * a U T * (pmatHom k).toHomUnits σ⁻¹) ≤ _
  rw [map_inv]
  change rankDistance (a U S) (π * a U T * π⁻¹) ≤ _
  induction U using Finset.induction_on with
  | empty =>
    have he (R) : a ∅ R = 1 := by
      unfold a
      convert map_one (edgeRepresentation (k := k) (C.index R)) using 2
      funext w
      simp
    rw [he, he, mul_one, mul_inv_cancel]
    simp [rankDistance]
  | @insert w U hw ih =>
    let t : Δ.Crossing S T := ⟨w, hu _ (Finset.mem_insert_self _ _)⟩
    let j := h.inputs h.ready (.inr t)
    let r := h.outputs h (.inr t)
    have aux (R) (u : Δ.Frontier R) (he : u.val = w) :
        a (insert w U) R = a U R * coordinateMatrix (C.index R) u (f w) := by
      unfold a
      rw [coordinateMatrix_eq, ← map_mul]
      congr 1
      funext v
      by_cases hv : v = u
      · subst v
        simp [he, hw]
      · have hv' : v.val ≠ w := fun hh => hv (Subtype.ext (hh.trans he.symm))
        simp [hv, hv']
    rw [aux S j rfl, aux T r rfl, Finset.card_insert_of_notMem hw, Nat.cast_add, Nat.cast_one,
      add_mul, one_mul]
    have he := C.transport h t (f w)
    dsimp only at he
    rw [map_inv] at he
    have hh := rankDistance_mul (a U S) (coordinateMatrix (C.index S) j (f w))
      (π * a U T * π⁻¹) (π * coordinateMatrix (C.index T) r (f w) * π⁻¹)
    have ht := hh.trans (add_le_add (ih (fun v hv => hu _ (Finset.mem_insert_of_mem hv))) he)
    simp only [mul_assoc, inv_mul_cancel_left] at ht
    rw [mul_assoc π, mul_assoc (a U T)]
    exact ht

end

end B0190.Statements.Diagram
