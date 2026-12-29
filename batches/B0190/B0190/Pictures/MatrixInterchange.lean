module

public import B0190.Pictures.ComplementProducts

@[expose] public section

namespace B0190.Statements.Diagram.FiniteReadings

noncomputable section

open scoped Classical
open CutStep

variable {α k : Type*} [Field k] {P : Presentation α} {G : α → Type*} {a : List α}
  {V : Type} [Fintype V] [DecidableEq V] {M N D : ℕ} {E : Finset (Diagram P G a a)}
  {A : RuleModel P V N M} {p : ((x : α) × G x) → Equiv.Perm V}
  {hn : ∀ r, P.lhs r ≠ [] ∧ P.rhs r ≠ []} (R : FiniteReadings E A p hn D)
  (ρ : ((x : α) × G x) → GL V k) (Δ : E)
  {S : Finset (Fin Δ.val.cells)} {i j : Fin Δ.val.cells}

theorem edgeCorrection_comm (i j : Fin Δ.val.cells) :
    Commute (R.edgeCorrection ρ Δ S (some i)) (R.edgeCorrection ρ Δ S (some j)) := by
  unfold edgeCorrection
  apply Commute.map
  show _ * _ = _ * _
  funext w
  simp only [Pi.mul_apply]
  split_ifs <;> simp

variable [Nonempty V] [NeZero N]

theorem edgeCorrection_transport (hs : Δ.val.IsCut S)
    (hi : Δ.val.Ready S i) (hj : Δ.val.Ready S j) (hij : i ≠ j) :
    let σ := (pmatHom k).toHomUnits ((R.cuts Δ).perm S i)
    rankDistance (σ * (R.edgeCorrection ρ Δ (insert i S) (some j))⁻¹)
      ((R.edgeCorrection ρ Δ S (some j))⁻¹ * σ) ≤
        Fintype.card Δ.val.Edge * (1 / (M + 1 : ℝ)) * D := by
  let U := Finset.univ.filter fun w : Δ.val.Edge => (Δ.val.edge w).val.1 = some j
  have hh (w) (hw : w ∈ U) :
      (∀ r, w.val.1 = some r → r ∈ S) ∧
        ∀ r, (Δ.val.edge w).val.1 = some r → r ∉ insert i S := by
    have ht := (Finset.mem_filter.mp hw).2
    refine ⟨fun r hr => hj.2 w r hr ht, ?_⟩
    intro r hr
    rw [Option.some.inj (hr.symm.trans ht)]
    exact (hj.insert_of_ne hij.symm).1
  let f (w : Δ.val.Edge) := correction (p (Δ.val.label w)) (ρ (Δ.val.label w))
  let C := R.cuts Δ
  have h : Δ.val.CutStep S i (insert i S) := ⟨hs, hi, rfl⟩
  have ht := C.transport_family h U f hh
  have he (T : Finset (Fin Δ.val.cells)) :
      edgeRepresentation (C.index T) (fun w => if w.val ∈ U then f w.val else 1) =
        R.edgeCorrection ρ Δ T (some j) := by
    unfold edgeCorrection
    congr 1
    funext w
    simp [U, f]
  dsimp only at ht ⊢
  rw [he, he, map_inv] at ht
  have hc : ((C.forbidden h).card : ℝ) = 1 / (M + 1 : ℝ) * D := by
    rw [div_mul_eq_mul_div, one_mul, eq_div_iff (by positivity)]
    exact_mod_cast C.card_forbidden h (R.common Δ S)
  rw [hc, ← mul_assoc] at ht
  let σ := (pmatHom k).toHomUnits (C.perm S i)
  have he' := rankDistance_mul_right σ
    (R.edgeCorrection ρ Δ S (some j))⁻¹
    (σ * R.edgeCorrection ρ Δ (insert i S) (some j) * σ⁻¹)⁻¹
  rw [rankDistance_inv, mul_inv_rev, mul_inv_rev, inv_inv, mul_assoc σ,
    mul_assoc σ, inv_mul_cancel_right] at he'
  rw [rankDistance_comm]
  rw [← mul_assoc σ] at he'
  refine he'.le.trans (ht.trans ?_)
  gcongr
  exact Finset.card_le_univ _

end

end B0190.Statements.Diagram.FiniteReadings
