module

public import B0190.Pictures.MatrixTransfer

@[expose] public section

namespace B0190.Statements.Diagram.FiniteReadings

noncomputable section

open scoped Classical
open CutStep

variable {α k : Type*} [Field k] {P : Presentation α} {G : α → Type*} {a : List α}
  {V : Type} [Fintype V] [DecidableEq V] {M N D : ℕ} {E : Finset (Diagram P G a a)}
  {A : RuleModel P V N M} {p : ((x : α) × G x) → Equiv.Perm V}
  {hn : ∀ r, P.lhs r ≠ [] ∧ P.rhs r ≠ []} (R : FiniteReadings E A p hn D)
  (ρ : ((x : α) × G x) → GL V k) {Δ Γ : E}
  {S T : Finset (Fin Δ.val.cells)} {i : Fin Δ.val.cells}
  {U W : Finset (Fin Γ.val.cells)} {j : Fin Γ.val.cells}
  {h : Δ.val.CutStep S i T} {g : Γ.val.CutStep U j W}
  {e : Δ.val.Frontier S ≃ Γ.val.Frontier U} {f : Δ.val.Frontier T ≃ Γ.val.Frontier W}
  {δ : ℝ}

def connection (Δ Γ : E) {S : Finset (Fin Δ.val.cells)} {U : Finset (Fin Γ.val.cells)}
    (e : Δ.val.Frontier S ≃ Γ.val.Frontier U) (b : Δ.val.Frontier S → GL V k) :=
  edgeRepresentation ((R.cuts Δ).index S) b * (pmatHom k).toHomUnits
    (R.unlabelled.changeCut Δ Γ e)

def stepBound (Δ : Diagram P G a a) (M D : ℕ) (δ : ℝ) :=
  Fintype.card Δ.Edge * (1 / (M + 1 : ℝ) * D) +
    (1 / (M + 1 : ℝ) * D + Fintype.card Δ.Edge * (δ * D))

private theorem square {L P Q F G H J K X Y Z : GL (Fin D) k} {a b c : ℝ}
    (h₁ : rankDistance (P * F) (G * P) ≤ a)
    (h₂ : rankDistance (P * H) (J * Q) ≤ b)
    (h₃ : rankDistance (L * G) (K * X) ≤ c) (h₄ : X * J = J * Y)
    (h₅ : Z = K * J) :
    rankDistance (L * P * (F * H)) (Z * (Y * Q)) ≤ a + (b + c) := by
  subst Z
  calc
    _ ≤ rankDistance (L * P * (F * H)) (L * (G * P) * H) +
        rankDistance (L * (G * P) * H) (K * J * (Y * Q)) := rankDistance_triangle _ _ _
    _ ≤ a + (b + c) := by
      apply add_le_add
      · rw [← mul_assoc, mul_assoc L P, rankDistance_mul_right, rankDistance_mul_left]
        exact h₁
      · rw [← mul_assoc L G, mul_assoc (L * G)]
        refine (rankDistance_triangle _ (L * G * (J * Q)) _).trans (add_le_add ?_ ?_)
        · rw [rankDistance_mul_left]
          exact h₂
        · rw [← mul_assoc, ← mul_assoc, mul_assoc K J, ← h₄, ← mul_assoc K X,
            rankDistance_mul_right, rankDistance_mul_right]
          exact h₃

theorem step_distance [Nonempty V] [NeZero N] (he : Corresponds (Δ := Δ) (Γ := Γ) h g e f)
    (b : Δ.val.Frontier S → GL V k) (c : Δ.val.Frontier T → GL V k)
    (hc : ∀ w : Δ.val.Frontier T, w.val.val.1 = some i → c w = 1)
    (hd : ∀ w, (((b w * Γ.val.incomingFamily ρ U (some j) (e w)).val -
      (Δ.val.incomingFamily ρ S (some i) w * h.previous c w).val).rank : ℝ) ≤
        δ * Fintype.card V) (hδ : 0 ≤ δ) :
    rankDistance (R.matrixStep ρ Δ S i * R.connection Δ Γ f c)
      (R.connection Δ Γ e b * R.matrixStep ρ Γ U j) ≤ stepBound Δ.val M D δ := by
  let C := R.unlabelled.cuts Δ
  let Y := Γ.val.incomingFamily ρ U (some j)
  let X := Δ.val.incomingFamily ρ S (some i)
  have ht := C.transfer h c hc
  have hh : ((C.forbidden h).card : ℝ) = 1 / (M + 1 : ℝ) * D := by
    rw [div_mul_eq_mul_div, one_mul, eq_div_iff (by positivity)]
    exact_mod_cast C.card_forbidden h (R.common Δ S)
  rw [hh] at ht
  have h₃ := edgeRepresentation_distance (C.index S) (X * h.previous c) (b * (Y ∘ e)) hd
  rw [map_mul, map_mul] at h₃
  have hle : Fintype.card (Δ.val.Frontier S) ≤ Fintype.card Δ.val.Edge :=
    Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  have h₃' := h₃.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hle)
    (mul_nonneg hδ (Nat.cast_nonneg D)))
  have h₄ := edgeRepresentation_reindex (C.index S) ((R.cuts Γ).index U) e Y
  rw [matrixStep_eq, matrixStep_eq]
  exact square ht (R.unlabelled.reindex_distance he) h₃' h₄ rfl

end

end B0190.Statements.Diagram.FiniteReadings
