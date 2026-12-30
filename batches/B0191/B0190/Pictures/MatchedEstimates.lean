module

public import B0190.Pictures.MatchedLabels

@[expose] public section

namespace B0190.Statements.Diagram

noncomputable section

open scoped Classical
open CutStep FiniteReadings

variable {α k : Type*} [Field k] {P : Presentation α} {G : α → Type*} {a : List α}
  {V : Type} [Fintype V] [DecidableEq V] {M N D : ℕ} {E : Finset (Diagram P G a a)}
  {A : RuleModel P V N M} {p : ((x : α) × G x) → Equiv.Perm V}
  {hn : ∀ r, P.lhs r ≠ [] ∧ P.rhs r ≠ []} (R : FiniteReadings E A p hn D)
  {ρ : ((x : α) × G x) → GL V k} {Δ Γ : E}
  {S T : Finset (Fin Δ.val.cells)} {i : Fin Δ.val.cells}
  {U W : Finset (Fin Γ.val.cells)} {j : Fin Γ.val.cells}
  (h : Δ.val.CutStep S i T) (g : Γ.val.CutStep U j W)
  {e : Δ.val.Frontier S ≃ Γ.val.Frontier U} {b : Δ.val.Frontier S → GL V k}
  {H : Δ.val.Edge → Γ.val.Edge → GL V k → Prop} {δ : ℝ}
  (hm : Matched e b H) (hc : MatchesCell H ρ δ i j)

include hm hc in
theorem Matched.corresponds (r : Δ.val.Crossing S T ≃ Γ.val.Crossing U W)
    (hr : ∀ w, e (h.remaining w) = g.remaining (r w)) :
    Corresponds (Δ := Δ) (Γ := Γ) h g e (h.nextEquiv g hc.rule r) := by
  refine ⟨hc.rule, fun _ _ he => Matched.input h g hm hc he, ?_, ?_⟩
  · intro t u he
    unfold nextEquiv
    rw [Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.trans_apply,
      Equiv.sumCongr_apply, Sum.map_inl]
    exact congrArg (fun v => g.outputs g (.inl v)) (Fin.ext he)
  · intro z
    obtain ⟨w, rfl⟩ := r.surjective z
    exact ⟨w, hr w, h.nextEquiv_old g _ _ w⟩

include hm hc g in
theorem Matched.label_bound (hδ : 0 ≤ δ) (w : Δ.val.Frontier S) :
    (((b w * Γ.val.incomingFamily ρ U (some j) (e w)).val -
      (Δ.val.incomingFamily ρ S (some i) w * h.previous (h.nextFamily b) w).val).rank : ℝ) ≤
        δ * Fintype.card V := by
  have he := Matched.incident h g hm hc w
  by_cases hw : (Δ.val.edge w.val).val.1 = some i
  · have hh := (hc.incoming _ _ _ (hm w) (he.mp hw)).2
    rw [incomingFamily, incomingFamily, ite_eq_left (he.mp hw), ite_eq_left hw,
      previous, dite_eq_left hw, mul_one]
    exact hh
  · have hh : h.previous (h.nextFamily b) w = b w := by
      obtain ⟨z, rfl⟩ := (h.remaining_iff w).mp hw
      rw [previous, dite_eq_right hw]
      exact h.nextFamily_old b z
    rw [hh, incomingFamily, incomingFamily, ite_eq_right (mt he.mpr hw), ite_eq_right hw,
      mul_one, one_mul, sub_self, Matrix.rank_zero, Nat.cast_zero]
    positivity

include hm hc in
include h g in
theorem Matched.advance [Nonempty V] [NeZero N] (hδ : 0 ≤ δ) :
    ∃ (f : Δ.val.Frontier T ≃ Γ.val.Frontier W) (c : Δ.val.Frontier T → GL V k),
      Matched f c H ∧ rankDistance
        (R.matrixStep ρ Δ S i * R.connection Δ Γ f c)
        (R.connection Δ Γ e b * R.matrixStep ρ Γ U j) ≤ stepBound Δ.val M D δ := by
  obtain ⟨r, hr⟩ := h.exists_equiv_remaining g e (Matched.incident h g hm hc)
  refine ⟨_, _, Matched.next h g hm hc r hr, ?_⟩
  exact R.step_distance ρ (Matched.corresponds (Δ := Δ) (Γ := Γ) h g hm hc r hr)
    b _ (h.nextFamily_new b) (Matched.label_bound (Δ := Δ) (Γ := Γ) h g hm hc hδ) hδ

end

end B0190.Statements.Diagram
