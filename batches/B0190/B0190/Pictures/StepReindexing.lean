module

public import B0190.Pictures.StepEquations
public import B0190.Pictures.IsomorphismEstimate

@[expose] public section

namespace B0190.Statements.Diagram

noncomputable section

open scoped Classical
open CutStep

variable {α k : Type*} [Field k] {P : Presentation α} {G : α → Type*} {a : List α}
  {V : Type} [Fintype V] {M N D : ℕ} {E : Finset (Diagram P G a a)}
  {A : RuleModel P V N M} {hn : ∀ r, P.lhs r ≠ [] ∧ P.rhs r ≠ []}
  {Δ Γ : E}
  {S T : Finset (Fin Δ.val.cells)} {i : Fin Δ.val.cells}
  {U W : Finset (Fin Γ.val.cells)} {j : Fin Γ.val.cells}
  {h : Δ.val.CutStep S i T} {g : Γ.val.CutStep U j W}
  {e : Δ.val.Frontier S ≃ Γ.val.Frontier U} {f : Δ.val.Frontier T ≃ Γ.val.Frontier W}

structure Corresponds (h : Δ.val.CutStep S i T) (g : Γ.val.CutStep U j W)
    (e : Δ.val.Frontier S ≃ Γ.val.Frontier U) (f : Δ.val.Frontier T ≃ Γ.val.Frontier W) : Prop where
  rule : Δ.val.rule i = Γ.val.rule j
  input : ∀ t r, Fin.val t = Fin.val r →
    e (h.inputs h.ready (.inl t)) = g.inputs g.ready (.inl r)
  output : ∀ t r, Fin.val t = Fin.val r →
    f (h.outputs h (.inl t)) = g.outputs g (.inl r)
  other : ∀ z, ∃ w, e (h.inputs h.ready (.inr w)) = g.inputs g.ready (.inr z) ∧
    f (h.outputs h (.inr w)) = g.outputs g (.inr z)

namespace FiniteReadings

variable (R : FiniteReadings E A 1 hn D)

def changeCut (Δ Γ : E) {S : Finset (Fin Δ.val.cells)} {U : Finset (Fin Γ.val.cells)}
    (e : Δ.val.Frontier S ≃ Γ.val.Frontier U) : Equiv.Perm (Fin D) :=
  reindexEdges ((R.cuts Δ).index S) ((R.cuts Γ).index U) e

theorem passage_reindex (he : Corresponds (Δ := Δ) (Γ := Γ) h g e f)
    {x y : Fin D} (hp : R.Passage h x y) :
    R.Passage g ((R.changeCut Δ Γ e)⁻¹ x) ((R.changeCut Δ Γ f)⁻¹ y) := by
  let r := R.changeCut Δ Γ e
  let t := R.changeCut Δ Γ f
  obtain ⟨h₁, h₂, h₃⟩ := (reindexEdges_eq ((R.cuts Δ).index S) ((R.cuts Γ).index U)
    e x (r⁻¹ x)).mp (r.apply_symm_apply x).symm
  obtain ⟨k₁, k₂, k₃⟩ := (reindexEdges_eq ((R.cuts Δ).index T) ((R.cuts Γ).index W)
    f y (t⁻¹ y)).mp (t.apply_symm_apply y).symm
  obtain ⟨ht, hs, hc⟩ := hp
  refine ⟨?_, ?_, h₃.symm.trans (hc.trans k₃)⟩
  · unfold CutPermutations.state at ht ⊢
    rw [h₂, k₂] at ht
    refine ht.transport he.rule ?_ ?_ ?_
    · funext a
      exact Prod.ext (Subtype.ext (congrArg Prod.fst he.rule)) rfl
    · intro a b hab
      exact (h₁ _).trans (congrArg _ (he.input a b hab))
    · intro a b hab
      exact (k₁ _).trans (congrArg _ (he.output a b hab))
  · intro z
    obtain ⟨w, hw, hw'⟩ := he.other z
    have hu := h₁ (h.inputs h.ready (.inr w))
    have hv := k₁ (h.outputs h (.inr w))
    rw [hw] at hu
    rw [hw'] at hv
    exact hu.symm.trans ((hs w).trans hv)

theorem reindex_distance [NeZero N] [Nonempty V]
    (he : Corresponds (Δ := Δ) (Γ := Γ) h g e f) :
    rankDistance
      ((pmatHom k).toHomUnits ((R.cuts Δ).perm S i) * (pmatHom k).toHomUnits (R.changeCut Δ Γ f))
      ((pmatHom k).toHomUnits (R.changeCut Δ Γ e) * (pmatHom k).toHomUnits ((R.cuts Γ).perm U j)) ≤
      1 / (M + 1 : ℝ) * D := by
  let σ := (R.cuts Δ).perm S i * R.changeCut Δ Γ f
  let τ := R.changeCut Δ Γ e * (R.cuts Γ).perm U j
  let C := R.cuts Δ
  have hh : B0062.hammingDist τ σ ≤ (C.forbidden h).card := by
    rw [hammingDist_inverse]
    apply Finset.card_le_card
    intro x hx
    by_contra ht
    have hu := R.passage_reindex he (R.passage h ht)
    apply (Finset.mem_filter.mp hx).2
    unfold τ σ
    rw [mul_inv_rev, mul_inv_rev, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
    exact hu.eq
  rw [← map_mul, ← map_mul, div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
  have hb := (B0062.rank_pmat_sub_le (k := k) τ σ).trans hh
  unfold rankDistance
  exact_mod_cast (Nat.mul_le_mul_right (M + 1) hb).trans (C.card_forbidden h (R.common Δ S)).le

end FiniteReadings

end

end B0190.Statements.Diagram
