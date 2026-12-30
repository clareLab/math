module

public import B0190.Pictures.Colouring
public import B0190.Pictures.FiniteQuotients
public import B0190.Pictures.Tables
public import Mathlib.Algebra.Group.Units.Equiv
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

namespace B0190.Statements.Diagram

noncomputable section

universe u v w

variable {α : Type u} {P : Presentation α} {G : α → Type v} [∀ x, Group (G x)]
  {a : List α} {g : Geometry} {L : Diagram P G a a}

def localHom {H : Type*} [Group H] {z : α} (f : G z →* H) (x : α) : G x →* H := by
  classical
  exact if h : x = z then h.symm ▸ f else 1

theorem localHom_self {H : Type*} [Group H] {z : α} (f : G z →* H) : localHom f z = f := by
  simp [localHom]

def edgeAction {Q : L.Edge → Type w} [∀ s, Group (Q s)]
    (f : ∀ s, G (L.label s).1 →* Q s) (x : α) : G x →* Equiv.Perm (Σ s, Q s) where
  toFun k := Equiv.sigmaCongrRight fun s => Equiv.mulLeft (localHom (f s) x k)
  map_one' := by
    apply Equiv.ext
    rintro ⟨s, z⟩
    change Sigma.mk s (localHom (f s) x 1 * z) = Sigma.mk s z
    rw [map_one, one_mul]
  map_mul' k l := by
    apply Equiv.ext
    rintro ⟨s, z⟩
    change Sigma.mk s (localHom (f s) x (k * l) * z) =
      Sigma.mk s (localHom (f s) x k * (localHom (f s) x l * z))
    rw [map_mul, mul_assoc]

theorem edgeAction_symm {Q : L.Edge → Type w} [∀ s, Group (Q s)]
    (f : ∀ s, G (L.label s).1 →* Q s) (s : L.Edge) :
    (edgeAction (L := L) f (L.label s).1 (L.label s).2).symm ⟨s, 1⟩ =
      ⟨s, (f s (L.label s).2)⁻¹⟩ := by
  apply (edgeAction (L := L) f (L.label s).1 (L.label s).2).symm_apply_eq.mpr
  change Sigma.mk s 1 =
    Sigma.mk s (localHom (f s) (L.label s).1 (L.label s).2 * (f s (L.label s).2)⁻¹)
  rw [localHom_self, mul_inv_cancel]

theorem exists_finite_action
    (hn : ∀ r, P.lhs r ≠ [] ∧ P.rhs r ≠ []) (h : IsReducedLoop g L)
    (hl : ∀ r, (P.lhs r).length = (P.rhs r).length)
    (hr : ∀ c x, ReachableWord P g a c → x ∈ c → Group.ResiduallyFinite (G x)) :
    ∃ (V : Type v) (_ : Finite V) (_ : Inhabited V) (M : Interpretation P G V),
      M.diagramAction a (PresentedGroup.of L) ≠ 1 ∧
      ∃ U : ∀ s : L.Edge, FiniteIndexNormalSubgroup (G (L.label s).1),
        (∀ s, QuotientGroup.mk' (U s).toSubgroup (L.label s).2 = 1 ↔ (L.label s).2 = 1) ∧
        Nat.card (Fin a.length → V) =
          (∑ s, Nat.card (G (L.label s).1 ⧸ (U s).toSubgroup)) ^ a.length := by
  classical
  have hh (s : L.Edge) : Group.ResiduallyFinite (G (L.label s).1) := by
    rw [L.letter_label]
    obtain ⟨b, hb, hs⟩ := h.1 s
    exact hr b _ hb hs
  choose U hU using fun s => exists_separating_quotient (hh s) (L.label s).2
  let Q (s : L.Edge) := G (L.label s).1 ⧸ (U s).toSubgroup
  let f (s : L.Edge) : G (L.label s).1 →* Q s := QuotientGroup.mk' (U s).toSubgroup
  let ρ := edgeAction (L := L) f
  let V := Σ s, Q s
  have hw : Nonempty L.Edge := by
    by_contra he
    exact (pattern_separation hn h).1 fun z _ => (he ⟨z.2.1⟩).elim
  let : Inhabited V := ⟨⟨Classical.choice hw, 1⟩⟩
  let c : V → L.EdgeColour := fun z => (z.1, decide (z.2 ≠ 1))
  let x : L.Edge → V := fun s => ⟨s, 1⟩
  have hx (s : L.Edge) : c (x s) = (s, false) := by simp [c, x]
  have hy (s : L.Edge) :
      let z := c ((ρ (L.label s).1 (L.label s).2).symm (x s))
      z.1 = s ∧ (z.2 = false ↔ (L.label s).2 = 1) := by
    unfold ρ x
    rw [edgeAction_symm]
    simp [c, f, hU]
  obtain ⟨u, v, hc, he⟩ := coloured_of_edgeMap c x ρ hx hy
  obtain ⟨M, _, hM⟩ := hc.exists_action hn h hl ρ he
  refine ⟨V, inferInstance, inferInstance, M, hM, U, hU, ?_⟩
  let : ∀ s, Fintype (Q s) := fun _ => Fintype.ofFinite _
  change Nat.card (Fin a.length → Σ s, Q s) = (∑ s, Nat.card (Q s)) ^ a.length
  simp only [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin, Fintype.card_sigma]

end

end B0190.Statements.Diagram
