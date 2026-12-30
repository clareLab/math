module

public import B0192.Tree.PathIncidence

public section

namespace B0192.TreeAction

open SimpleGraph

universe u

variable {P : Type u} [Group P] {T : TreeAction P} {w : P} {o : T.V}
  (p : T.graph.Walk o (w • o))

theorem incidence_potential (E : T.PathVertex w p.edges → T.PathVertex w p.edges → ℤ)
    (hE : ∀ a b, E b a = -E a b) :
    ∃ F : T.PathVertex w p.edges → ℤ,
      ∀ a b, (incidenceGraph (T := T) (w := w) p).Adj a b → F b - F a = E a b := by
  classical
  let J := T.pathSubgroup w p.edges
  let S (e) := {g | coversEdge (T := T) p.edges g e}
  let c (g : P) (x : T.V) := E (.inl x) (.inr ↑g)
  let d (x y : T.V) := if h : (S s(x, y)).Nonempty then c h.some x - c h.some y
    else E (.inl x) (.inl y)
  have hd (x y : T.V) (_ : T.graph.Adj x y) : d y x = -d x y := by
    unfold d
    rw [Sym2.eq_swap (a := y) (b := x)]
    split
    · omega
    exact hE _ _
  obtain ⟨f, hf⟩ := exists_potential_of_isTree T.isTree d hd
  let B (g : P) (x : T.V) := f (g • x) + c g (g • x)
  have hb (g : P) : ∀ x ∈ p.support, B g x = B g o := by
    apply constant_on_support p
    intro x y he
    have hg : g ∈ S s(g • x, g • y) := by
      change s(g⁻¹ • g • x, g⁻¹ • g • y) ∈ p.edges
      rwa [inv_smul_smul, inv_smul_smul]
    have hn : (S s(g • x, g • y)).Nonempty := ⟨g, hg⟩
    have heq : (↑hn.some : P ⧸ J) = ↑g := coversEdge_coset (T := T) hn.some_mem hg
    have h := hf _ _ (T.map_adj g (show T.graph.Adj x y from p.edges_subset_edgeSet he))
    have hu : c hn.some = c g := by unfold c; rw [heq]
    unfold d at h
    rw [dite_eq_left hn, hu] at h
    unfold B
    omega
  have hc : ∀ a ∈ J, ∀ g, B (g * a) o = B g o := by
    apply constant_on_pathSubgroup (T := T) (w := w) p B hb
    intro g a ha x
    unfold B c
    rw [mul_smul, QuotientGroup.mk_mul_of_mem g ha]
  let F : T.PathVertex w p.edges → ℤ := Sum.elim f (fun z => B z.out o)
  have hi (g : P) (x) (hx : x ∈ p.support) :
      F (.inr ↑g) - F (.inl (g • x)) = E (.inl (g • x)) (.inr ↑g) := by
    obtain ⟨a, ha⟩ := QuotientGroup.mk_out_eq_mul (s := J) g
    change B (↑g : P ⧸ J).out o - f (g • x) = c g (g • x)
    rw [ha, hc _ a.2, ← hb g x hx]
    exact add_sub_cancel_left _ _
  refine ⟨F, ?_⟩
  rintro a b (⟨x, y, h, hn, rfl, rfl⟩ | ⟨g, x, hx, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
  · exact (hf x y h).trans (dite_eq_right (show ¬ (S s(x, y)).Nonempty from hn))
  · exact hi g x hx
  rw [hE, ← hi g x hx, neg_sub]

theorem acyclic_of_potential {V : Type u} (Γ : SimpleGraph V)
    (h : ∀ E : V → V → ℤ, (∀ a b, E b a = -E a b) →
      ∃ F : V → ℤ, ∀ a b, Γ.Adj a b → F b - F a = E a b) : Γ.IsAcyclic := by
  classical
  apply isAcyclic_iff_forall_adj_isBridge.mpr
  intro x y hxy
  let B (a b : V) : ℤ := if a = x ∧ b = y then 1 else 0
  obtain ⟨F, hf⟩ := h (fun a b => B a b - B b a) (fun _ _ => (neg_sub _ _).symm)
  let Δ := Γ.deleteEdges {s(x, y)}
  have he {a b} (ha : Δ.Adj a b) : F a = F b := by
    obtain ⟨hadj, hn⟩ := deleteEdges_adj.mp ha
    have hh := hf a b hadj
    have h₁ : ¬ (a = x ∧ b = y) := fun h => hn (Sym2.eq_iff.mpr (Or.inl h))
    have h₂ : ¬ (b = x ∧ a = y) := fun h => hn (Sym2.eq_iff.mpr (Or.inr h.symm))
    unfold B at hh
    rw [ite_eq_right h₁, ite_eq_right h₂, sub_self] at hh
    exact (sub_eq_zero.mp hh).symm
  have hw (a b) (q : Δ.Walk a b) : F a = F b := by
    induction q with
    | nil => rfl
    | cons h _ ih => exact (he h).trans ih
  rw [isBridge_iff]
  rintro ⟨q⟩
  have ht := hf x y hxy
  simp [B, hxy.symm.ne, hw _ _ q] at ht

theorem incidenceGraph_isTree : (incidenceGraph (T := T) (w := w) p).IsTree :=
  ⟨incidenceGraph_connected p, acyclic_of_potential _ (incidence_potential p)⟩


end B0192.TreeAction
