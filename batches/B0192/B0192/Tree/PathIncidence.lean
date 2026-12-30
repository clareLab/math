module

public import B0192.Tree.EdgeTransporters

@[expose] public section

namespace B0192.TreeAction

open SimpleGraph

universe u

variable {P : Type u} [Group P] {T : TreeAction P} {w : P} {o : T.V}
  (p : T.graph.Walk o (w • o))

def coversEdge (L : List (Sym2 T.V)) (g : P) (e : Sym2 T.V) : Prop :=
  T.translateEdge g⁻¹ e ∈ L

theorem coversEdge_coset {L : List (Sym2 T.V)} {a b : P} {e : Sym2 T.V}
    (ha : coversEdge (T := T) L a e) (hb : coversEdge (T := T) L b e) :
    (↑a : P ⧸ T.pathSubgroup w L) = ↑b := by
  apply QuotientGroup.eq.mpr
  apply Subgroup.subset_closure
  apply Set.mem_insert_of_mem
  refine ⟨_, hb, ?_⟩
  rw [← T.translateEdge_mul, mul_inv_cancel_right]
  exact ha

abbrev PathVertex (T : TreeAction P) (w : P) (L : List (Sym2 T.V)) :=
  T.V ⊕ (P ⧸ T.pathSubgroup w L)

def incidenceGraph : SimpleGraph (T.PathVertex w p.edges) where
  Adj a b :=
    (∃ x y, T.graph.Adj x y ∧ (¬ ∃ g, coversEdge (T := T) p.edges g s(x, y)) ∧
      a = .inl x ∧ b = .inl y) ∨
    ∃ (g : P) (x : T.V), x ∈ p.support ∧
      ((a = .inl (g • x) ∧ b = .inr ↑g) ∨ (b = .inl (g • x) ∧ a = .inr ↑g))
  symm := by
    constructor
    rintro a b (⟨x, y, h, hn, rfl, rfl⟩ | ⟨g, x, hx, h⟩)
    · exact Or.inl ⟨y, x, h.symm, by rwa [Sym2.eq_swap], rfl, rfl⟩
    exact Or.inr ⟨g, x, hx, h.symm⟩
  loopless := by
    constructor
    rintro a (⟨x, y, h, _, rfl, he⟩ | ⟨_, _, _, ⟨rfl, he⟩ | ⟨rfl, he⟩⟩)
    · exact h.ne (Sum.inl.inj he)
    · cases he
    cases he

theorem incidenceGraph_connected : (incidenceGraph (T := T) (w := w) p).Connected := by
  let Γ := incidenceGraph (T := T) (w := w) p
  have hc (g : P) (x : T.V) (hx : x ∈ p.support) :
      Γ.Reachable (.inl (g • x)) (.inr ↑g) :=
    Adj.reachable (show Γ.Adj _ _ from Or.inr ⟨g, x, hx, Or.inl ⟨rfl, rfl⟩⟩)
  have he (x y : T.V) (h : T.graph.Adj x y) : Γ.Reachable (.inl x) (.inl y) := by
    by_cases hm : ∃ g, coversEdge (T := T) p.edges g s(x, y)
    · obtain ⟨g, hg⟩ := hm
      change s(g⁻¹ • x, g⁻¹ • y) ∈ p.edges at hg
      have hh := (hc g _ (p.fst_mem_support_of_mem_edges hg)).trans
        (hc g _ (p.snd_mem_support_of_mem_edges hg)).symm
      rwa [smul_inv_smul, smul_inv_smul] at hh
    exact Adj.reachable (show Γ.Adj _ _ from Or.inl ⟨x, y, h, hm, rfl, rfl⟩)
  have hw (x y : T.V) (q : T.graph.Walk x y) : Γ.Reachable (.inl x) (.inl y) := by
    induction q with
    | nil => exact .refl _
    | cons h _ ih => exact (he _ _ h).trans ih
  have hall (z) : Γ.Reachable (.inl o) z := by
    rcases z with z | z
    · exact hw o z (T.path o z)
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective z
    exact (hw o _ (T.path o (g • o))).trans (hc g o p.start_mem_support)
  exact { preconnected := fun x y => (hall x).symm.trans (hall y)
          nonempty := ⟨.inl o⟩ }

theorem constant_on_support {V : Type u} {Γ : SimpleGraph V} {x y : V}
    (q : Γ.Walk x y) (f : V → ℤ) (hf : ∀ a b, s(a, b) ∈ q.edges → f a = f b) :
    ∀ z ∈ q.support, f z = f x := by
  induction q with
  | nil => simp
  | @cons a b c h q ih =>
    intro z hz
    rw [Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | hz
    · rfl
    exact (ih (fun v t ht => hf v t (by rw [Walk.edges_cons]; exact List.mem_cons_of_mem _ ht))
      z hz).trans (hf a b (by simp)).symm

theorem constant_on_pathSubgroup (f : P → T.V → ℤ)
    (hf : ∀ g, ∀ x ∈ p.support, f g x = f g o)
    (he : ∀ g, ∀ a ∈ T.pathSubgroup w p.edges, ∀ x, f (g * a) x = f g (a • x)) :
    ∀ a ∈ T.pathSubgroup w p.edges, ∀ g, f (g * a) o = f g o := by
  intro a ha
  change a ∈ Subgroup.closure _ at ha
  induction ha using Subgroup.closure_induction with
  | mem a h =>
    intro g
    have hh := he g a (Subgroup.subset_closure h)
    rcases h with rfl | ⟨e, hm, hn⟩
    · exact (hh o).trans (hf g _ p.end_mem_support)
    induction e using Sym2.inductionOn with
    | _ v z =>
      change s(a • v, a • z) ∈ p.edges at hn
      rw [← hf (g * a) v (p.fst_mem_support_of_mem_edges hm), hh]
      exact hf g _ (p.fst_mem_support_of_mem_edges hn)
  | one => simp
  | mul a b _ _ ha hb => intro g; rw [← mul_assoc, hb, ha]
  | inv a _ ha => intro g; simpa using (ha (g * a⁻¹)).symm

end B0192.TreeAction
