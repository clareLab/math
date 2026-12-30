module

public import B0192.Tree.QuotientFiber
public import B0192.Tree.EdgeOrbit

public section

namespace B0192.TreeAction.StabilizerQuotient

open MulAction

universe u

variable {P : Type u} [Group P] {T : TreeAction P} (D : T.StabilizerQuotient)

theorem exists_edge_equiv {x y : T.V} (h : T.graph.Adj x y) :
    ∃ B : (D.Fiber x → ℤ) ≃+ (D.Fiber y → ℤ),
      ∀ (g : P) (hx : g • x = x) (hy : g • y = y) m,
        B (D.action.act g (x := x) (y := x) hx m) =
          D.action.act g (x := y) (y := y) hy (B m) := by
  obtain ⟨e, he⟩ := D.exists_edge_bijection h
  let B : (D.Fiber x → ℤ) ≃+ (D.Fiber y → ℤ) :=
    { toFun := fun f z => f (e.symm z)
      invFun := fun f z => f (e z)
      left_inv := fun f => funext fun z => congrArg f (e.symm_apply_apply z)
      right_inv := fun f => funext fun z => congrArg f (e.apply_symm_apply z)
      map_add' := fun _ _ => rfl }
  refine ⟨B, fun g hx hy m => ?_⟩
  funext z
  change m ((D.transport g hx).symm (e.symm z)) =
    m (e.symm ((D.transport g hy).symm z))
  apply congrArg m
  apply e.injective
  apply (D.transport g hy).injective
  rw [← he g hx hy, Equiv.apply_symm_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact ((D.transport g hy).apply_symm_apply _).symm

theorem exists_stabilizer_representation (o : T.V) :
    ∃ f : P →* AddMonoid.End (D.Fiber o → ℤ),
      ∀ x, ∀ g ∈ stabilizer P x, f g = 1 ↔ g ∈ D.N x := by
  choose B hb using fun e : T.EdgeOrbit => D.exists_edge_equiv e.2.1
  let F : ∀ a : T.OrientedEdge, (D.Fiber (T.source a) → ℤ) ≃+
      (D.Fiber (T.source (T.reverse a)) → ℤ)
    | (e, false) => B e
    | (e, true) => (B e).symm
  have hr (a : T.OrientedEdge) :
      D.action.IsTranslate T.source (fun b => T.source (T.reverse b)) F (F a).symm := by
    rcases a with ⟨e, _ | _⟩
    · refine ⟨(e, true), 1, ?_, ?_, fun m => ?_⟩
      · simp [source]
      · simp [source]
      rw [FiberAction.one, FiberAction.one]
      rfl
    refine ⟨(e, false), 1, ?_, ?_, fun m => ?_⟩
    · simp [source]
    · simp [source]
    rw [FiberAction.one, FiberAction.one]
    rfl
  have hc (a : T.OrientedEdge) (g : P) (hx : g • T.source a = T.source a)
      (hy : g • T.source (T.reverse a) = T.source (T.reverse a)) (m) :
      F a (D.action.act g (x := T.source a) (y := T.source a) hx m) =
        D.action.act g (x := T.source (T.reverse a)) (y := T.source (T.reverse a)) hy (F a m) := by
    rcases a with ⟨e, _ | _⟩
    · exact hb e g hx hy m
    apply (B e).injective
    have hh := hb e g hy hx ((B e).symm m)
    have ht := congrArg (D.action.act g (x := e.val.2) (y := e.val.2) hx)
      ((B e).apply_symm_apply m)
    exact ((B e).apply_symm_apply _).trans (hh.trans ht).symm
  obtain ⟨R, _, hR, he⟩ := D.action.exists_equivariant_transport T.source
    (fun a => T.source (T.reverse a)) F T.orientedEdge_unique T.exists_orientedEdge hr hc
  obtain ⟨k, f, _, _, hf⟩ := D.action.exists_representation o R hR he
  refine ⟨f, fun x g hg => ?_⟩
  have hx : g • x = x := hg
  rw [← D.action_eq_iff g hx]
  constructor
  · intro h m
    obtain ⟨z, rfl⟩ := (k x).surjective m
    rw [← hf g (x := x) (y := x) hx, h]
    rfl
  intro h
  apply AddMonoidHom.ext
  intro m
  apply (k x).injective
  exact (hf g (x := x) (y := x) hx m).trans (h _)

end B0192.TreeAction.StabilizerQuotient
