module

public import B0192.GraphRing.PathEquivariance

@[expose] public section

noncomputable section

namespace B0192.CrossedProduct.VertexDiagram

open MulAction InvolutiveGraph Finsupp

universe u

variable {K G : Type u} [DivisionRing K] [Group G] {T : TreeAction G}
  {X : CrossedProduct K G} {i : ∀ v : T.V, DivRep (X.sub (stabilizer G v))}
  (P : VertexDiagram T X i) (o : T.V)

def emptyVector : P.Fiber o o :=
  single (T.orbitGraph.emptyPath (fun a => (P.basis a).B) (orbitRep G o)) 1

theorem evaluate_emptyVector : P.evaluate o _ (P.emptyVector o) = 1 :=
  pathSum_empty (Γ := T.orbitGraph) (D := fun v => (i v).D) (E := P.E)
    (f := P.flag) P.basis (X.vertexMap T i) (letterValue T X i) (orbitRep G o)

namespace Representation

variable {P o} (q : P.Representation o)

theorem value_base (s : X.R) (m) :
    q.value o (q.map (X.treeRingOf T i s) m) = X.treeRingOf T i s * q.value o m := by
  obtain ⟨b, rfl⟩ := X.bijective.2 s
  let f : X.treeRing T i →+ X.treeRing T i :=
    AddMonoidHom.mk' (fun a => q.value o (q.map a m)) (fun a c => by
      rw [map_add]
      exact map_add (q.value o) (q.map a m) (q.map c m))
  change f (X.treeRingOf T i _) = _
  rw [map_finsuppSum, map_finsuppSum, Finsupp.sum_mul]
  refine Finset.sum_congr rfl fun g _ => ?_
  by_cases ha : b g = 0
  · simp [ha]
  let u := X.termUnit ⊤ _ ha (Subgroup.mem_top g)
  have he := q.value_unit u (x := o) rfl m
  rw [q.value_eq _ o] at he
  exact he

theorem value_map (s : X.treeRing T i) (m) :
    q.value o (q.map s m) = s * q.value o m := by
  induction s using X.treeRing_induction T i generalizing m with
  | base s => exact q.value_base s m
  | vertex v c => rw [q.value_eq o v, q.value_vertex]
  | add s t hs ht =>
    rw [map_add]
    change q.value o (q.map s m + q.map t m) = _
    rw [map_add, hs, ht, add_mul]
  | mul s t hs ht =>
    rw [map_mul]
    change q.value o (q.map s (q.map t m)) = _
    rw [hs, ht, mul_assoc]

theorem value_emptyVector :
    q.value o (P.emptyVector o) = (↑(frame T X i o)⁻¹ : X.treeRing T i) := by
  change (↑(frame T X i o)⁻¹ : X.treeRing T i) *
    P.evaluate o _ (q.transport o (P.emptyVector o)) = _
  rw [q.root, AddEquiv.refl_apply, P.evaluate_emptyVector, mul_one]

theorem evaluate_map_emptyVector (s : X.treeRing T i) :
    P.evaluate o _ (q.map s (P.emptyVector o)) =
      (frame T X i o : X.treeRing T i) * s * ↑(frame T X i o)⁻¹ := by
  have he := q.value_map s (P.emptyVector o)
  rw [q.value_emptyVector] at he
  change (↑(frame T X i o)⁻¹ : X.treeRing T i) *
    P.evaluate o _ (q.transport o (q.map s (P.emptyVector o))) = _ at he
  rw [q.root, AddEquiv.refl_apply] at he
  rw [mul_assoc, ← he, Units.mul_inv_cancel_left]

theorem injective_map_emptyVector :
    Function.Injective (fun s => q.map s (P.emptyVector o)) := by
  intro s t h
  have he := congrArg (q.value o) h
  dsimp only at he
  rw [q.value_map, q.value_map, q.value_emptyVector] at he
  have hh := congrArg (· * (frame T X i o : X.treeRing T i)) he
  simpa only [mul_assoc, Units.inv_mul, mul_one] using hh

theorem injective : Function.Injective q.map := fun _ _ h =>
  q.injective_map_emptyVector (congrArg (fun z : AddMonoid.End (P.Fiber o o) =>
    z (P.emptyVector o)) h)

theorem surjective_value (x : T.V) : Function.Surjective (q.value x) := by
  rw [q.value_eq x o]
  intro s
  exact ⟨q.map (s * frame T X i o) (P.emptyVector o), by
    rw [q.value_map, q.value_emptyVector, mul_assoc, Units.mul_inv, mul_one]⟩

end Representation

end B0192.CrossedProduct.VertexDiagram

end
