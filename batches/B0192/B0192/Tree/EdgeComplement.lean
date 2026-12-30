module

public import B0192.Propositions

@[expose] public section

namespace B0192.TreeAction

open SimpleGraph

universe u

variable {G : Type u} [Group G] (T : TreeAction G) (x y : T.V)

def edgeComplement : SimpleGraph T.V where
  Adj a b := T.graph.Adj a b ∧ (¬ ∃ g : G, g • x = a ∧ g • y = b) ∧
    (¬ ∃ g : G, g • x = b ∧ g • y = a)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

theorem edgeComplement_le : T.edgeComplement x y ≤ T.graph := fun _ _ h => h.1

theorem edgeComplement_smul (g : G) {a b : T.V} (h : (T.edgeComplement x y).Adj a b) :
    (T.edgeComplement x y).Adj (g • a) (g • b) := by
  refine ⟨T.map_adj g h.1, ?_, ?_⟩
  · rintro ⟨k, hk, hk'⟩
    exact h.2.1 ⟨g⁻¹ * k, by rw [mul_smul, hk, inv_smul_smul],
      by rw [mul_smul, hk', inv_smul_smul]⟩
  rintro ⟨k, hk, hk'⟩
  exact h.2.2 ⟨g⁻¹ * k, by rw [mul_smul, hk, inv_smul_smul],
    by rw [mul_smul, hk', inv_smul_smul]⟩

@[instance_reducible]
def componentAction : MulAction G (T.edgeComplement x y).ConnectedComponent where
  smul g c := c.map (⟨fun v => g • v, T.edgeComplement_smul x y g⟩ :
    T.edgeComplement x y →g T.edgeComplement x y)
  one_smul c := by
    induction c using ConnectedComponent.ind with
    | h v =>
      change (T.edgeComplement x y).connectedComponentMk ((1 : G) • v) = _
      rw [one_smul]
  mul_smul g k c := by
    induction c using ConnectedComponent.ind with
    | h v =>
      change (T.edgeComplement x y).connectedComponentMk ((g * k) • v) =
        (T.edgeComplement x y).connectedComponentMk (g • k • v)
      rw [mul_smul]

abbrev componentStabilizer (v : T.V) : Subgroup G :=
  let _ := T.componentAction x y
  MulAction.stabilizer G ((T.edgeComplement x y).connectedComponentMk v)

theorem mem_componentStabilizer (v : T.V) (g : G) :
    g ∈ T.componentStabilizer x y v ↔ (T.edgeComplement x y).Reachable (g • v) v :=
  ⟨fun h => ConnectedComponent.exact h, fun h => ConnectedComponent.sound h⟩

theorem edgeComplement_const {D : Type*} (p : T.V → D)
    (hp : ∀ a b, (T.edgeComplement x y).Adj a b → p a = p b)
    {a b : T.V} (h : (T.edgeComplement x y).Reachable a b) : p a = p b := by
  obtain ⟨q⟩ := h
  induction q with
  | nil => rfl
  | cons h q ih => exact (hp _ _ h).trans ih

end B0192.TreeAction
