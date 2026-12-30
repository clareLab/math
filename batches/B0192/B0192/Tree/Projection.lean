module

public import B0192.Tree.Transversal

@[expose] public section

namespace B0192.TreeAction

universe u

open MulAction SimpleGraph

variable {G : Type u} [Group G] (T : TreeAction G) {W : Set T.V}

theorem exists_projection (hc : (T.graph.induce W).Connected) (x : T.V) :
    ∃ v ∈ W, ∀ P : T.V → ℤ,
      (∀ a b, T.graph.Adj a b → a ∉ W → P a = P b) → P x = P v := by
  obtain ⟨y⟩ := hc.nonempty
  have hy : (y : T.V) ∈ W := y.2
  suffices h : ∀ a b, T.graph.Walk a b → b ∈ W → ∃ v ∈ W, ∀ P : T.V → ℤ,
      (∀ a b, T.graph.Adj a b → a ∉ W → P a = P b) → P a = P v from
    h x y (T.path x y) hy
  intro a b q hb
  induction q with
  | nil => exact ⟨_, hb, fun _ _ => rfl⟩
  | @cons a b c hab q ih =>
    by_cases ha : a ∈ W
    · exact ⟨a, ha, fun _ _ => rfl⟩
    obtain ⟨v, hv, h⟩ := ih hb
    exact ⟨v, hv, fun P hp => (hp a b hab ha).trans (h P hp)⟩

theorem exists_stabilizer_le_subtree (hW : ∀ (g : G) x, x ∈ W → g • x ∈ W)
    (hc : (T.graph.induce W).Connected) (x : T.V) :
    ∃ v ∈ W, stabilizer G x ≤ stabilizer G v := by
  classical
  obtain ⟨v, hv, h⟩ := T.exists_projection hc x
  let f : T.V → ℤ := fun y => if y = v then 1 else 0
  let E : T.V → T.V → ℤ := fun a b => if a ∈ W ∧ b ∈ W then f b - f a else 0
  have ha (a b) (_ : T.graph.Adj a b) : E b a = -E a b := by
    by_cases h₁ : a ∈ W <;> by_cases h₂ : b ∈ W <;> simp [E, h₁, h₂]
  obtain ⟨P, hp⟩ := exists_potential_of_isTree T.isTree E ha
  have hP (a b) (hab : T.graph.Adj a b) (ha : a ∉ W) : P a = P b := by
    exact (sub_eq_zero.mp ((hp _ _ hab).trans (by simp [E, ha]))).symm
  have he {a b : W} (q : (T.graph.induce W).Walk a b) :
      P b - P a = f b - f a := by
    induction q with
    | nil => simp
    | @cons a b c hab _ ih =>
      have hh := hp a b hab
      rw [show E a b = f b - f a by simp [E, a.2, b.2]] at hh
      omega
  refine ⟨v, hv, fun g hg => ?_⟩
  have hgp : P (g • x) = P (g • v) := by
    apply h (fun a => P (g • a))
    intro a b hab haa
    apply hP _ _ (T.map_adj g hab)
    intro hm
    exact haa (by simpa using hW g⁻¹ _ hm)
  rw [mem_stabilizer_iff] at hg ⊢
  rw [hg, h P hP] at hgp
  obtain ⟨q⟩ := hc.preconnected ⟨v, hv⟩ ⟨g • v, hW g v hv⟩
  have hh : P (g • v) - P v = f (g • v) - f v := he q
  by_contra hn
  simp [hgp, f, hn] at hh

end B0192.TreeAction
