module

public import B0192.Propositions
public import B0192.Tree.GroupPotential

public section

namespace B0192.TreeAction

universe u

variable {G : Type u} [Group G] {T : TreeAction G} {D : Type*} [Group D]

theorem exists_edge_cocycle {x y : T.V} (h : T.graph.Adj x y)
    (ht : ∀ g : G, g • x = x → g • y = y → g = 1)
    (F : G → T.V → D) (hm : ∀ g k v, F (g * k) v = F g (k • v) * F k v)
    (hc : ∀ a b, T.graph.Adj a b → (¬ ∃ g : G, g • x = a ∧ g • y = b) →
      (¬ ∃ g : G, g • x = b ∧ g • y = a) → ∀ g, F g a = F g b) :
    ∃ E : T.V → T.V → D, (∀ a b, T.graph.Adj a b → E b a = (E a b)⁻¹) ∧
      (∀ a b, T.graph.Adj a b → (¬ ∃ g : G, g • x = a ∧ g • y = b) →
        (¬ ∃ g : G, g • x = b ∧ g • y = a) → E a b = 1) ∧
      ∀ a b, T.graph.Adj a b → ∀ g : G, E (g • a) (g • b) = F g a * E a b * (F g b)⁻¹ := by
  classical
  let R (a b : T.V) := ∃ g : G, g • x = a ∧ g • y = b
  let B (a b : T.V) := if t : R a b then F t.choose x * (F t.choose y)⁻¹ else 1
  let E (a b : T.V) := B a b * (B b a)⁻¹
  have hi (a b) : E b a = (E a b)⁻¹ := by simp [E]
  have hz (a b) (ha : ¬ R a b) (hb : ¬ R b a) : E a b = 1 := by simp [E, B, ha, hb]
  have he (k : G) : E (k • x) (k • y) = F k x * (F k y)⁻¹ := by
    have hr : R (k • x) (k • y) := ⟨k, rfl, rfl⟩
    have hn : ¬ R (k • y) (k • x) := by
      rintro ⟨l, hl, hl'⟩
      exact T.no_inversion (k⁻¹ * l) h (by rw [mul_smul, hl, inv_smul_smul])
        (by rw [mul_smul, hl', inv_smul_smul])
    have hu : hr.choose = k := by
      symm
      exact inv_mul_eq_one.mp (ht (k⁻¹ * hr.choose)
        (by rw [mul_smul, hr.choose_spec.1, inv_smul_smul])
        (by rw [mul_smul, hr.choose_spec.2, inv_smul_smul]))
    simp [E, B, hr, hn, hu]
  have hd (g k : G) :
      E (g • k • x) (g • k • y) =
        F g (k • x) * E (k • x) (k • y) * (F g (k • y))⁻¹ := by
    rw [← mul_smul, ← mul_smul, he, he, hm, hm, mul_inv_rev]
    simp only [mul_assoc]
  refine ⟨E, fun a b _ => hi a b, fun a b _ => hz a b, fun a b hab g => ?_⟩
  by_cases ha : R a b
  · obtain ⟨k, rfl, rfl⟩ := ha
    exact hd g k
  by_cases hb : R b a
  · obtain ⟨k, rfl, rfl⟩ := hb
    rw [hi, hd, hi (k • x) (k • y), mul_inv_rev, mul_inv_rev, inv_inv, mul_assoc]
  have ht' (v w) (hn : ¬ R v w) : ¬ R (g • v) (g • w) := by
    rintro ⟨k, hk, hk'⟩
    exact hn ⟨g⁻¹ * k, by rw [mul_smul, hk, inv_smul_smul],
      by rw [mul_smul, hk', inv_smul_smul]⟩
  rw [hz _ _ (ht' _ _ ha) (ht' _ _ hb), hz _ _ ha hb, hc _ _ hab ha hb, mul_one, mul_inv_cancel]

end B0192.TreeAction
