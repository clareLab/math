module

public import B0192.Tree.TranslatedPath
public import B0192.Tree.PeriodQuotient

public section

namespace B0192.TreeAction

open SimpleGraph

universe u

variable {P : Type u} [Group P] {T : TreeAction P}

theorem relator_deletion (hl : IsLocallyIndicable P)
    {w : P} (hp : ∀ b : P, ∀ k : ℕ, 2 ≤ k → w ≠ b ^ k)
    {o : T.V} (p : T.graph.Walk o (w • o)) (hs : (p.append (T.smulWalk w p)).IsPath)
    {x y : T.V} (he : s(x, y) ∈ p.edges)
    (ht : ∀ g : P, g • x = x → g • y = y → g = 1) :
    IsLocallyIndicable (P ⧸ Subgroup.normalClosure {w}) ∧
      ∀ v, Disjoint (Subgroup.normalClosure {w}) (T.componentStabilizer x y v) := by
  have ha : T.graph.Adj x y := p.edges_subset_edgeSet he
  have hi : Function.Injective (fun g : P => s(g • x, g • y)) := by
    intro a b hab
    rcases Sym2.eq_iff.mp hab with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · exact (inv_mul_eq_one.mp (ht (b⁻¹ * a) (by rw [mul_smul, hx, inv_smul_smul])
        (by rw [mul_smul, hy, inv_smul_smul]))).symm
    exact (T.no_inversion (b⁻¹ * a) ha (by rw [mul_smul, hx, inv_smul_smul])
      (by rw [mul_smul, hy, inv_smul_smul])).elim
  let e : T.EdgeEmbedding :=
    ⟨fun g => g • x, fun g => g • y, fun g => T.map_adj g ha, hi,
      fun g k => mul_smul g k x, fun g k => mul_smul g k y⟩
  have hm : e.edge 1 ∈ p.edges := by
    change s((1 : P) • x, (1 : P) • y) ∈ p.edges
    rwa [one_smul, one_smul]
  obtain ⟨S, hn, h⟩ := e.period_of_path p hs ⟨1, hm⟩
  obtain ⟨hg, hk⟩ := h.deletion hn hl hp
  refine ⟨hg, fun v => Subgroup.disjoint_def.mpr fun {g} h₁ h₂ => ?_⟩
  have hh := (T.mem_componentStabilizer x y v g).mp h₂
  rw [T.edgeComplement_eq_deleteEdges] at hh
  exact hk g h₁ ⟨v, hh.symm⟩


end B0192.TreeAction
