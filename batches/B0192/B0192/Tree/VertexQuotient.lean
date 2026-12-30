module

public import B0192.Tree.VertexKernel
public import B0192.Tree.StabilizerKernel

public section

namespace B0192.TreeAction

open MulAction

universe u

variable {P G : Type u} [Group P] [Group G] {I : Type*}
  (T : TreeAction P) (w : I → P) (v : I → T.V)

theorem vertexKernel_edge (he : ∀ i y, T.graph.Adj (v i) y →
    ∀ g ∈ T.vertexKernel w v (v i), g • y = y → g = 1) (x y : T.V)
    (h : T.graph.Adj x y) (g : P) (hg : g ∈ T.vertexKernel w v x) (hy : g • y = y) : g = 1 := by
  by_cases hh : ∃ i, ∃ a : P, a • v i = x
  · obtain ⟨i, a, rfl⟩ := hh
    have hu := T.vertexKernel_conj w v a⁻¹ (inv_smul_smul a (v i)) g hg
    have ha := T.map_adj a⁻¹ h
    rw [inv_smul_smul] at ha
    have hb := he i _ ha _ hu (by rw [inv_inv, mul_smul, smul_inv_smul, mul_smul, hy])
    simpa [mul_assoc] using congrArg (fun z => a * z * a⁻¹) hb
  have hb : T.vertexKernel w v x ≤ ⊥ := by
    apply (Subgroup.closure_le _).mpr
    rintro z ⟨i, a, ha, _⟩
    exact (hh ⟨i, a, ha⟩).elim
  exact Subgroup.mem_bot.mp (hb hg)

theorem exists_vertex_quotient (q : P →* G) (hq : Function.Surjective q)
    (hn : q.ker = Subgroup.normalClosure (Set.range w)) (hw : ∀ i, w i • v i = v i)
    (he : ∀ i y, T.graph.Adj (v i) y → ∀ g ∈ T.vertexKernel w v (v i), g • y = y → g = 1) :
    (∀ x y, T.graph.Adj x y → ∀ g : q.ker, g.val • x = x → g.val • y = y → g = 1) ∧
    ∃ (U : TreeAction G) (p : T.V → U.V), Function.Surjective p ∧
      (∀ a x, p (a • x) = q a • p x) ∧
      (∀ x y, T.graph.Adj x y → U.graph.Adj (p x) (p y)) ∧
      ∀ x, stabilizer G (p x) = (stabilizer P x).map q ∧
        (q.comp (stabilizer P x).subtype).ker =
          (T.vertexKernel w v x).subgroupOf (stabilizer P x) := by
  let D : T.StabilizerQuotient :=
    ⟨T.vertexKernel w v, T.vertexKernel_le w v hw, T.vertexKernel_conj w v,
      T.vertexKernel_edge w v he⟩
  have hh : q.ker = Subgroup.normalClosure {g | ∃ x, g ∈ D.N x} :=
    hn.trans (T.normalClosure_vertexKernel w v).symm
  exact ⟨D.free_kernel_on_edges q hh, D.exists_quotient_action q hq hh⟩


end B0192.TreeAction
