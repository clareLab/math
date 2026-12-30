module

public import B0192.Tree.FixedVertices
public import B0192.Tree.ConjugateBasis

public section

namespace B0192.TreeAction

universe u

variable {P G : Type u} {I : Type*} [Group P] [Group G] (T : TreeAction P) (q : P →* G)
  (w : I → P) (v : I → T.V)

theorem exists_normalClosure_basis (hq : Function.Surjective q)
    (hn : q.ker = Subgroup.normalClosure (Set.range w))
    (hw : ∀ i, w i • v i = v i)
    (hv : ∀ i j (a : P), a • v i = v j → i = j)
    (he : ∀ x y, T.graph.Adj x y → ∀ k : q.ker, k.val • x = x → k.val • y = y → k = 1)
    (b : ∀ i, VertexRelation T q (v i) (w i)) :
    ∃ (s : I × G → P) (e : FreeGroup (I × G) ≃* q.ker),
      (∀ j, q (s j) = j.2) ∧
      ∀ j, (e (FreeGroup.of j)).val = s j * w j.1 * (s j)⁻¹ := by
  apply T.exists_conjugate_basis q w v hq hn hw hv he _ b
  let S : Set T.V := {x | ∃ (i : I) (a : P), a • v i = x}
  have hs (g : q.ker) (x : T.V) : g.val • x ∈ S ↔ x ∈ S := by
    constructor
    · rintro ⟨i, a, h⟩
      exact ⟨i, g.val⁻¹ * a, by rw [mul_smul, h, inv_smul_smul]⟩
    rintro ⟨i, a, h⟩
    exact ⟨i, g.val * a, by rw [mul_smul, h]⟩
  have hg := T.closure_fixedPoints_of_normalClosure q w v hn hw
  intro x hx
  refine (T.compHom q.ker.subtype).trivial_stabilizer_outside hg he S hs ?_ x ?_
  · intro f hf k
    have h : q.ker ≤ f.ker.map q.ker.subtype := by
      conv => lhs; rw [hn, Subgroup.normalClosure]
      rw [Subgroup.closure_le]
      intro y hy
      obtain ⟨_, ⟨i, rfl⟩, hc⟩ := Group.mem_conjugatesOfSet_iff.mp hy
      obtain ⟨a, rfl⟩ := isConj_iff.mp hc
      have hm : w i ∈ q.ker := by
        rw [hn]
        exact Subgroup.subset_normalClosure ⟨i, rfl⟩
      refine ⟨⟨_, Subgroup.Normal.conj_mem _ hm a⟩, MonoidHom.mem_ker.mpr ?_, rfl⟩
      apply hf (a • v i) ⟨i, a, rfl⟩
      change (a * w i * a⁻¹) • (a • v i) = _
      rw [mul_smul, inv_smul_smul, mul_smul, hw]
    obtain ⟨y, hy, heq⟩ := h k.2
    exact MonoidHom.mem_ker.mp ((show y = k from Subtype.ext heq) ▸ hy)
  rintro ⟨i, a, ha⟩
  exact hx i a ha

end B0192.TreeAction
