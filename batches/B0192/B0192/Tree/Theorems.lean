module

public import B0192.Tree.NormalClosureBasis

public section

namespace B0192

universe u

theorem treeNormalClosureBasis : TreeNormalClosureBasis.{u} := by
  intro P G I _ _ T q w v hq he hn hw hv hb
  apply T.exists_normalClosure_basis q w v hq hn hw hv he
  have h (i : I) : Nonempty (T.VertexRelation q (v i) (w i)) := by
    obtain ⟨s, b, hs, hi, hr, ht⟩ := hb i
    exact ⟨⟨s, hs, b, hi, hr, ht⟩⟩
  exact fun i => Classical.choice (h i)


end B0192
