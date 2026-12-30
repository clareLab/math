module

public import B0192.Tree.KernelBasis

public section

namespace B0192.TreeAction

open MulAction

universe u

variable {P G : Type u} {I : Type*} [Group P] [Group G] (T : TreeAction P) (q : P →* G)
  (w : I → P) (v : I → T.V)

theorem exists_conjugate_basis (hq : Function.Surjective q)
    (hn : q.ker = Subgroup.normalClosure (Set.range w))
    (hw : ∀ i, w i • v i = v i)
    (hv : ∀ i j (a : P), a • v i = v j → i = j)
    (he : ∀ x y, T.graph.Adj x y → ∀ k : q.ker, k.val • x = x → k.val • y = y → k = 1)
    (ht : ∀ x : T.V, (∀ i (a : P), a • v i ≠ x) →
      ∀ k : q.ker, k.val • x = x → k = 1)
    (b : ∀ i, VertexRelation T q (v i) (w i)) :
    ∃ (s : I × G → P) (e : FreeGroup (I × G) ≃* q.ker),
      (∀ j, q (s j) = j.2) ∧
      ∀ j, (e (FreeGroup.of j)).val = s j * w j.1 * (s j)⁻¹ := by
  have hg := T.closure_fixedPoints_of_normalClosure q w v hn hw
  obtain ⟨R, hr, hc, hp⟩ := (T.compHom q.ker.subtype).exists_free_presentation hg he
  choose s c z hs hR hk hz hb using fun i => (b i).exists_sections hq R hc
  let a (j : I × G) := s j.1 j.2
  have ha (j : I × G) : a j * w j.1 * (a j)⁻¹ ∈ q.ker := by
    apply Subgroup.Normal.conj_mem
    rw [hn]
    exact Subgroup.subset_normalClosure ⟨_, rfl⟩
  let f := FreeGroup.lift fun j => (⟨_, ha j⟩ : q.ker)
  have hf (j : I × G) : (f (FreeGroup.of j)).val = a j * w j.1 * (a j)⁻¹ :=
    FreeGroup.lift_apply_of
  have hl (i g d) : (f (FreeGroup.of (i, z i g d))).val =
      c i g * (b i).basis (FreeGroup.of d) * (c i g)⁻¹ := (hf _).trans (hb i g d)
  have hm (r : R) (i : I) (t : P) (h : t • v i = r.val) : c i (q t) • v i = r.val := by
    obtain ⟨k, hk⟩ := hk i t
    exact hr.1 _ (hR i (q t)) _ r.2 k (hk.trans h)
  choose B hB hi hgen using fun r : R =>
    T.exists_stabilizer_generators q w v b hv ht c z hz f hl r.val (hm r)
  have hbij : Function.Bijective f := hp _ f B hB hi fun j =>
    ⟨⟨_, hR j.1 j.2⟩, hgen _ j.1 j.2 rfl⟩
  exact ⟨a, MulEquiv.ofBijective f hbij, fun j => hs j.1 j.2, hf⟩

end B0192.TreeAction
