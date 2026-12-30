module

public import B0192.Tree.EdgeFiltration
public import B0192.GraphRing.ConjugateSubgroups

@[expose] public section

namespace B0192.TreeAction.EdgeEmbedding

open SimpleGraph

universe u

variable {P : Type u} [Group P] {T : TreeAction P}

def IsPeriod (e : T.EdgeEmbedding) (w : P) (S : Finset P) : Prop :=
  ∀ (b : P) (t : P), t ∈ S → ∃ x y : T.V,
    T.graph.Adj x y ∧ s(x, y) = s(e.l (b * t), e.r (b * t)) ∧
    ∀ D : SimpleGraph T.V, D ≤ T.graph → e.complement ≤ D →
      ((∀ z ∈ S, ∀ k : ℤ, (D.Adj (e.l (b * w ^ k * z)) (e.r (b * w ^ k * z)))) →
        (D.deleteEdges {s(x, y)}).Reachable x ((b * w * b⁻¹) • x) ∧
        (D.deleteEdges {s(y, x)}).Reachable y ((b * w * b⁻¹)⁻¹ • y)) ∧
      ((∃ z ∈ S, ∀ k : ℤ, ¬ D.Adj (e.l (b * w ^ k * z)) (e.r (b * w ^ k * z))) →
        ¬ D.Reachable x ((b * w * b⁻¹) • x))

variable {e : T.EdgeEmbedding} {w : P} {S : Finset P} {H : Subgroup P}
  {f : P → ℕ} (hf : ∀ g ∈ H, ∀ z, f (g * z) = f z)

include hf in
theorem periodic_weight {a : P} (ha : a * w * a⁻¹ ∈ H) (g : H) (k : ℤ) (z : P) :
    f (g.val * a * w ^ k * z) = f (a * z) := by
  have he : a * w ^ k * a⁻¹ ∈ H := by
    rw [← MulAut.conj_apply, map_zpow, MulAut.conj_apply]
    exact H.zpow_mem ha k
  rw [← hf _ (H.mul_mem g.2 he) (a * z)]
  simp only [mul_assoc, inv_mul_cancel_left]

include hf in
theorem avoids_edge_orbit {p b : P} {x y : T.V}
    (he : s(x, y) = s(e.l b, e.r b)) (hl : f p < f b) :
    ((T.compHom H.subtype).edgeComplement x y).Adj (e.l p) (e.r p) := by
  have hh (g : H) (hg : s(g.val • x, g.val • y) = s(e.l p, e.r p)) : False := by
    have hu : p = g.val * b := e.injective (hg.symm.trans (e.smul_eq he g.val))
    rw [hu, hf _ g.2] at hl
    exact (lt_irrefl _ hl)
  refine ⟨e.adj p, ?_, ?_⟩
  · rintro ⟨g, h, h'⟩
    exact hh g (Sym2.eq_iff.mpr (Or.inl ⟨h, h'⟩))
  rintro ⟨g, h, h'⟩
  exact hh g (Sym2.eq_iff.mpr (Or.inr ⟨h, h'⟩))

include hf in
theorem IsPeriod.earlier (h : e.IsPeriod w S) {a b t : P} (ht : t ∈ S)
    {x y : T.V} (he : s(x, y) = s(e.l b, e.r b))
    (ha : a * w * a⁻¹ ∈ H) (g k : H)
    (hk : k.val = g.val * a * w * (g.val * a)⁻¹) (hl : ∀ z ∈ S, f (a * z) < f b) :
    ∃ v, k ∈ (T.compHom H.subtype).componentStabilizer x y v := by
  let U := T.compHom H.subtype
  obtain ⟨v, z, _, _, hp⟩ := h (g.val * a) t ht
  have hc : e.complement ≤ U.edgeComplement x y := by
    intro p q hh
    obtain ⟨hp, hn⟩ := deleteEdges_adj.mp hh
    refine ⟨hp, ?_, ?_⟩
    · rintro ⟨u, rfl, rfl⟩
      exact hn ⟨u.val * b, (e.smul_eq he u.val).symm⟩
    rintro ⟨u, rfl, rfl⟩
    exact hn ⟨u.val * b, (e.smul_eq he u.val).symm.trans Sym2.eq_swap⟩
  have hm := (hp (U.edgeComplement x y) (U.edgeComplement_le x y) hc).1
    (fun s hs j => avoids_edge_orbit hf he
      ((periodic_weight hf ha g j s).trans_lt (hl s hs)))
  refine ⟨v, (U.mem_componentStabilizer x y v k).mpr ?_⟩
  change (U.edgeComplement x y).Reachable (k.val • v) v
  rw [hk]
  exact hm.1.symm.mono (fun _ _ h' => (deleteEdges_adj.mp h').1)

end B0192.TreeAction.EdgeEmbedding
