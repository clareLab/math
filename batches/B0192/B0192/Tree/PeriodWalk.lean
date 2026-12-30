module

public import B0192.Tree.PeriodPath
public import B0192.Tree.EdgeSegment

@[expose] public section

namespace B0192.TreeAction.EdgeEmbedding

open SimpleGraph

universe u

variable {P : Type u} [Group P] {T : TreeAction P}

theorem edge_map (e : T.EdgeEmbedding) (p g : P) :
    Sym2.map (T.smulHom g) (e.edge p) = e.edge (g * p) := by
  unfold edge
  rw [e.left, e.right]
  rfl

theorem map_mem_complement (e : T.EdgeEmbedding) (g : P) {t : Sym2 T.V}
    (ht : t ∈ e.complement.edgeSet) :
    Sym2.map (T.smulHom g) t ∈ e.complement.edgeSet := by
  unfold complement at ht ⊢
  rw [edgeSet_deleteEdges] at ht ⊢
  refine ⟨?_, ?_⟩
  · induction t using Sym2.inductionOn with
    | _ v z => exact T.map_adj g ht.1
  rintro ⟨a, ha⟩
  apply ht.2
  refine ⟨g⁻¹ * a, ?_⟩
  rw [← edge_map, ha]
  induction t using Sym2.inductionOn with
  | _ v z =>
    change s(g⁻¹ • g • v, g⁻¹ • g • z) = s(v, z)
    rw [inv_smul_smul, inv_smul_smul]

theorem isPeriod_of_orbit (e : T.EdgeEmbedding) (w : P) (S : Finset P)
    (hw : ∀ b : P, ∃ (o : T.V) (p : T.graph.Walk o ((b * w * b⁻¹) • o)),
      (p.append (T.smulWalk (b * w * b⁻¹) p)).IsPath ∧
      (∀ t, t ∈ p.edges → t ∈ e.complement.edgeSet ∨ ∃ z ∈ S, t = e.edge (b * z)) ∧
      ∀ z ∈ S, e.edge (b * z) ∈ p.edges) :
    e.IsPeriod w S := by
  intro b t ht
  let g := b * w * b⁻¹
  obtain ⟨o, p, hh, he, hs⟩ := hw b
  obtain ⟨y, x, a, h, c, hp, hk⟩ :=
    split_walk_at_edge p (e.edge (b * t)) (hs t ht)
  obtain ⟨q, hq, hn, hu, hv⟩ := rotate_path_at_edge (T := T) a h c p hp hh
  have hm (j : ℤ) (z : P) :
      Sym2.map (T.smulHom (g ^ j)) (e.edge (b * z)) = e.edge (b * w ^ j * z) := by
    have hg : g ^ j = b * w ^ j * b⁻¹ := by
      exact map_zpow (MulAut.conj b) w j |>.symm
    rw [e.edge_map, hg, mul_assoc (b * w ^ j), inv_mul_cancel_left]
  refine ⟨x, y, h.symm, (Sym2.eq_swap).trans hk, fun D hd hc => ⟨?_, ?_⟩⟩
  · intro hm'
    have h₀ (s) (hs : s ∈ p.edges) : s ∈ D.edgeSet := by
      rcases he _ hs with hv | ⟨z, hz, rfl⟩
      · exact edgeSet_mono hc hv
      change D.Adj (e.l (b * z)) (e.r (b * z))
      simpa only [zpow_zero, mul_one] using hm' z hz 0
    have hj (j : ℤ) (s) (hs : s ∈ (T.smulWalk (g ^ j) p).edges) : s ∈ D.edgeSet := by
      rw [edges_smulWalk] at hs
      obtain ⟨v, h', rfl⟩ := List.mem_map.mp hs
      rcases he _ h' with hv | ⟨z, hz, rfl⟩
      · exact edgeSet_mono hc (e.map_mem_complement _ hv)
      rw [hm]
      exact hm' z hz j
    have h₁ := hj 1
    have h₂ := hj (-1)
    rw [zpow_one] at h₁
    rw [zpow_neg_one] at h₂
    exact ⟨reachable_delete_edge q _ (fun s hs => (hv s hs).elim (h₀ s) (h₁ s)) hn,
      reverse_path_at_edge (T := T) a h c p hp hh D h₀ h₂⟩
  rintro ⟨z, hz, hh'⟩ hreach
  have hd' := edges_subset_of_reachable T.isTree hd hq hreach
  rcases hu _ (hs z hz) with h' | h'
  · apply hh' 0
    rw [zpow_zero, mul_one]
    exact hd' _ h'
  have hh₁ := hm 1 z
  rw [zpow_one] at hh₁
  rw [hh₁] at h'
  exact hh' 1 (hd' _ h')

theorem isPeriod_of_walk (e : T.EdgeEmbedding) (w : P) (S : Finset P)
    (hw : ∀ b : P, ∃ (o : T.V) (p : T.graph.Walk o ((b * w * b⁻¹) • o)),
      (p.append (T.smulWalk (b * w * b⁻¹) p)).IsPath ∧
      ∀ t, t ∈ p.edges ↔ ∃ z ∈ S, t = e.edge (b * z)) :
    e.IsPeriod w S := by
  apply e.isPeriod_of_orbit
  intro b
  obtain ⟨o, p, h, he⟩ := hw b
  exact ⟨o, p, h, fun t ht => Or.inr ((he t).mp ht), fun z hz => (he _).mpr ⟨z, hz, rfl⟩⟩

end B0192.TreeAction.EdgeEmbedding
