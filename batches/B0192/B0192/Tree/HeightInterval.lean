module

public import B0192.Tree.IntervalQuotient

@[expose] public section

namespace B0192.TreeAction

open SimpleGraph

universe u

variable {P : Type u} [Group P] {T : TreeAction P}

def FreeOnEdges (T : TreeAction P) : Prop :=
  ∀ x y, T.graph.Adj x y → ∀ g : P, g • x = x → g • y = y → g = 1

theorem FreeOnEdges.comp {A : Type u} [Group A] (hf : T.FreeOnEdges)
    (f : A →* P) (hi : Function.Injective f) : (T.compHom f).FreeOnEdges := by
  intro x y h g hx hy
  exact hi ((hf x y h (f g) hx hy).trans (map_one f).symm)

theorem FreeOnEdges.injective (hf : T.FreeOnEdges) {x y : T.V} (h : T.graph.Adj x y) :
    Function.Injective (fun g : P => s(g • x, g • y)) := by
  intro a b hab
  rcases Sym2.eq_iff.mp hab with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · exact (inv_mul_eq_one.mp (hf _ _ h (b⁻¹ * a) (by rw [mul_smul, hx, inv_smul_smul])
      (by rw [mul_smul, hy, inv_smul_smul]))).symm
  exact (T.no_inversion (b⁻¹ * a) h (by rw [mul_smul, hx, inv_smul_smul])
    (by rw [mul_smul, hy, inv_smul_smul])).elim

def FreeOnEdges.embedding (hf : T.FreeOnEdges) {x y : T.V} (h : T.graph.Adj x y) :
    T.EdgeEmbedding :=
  ⟨fun g => g • x, fun g => g • y, fun g => T.map_adj g h, hf.injective h,
    fun g k => mul_smul g k x, fun g k => mul_smul g k y⟩

namespace EdgeEmbedding

variable (e : T.EdgeEmbedding) (χ : P →* Multiplicative ℤ) (l u : ℤ)

def heightGraph (i : ℤ) : SimpleGraph T.V where
  Adj x y := T.graph.Adj x y ∧
    ∀ a : P, s(x, y) = e.edge a → i + l ≤ (χ a).toAdd ∧ (χ a).toAdd ≤ i + u
  symm := by
    constructor
    rintro a b ⟨h, hp⟩
    exact ⟨h.symm, fun p he => hp p (Sym2.eq_swap.trans he)⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

theorem heightGraph_adj (i : ℤ) (a : P) :
    (e.heightGraph χ l u i).Adj (e.l a) (e.r a) ↔
      i + l ≤ (χ a).toAdd ∧ (χ a).toAdd ≤ i + u := by
  refine ⟨fun h => h.2 a rfl, fun h => ⟨e.adj _, fun b he => ?_⟩⟩
  rwa [← show a = b from e.injective he]

theorem complement_le_heightGraph (i : ℤ) : e.complement ≤ e.heightGraph χ l u i := by
  intro x y h
  obtain ⟨ha, hn⟩ := deleteEdges_adj.mp h
  exact ⟨ha, fun a he => (hn ⟨a, he.symm⟩).elim⟩

def heightCover (hlu : l ≤ u) : (T.compHom χ.ker.subtype).IntervalCover where
  graph := e.heightGraph χ l u
  le _ _ _ h := h.1
  cover := by
    intro x y h
    by_cases hm : s(x, y) ∈ Set.range e.edge
    · obtain ⟨a, ha⟩ := hm
      refine ⟨(χ a).toAdd - l, h, fun b hb => ?_⟩
      rw [← show a = b from e.injective (ha.trans hb)]
      omega
    exact ⟨0, h, fun a ha => (hm ⟨a, ha.symm⟩).elim⟩
  interval := by
    intro x y i j k hij hjk hi hk
    refine ⟨hi.1, fun a ha => ?_⟩
    have hu := (hi.2 a ha).2
    have hl := (hk.2 a ha).1
    omega
  invariant := by
    intro i g x y h
    change T.V at x y
    refine ⟨T.map_adj g.val h.1, fun a ha => ?_⟩
    have hm := e.smul_eq (a := a) (x := g.val • x) (y := g.val • y) ha g.val⁻¹
    rw [inv_smul_smul, inv_smul_smul] at hm
    have hv := h.2 _ hm
    rwa [map_mul, map_inv, MonoidHom.mem_ker.mp g.2, inv_one, one_mul] at hv

theorem exists_heightCover {w s : P} {o : T.V} (p : T.graph.Walk o (w • o))
    (h : (p.append (T.smulWalk w p)).IsPath) (ht : ∃ t, e.edge t ∈ p.edges)
    (hs : χ s = Multiplicative.ofAdd 1) (r : ℤ → χ.ker)
    (hr : ∀ i, (r i).val = s ^ i * w * (s ^ i)⁻¹) :
    ∃ Y : (T.compHom χ.ker.subtype).IntervalCover,
      ∀ i : ℤ, ∃ q : T.graph.Walk (s ^ i • o) ((r i).val • s ^ i • o),
        (q.append (T.smulWalk (r i).val q)).IsPath ∧
        q.edges = p.edges.map (Sym2.map (T.smulHom (s ^ i))) ∧
        r i • Y.vertex i (s ^ i • o) = Y.vertex i (s ^ i • o) ∧
        ∀ j, j = i + 1 ∨ i = j + 1 →
          ∃ x y, s(x, y) ∈ q.edges ∧ ¬ (Y.graph j).Adj x y := by
  classical
  have hi : Function.Injective e.edge := e.injective
  have hf : {t : P | e.edge t ∈ p.edges}.Finite :=
    (List.finite_toSet p.edges).preimage hi.injOn
  let S := hf.toFinset
  have hm (a) : a ∈ S ↔ e.edge a ∈ p.edges := hf.mem_toFinset
  obtain ⟨t, ht⟩ := ht
  have hn : S.Nonempty := ⟨t, (hm t).mpr ht⟩
  let d (a : P) := (χ a).toAdd
  obtain ⟨a, ha, hl⟩ := Finset.exists_min_image S d hn
  obtain ⟨b, hb, hu⟩ := Finset.exists_max_image S d hn
  let Y := e.heightCover χ (d a) (d b) (hl b hb)
  refine ⟨Y, fun i => ?_⟩
  have hx : ∃ q : T.graph.Walk (s ^ i • o) ((r i).val • s ^ i • o),
      (q.append (T.smulWalk (r i).val q)).IsPath ∧
      q.edges = p.edges.map (Sym2.map (T.smulHom (s ^ i))) := by
    rw [hr i]
    exact translated_path (T := T) p h (s ^ i)
  obtain ⟨q, hq, he⟩ := hx
  have hd (z : P) : (χ (s ^ i * z)).toAdd = i + d z := by
    rw [map_mul, map_zpow, hs, ← ofAdd_zsmul, smul_eq_mul, mul_one]
    rfl
  have hz (z) (hz : z ∈ S) : e.edge (s ^ i * z) ∈ q.edges := by
    rw [he, ← e.edge_map]
    exact List.mem_map_of_mem ((hm z).mp hz)
  refine ⟨q, hq, he, ?_, ?_⟩
  · apply (Y.mem_stabilizer_vertex_iff _ _ _).mpr
    apply Reachable.symm
    refine ⟨q.transfer _ ?_⟩
    intro v hv
    rw [he] at hv
    obtain ⟨z, h', rfl⟩ := List.mem_map.mp hv
    by_cases hmem : z ∈ Set.range e.edge
    · obtain ⟨c, rfl⟩ := hmem
      rw [e.edge_map]
      apply (e.heightGraph_adj χ (d a) (d b) i _).mpr
      rw [hd]
      have h₁ := hl c ((hm c).mpr h')
      have h₂ := hu c ((hm c).mpr h')
      omega
    apply edgeSet_mono (e.complement_le_heightGraph χ (d a) (d b) i)
    apply e.map_mem_complement
    rw [complement, edgeSet_deleteEdges]
    exact ⟨p.edges_subset_edgeSet h', hmem⟩
  rintro j (hj | hj)
  · refine ⟨_, _, hz a ha, fun ht => ?_⟩
    have hh := ((e.heightGraph_adj χ (d a) (d b) j _).mp ht).1
    rw [hd] at hh
    omega
  refine ⟨_, _, hz b hb, fun ht => ?_⟩
  have hh := ((e.heightGraph_adj χ (d a) (d b) j _).mp ht).2
  rw [hd] at hh
  omega

end EdgeEmbedding

end B0192.TreeAction
