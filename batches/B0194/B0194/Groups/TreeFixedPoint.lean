module

public import B0194.Lemmas
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Metric

@[expose] public noncomputable section

namespace B0194

universe u

section Trees

variable {V : Type*} {Γ : SimpleGraph V}

theorem eq_of_adj_of_dist_succ (hΓ : Γ.IsTree) {v a b z : V} (ha : Γ.Adj v a)
    (hb : Γ.Adj v b) (hda : Γ.dist z a + 1 = Γ.dist z v) (hdb : Γ.dist z b + 1 = Γ.dist z v) :
    a = b := by
  obtain ⟨p, -, hp⟩ := hΓ.connected.exists_path_of_dist a z
  obtain ⟨q, -, hq⟩ := hΓ.connected.exists_path_of_dist b z
  have h1 : (SimpleGraph.Walk.cons ha p).IsPath := by
    apply SimpleGraph.Walk.isPath_of_length_eq_dist
    rw [SimpleGraph.Walk.length_cons, hp, SimpleGraph.dist_comm, hda, SimpleGraph.dist_comm]
  have h2 : (SimpleGraph.Walk.cons hb q).IsPath := by
    apply SimpleGraph.Walk.isPath_of_length_eq_dist
    rw [SimpleGraph.Walk.length_cons, hq, SimpleGraph.dist_comm, hdb, SimpleGraph.dist_comm]
  have h := congrArg Subtype.val ((hΓ.isAcyclic.subsingleton_path v z).elim ⟨_, h1⟩ ⟨_, h2⟩)
  have h' := congrArg (fun w : Γ.Walk v z => w.snd) h
  simpa only [SimpleGraph.Walk.snd_cons] using h'

theorem dist_eq_add_length (hΓ : Γ.IsTree) (z : V) : ∀ {s w : V} (q : Γ.Walk s w) {u : V}
    (hu : Γ.Adj u s), (SimpleGraph.Walk.cons hu q).IsPath → Γ.dist z s = Γ.dist z u + 1 →
    Γ.dist z w = Γ.dist z u + 1 + q.length := by
  intro s w q
  induction q with
  | nil =>
    intro u hu _ h
    rw [SimpleGraph.Walk.length_nil, add_zero, h]
  | @cons s t w hst q ih =>
    intro u hu hp h
    have hnot := ((SimpleGraph.Walk.cons_isPath_iff _ _).1 hp).2
    rw [SimpleGraph.Walk.support_cons] at hnot
    have htu : t ≠ u := fun htu =>
      hnot (List.mem_cons_of_mem _ (htu ▸ q.start_mem_support))
    rcases hΓ.dist_eq_dist_add_one_of_adj z hst with h1 | h1
    · exact absurd (eq_of_adj_of_dist_succ hΓ hst hu.symm h1.symm h.symm) htu
    · have h3 := ih hst hp.of_cons h1
      rw [SimpleGraph.Walk.length_cons, h3, h]
      ring

theorem exists_dist_lt_max (hΓ : Γ.IsTree) {c c' : V} (h2 : 2 ≤ Γ.dist c c') :
    ∃ m, ∀ z, Γ.dist z m + 1 ≤ max (Γ.dist z c) (Γ.dist z c') := by
  obtain ⟨p, hp, hlen⟩ := hΓ.connected.exists_path_of_dist c c'
  cases p with
  | nil =>
    rw [SimpleGraph.Walk.length_nil] at hlen
    omega
  | @cons _ m _ hcm q =>
    refine ⟨m, fun z => ?_⟩
    rw [SimpleGraph.Walk.length_cons] at hlen
    rcases hΓ.dist_eq_dist_add_one_of_adj z hcm with h1 | h1
    · rw [h1]
      exact le_max_left _ _
    · have h3 := dist_eq_add_length hΓ z q hcm hp h1
      have h4 : Γ.dist z m + 1 ≤ Γ.dist z c' := by omega
      exact h4.trans (le_max_right _ _)

end Trees

namespace TreeAction

variable {G : Type u} [Group G] (T : TreeAction G)

def graphIso (g : G) : T.graph ≃g T.graph where
  toEquiv := MulAction.toPerm g
  map_rel_iff' := by
    intro x y
    exact ⟨fun h => by simpa using T.adj_smul g⁻¹ h, fun h => T.adj_smul g h⟩

theorem dist_smul (g : G) (x y : T.V) : T.graph.dist (g • x) (g • y) = T.graph.dist x y :=
  (T.graphIso g).dist_eq x y

theorem exists_fixed_of_finite (F : Subgroup G) [Finite F] :
    ∃ x : T.V, ∀ g ∈ F, g • x = x := by
  classical
  let : Fintype F := Fintype.ofFinite F
  obtain ⟨x₀⟩ := T.isTree.connected.nonempty
  let r : T.V → ℕ := fun c => Finset.univ.sup fun f : F => T.graph.dist c ((f : G) • x₀)
  have hle : ∀ c (f : F), T.graph.dist c ((f : G) • x₀) ≤ r c := fun c f =>
    Finset.le_sup (f := fun f : F => T.graph.dist c ((f : G) • x₀)) (Finset.mem_univ f)
  have hr : ∀ g ∈ F, ∀ c, r (g • c) ≤ r c := by
    intro g hg c
    apply Finset.sup_le
    intro f _
    show T.graph.dist (g • c) ((f : G) • x₀) ≤ r c
    rw [← T.dist_smul g⁻¹ (g • c), inv_smul_smul, ← mul_smul]
    exact hle c ⟨g⁻¹ * f, F.mul_mem (F.inv_mem hg) f.2⟩
  have hrinv : ∀ g ∈ F, ∀ c, r (g • c) = r c := fun g hg c =>
    le_antisymm (hr g hg c) (by simpa using hr g⁻¹ (F.inv_mem hg) (g • c))
  have hex : ∃ n, ∃ c, r c = n := ⟨_, x₀, rfl⟩
  obtain ⟨c, hc⟩ := Nat.find_spec hex
  have hmin : ∀ c', Nat.find hex ≤ r c' := fun c' => Nat.find_min' hex ⟨c', rfl⟩
  have hclose : ∀ a b, r a = Nat.find hex → r b = Nat.find hex → a = b ∨ T.graph.Adj a b := by
    intro a b ha hb
    by_contra hne
    rw [not_or] at hne
    have h2 : 2 ≤ T.graph.dist a b := by
      have h0 := T.isTree.connected.pos_dist_of_ne hne.1
      have h1 : T.graph.dist a b ≠ 1 := fun h => hne.2 (SimpleGraph.dist_eq_one_iff_adj.1 h)
      omega
    obtain ⟨m, hm⟩ := exists_dist_lt_max T.isTree h2
    have key : ∀ f : F, T.graph.dist m ((f : G) • x₀) + 1 ≤ Nat.find hex := by
      intro f
      have h3 := hm ((f : G) • x₀)
      rw [SimpleGraph.dist_comm (u := (f : G) • x₀), SimpleGraph.dist_comm (u := (f : G) • x₀),
        SimpleGraph.dist_comm (u := (f : G) • x₀)] at h3
      exact h3.trans (max_le ((hle a f).trans ha.le) ((hle b f).trans hb.le))
    have h6 : r m ≤ Nat.find hex - 1 := Finset.sup_le fun f _ => by have := key f; omega
    have h7 := key 1
    have h8 := hmin m
    omega
  refine ⟨c, fun g hg => ?_⟩
  by_contra h1
  have hgc : r (g • c) = Nat.find hex := by rw [hrinv g hg]; exact hc
  have hggc : r (g • g • c) = Nat.find hex := by rw [hrinv g hg, hrinv g hg]; exact hc
  have hadj1 : T.graph.Adj (g • c) c := (hclose _ _ hgc hc).resolve_left h1
  have h2 : g • g • c ≠ g • c := fun h => h1 (MulAction.injective g h)
  have hadj2 : T.graph.Adj (g • g • c) (g • c) := (hclose _ _ hggc hgc).resolve_left h2
  by_cases h3 : g • g • c = c
  · exact T.not_inversion g hadj1.symm rfl h3
  · have hadj3 : T.graph.Adj (g • g • c) c := (hclose _ _ hggc hc).resolve_left h3
    exact T.isTree.isAcyclic.cliqueFree_three _
      (SimpleGraph.is3Clique_triple_iff.2 ⟨hadj1.symm, hadj3.symm, hadj2.symm⟩)

theorem exists_fixed_of_isOfFinOrder {g : G} (hg : IsOfFinOrder g) : ∃ x : T.V, g • x = x := by
  have hfin : (Subgroup.zpowers g : Set G).Finite := by
    rw [← hg.powers_eq_zpowers]
    exact hg.finite_powers
  have : Finite (Subgroup.zpowers g) := hfin.to_subtype
  obtain ⟨x, hx⟩ := T.exists_fixed_of_finite (Subgroup.zpowers g)
  exact ⟨x, hx g (Subgroup.mem_zpowers g)⟩

end TreeAction

end B0194
