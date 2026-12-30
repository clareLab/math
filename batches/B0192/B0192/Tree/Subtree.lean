module

public import B0192.Propositions
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph

@[expose] public section

namespace B0192

universe u

open MulAction SimpleGraph

namespace TreeAction

variable {H : Type u} [Group H] (T : TreeAction H)

def subtree (W : Set T.V) (hW : ∀ (h : H) x, x ∈ W → h • x ∈ W)
    (hc : (T.graph.induce W).Connected) : TreeAction H where
  V := W
  graph := T.graph.induce W
  isTree := ⟨hc, T.isTree.isAcyclic.induce W⟩
  action :=
    { smul := fun h x => ⟨h • (x : T.V), hW h x x.2⟩
      one_smul := fun x => Subtype.ext (one_smul H (x : T.V))
      mul_smul := fun h h' x => Subtype.ext (mul_smul h h' (x : T.V)) }
  map_adj g _ _ h := T.map_adj g h
  no_inversion g _ _ h e e' :=
    T.no_inversion g h (congrArg Subtype.val e) (congrArg Subtype.val e')

def ofSubtree {W : Set T.V} {hW : ∀ (h : H) x, x ∈ W → h • x ∈ W}
    {hc : (T.graph.induce W).Connected} (x : (T.subtree W hW hc).V) : W :=
  x

def toSubtree {W : Set T.V} (hW : ∀ (h : H) x, x ∈ W → h • x ∈ W)
    (hc : (T.graph.induce W).Connected) (x : W) : (T.subtree W hW hc).V :=
  x

theorem ofSubtree_smul {W : Set T.V} {hW : ∀ (h : H) x, x ∈ W → h • x ∈ W}
    {hc : (T.graph.induce W).Connected} (h : H) (x : (T.subtree W hW hc).V) :
    (T.ofSubtree (h • x) : T.V) = h • (T.ofSubtree x : T.V) :=
  rfl

theorem mem_stabilizer_subtree_iff {W : Set T.V} {hW : ∀ (h : H) x, x ∈ W → h • x ∈ W}
    {hc : (T.graph.induce W).Connected} (x : (T.subtree W hW hc).V) (h : H) :
    h ∈ stabilizer H x ↔ h ∈ stabilizer H (T.ofSubtree x : T.V) := by
  rw [mem_stabilizer_iff, mem_stabilizer_iff, ← ofSubtree_smul]
  exact ⟨fun e => congrArg (fun y => (T.ofSubtree y : T.V)) e, fun e => Subtype.ext e⟩

theorem subtree_ext {W : Set T.V} {hW : ∀ (h : H) x, x ∈ W → h • x ∈ W}
    {hc : (T.graph.induce W).Connected} {x y : (T.subtree W hW hc).V}
    (h : (T.ofSubtree x : T.V) = T.ofSubtree y) : x = y :=
  Subtype.ext h

theorem subtree_adj_iff {W : Set T.V} {hW : ∀ (h : H) x, x ∈ W → h • x ∈ W}
    {hc : (T.graph.induce W).Connected} (x y : (T.subtree W hW hc).V) :
    (T.subtree W hW hc).graph.Adj x y ↔ T.graph.Adj (T.ofSubtree x) (T.ofSubtree y) :=
  Iff.rfl

def smulHom (h : H) : T.graph →g T.graph :=
  ⟨fun x => h • x, T.map_adj h⟩

theorem smulHom_apply (h : H) (x : T.V) : T.smulHom h x = h • x :=
  rfl

def smulWalk (g : H) {a b : T.V} (p : T.graph.Walk a b) : T.graph.Walk (g • a) (g • b) :=
  p.map (T.smulHom g)

theorem support_smulWalk (g : H) {a b : T.V} (p : T.graph.Walk a b) :
    (T.smulWalk g p).support = p.support.map (g • ·) :=
  Walk.support_map _ _

theorem smulWalk_isPath (g : H) {a b : T.V} {p : T.graph.Walk a b} (hp : p.IsPath) :
    (T.smulWalk g p).IsPath :=
  (Walk.isPath_map_iff_of_injective (MulAction.injective g)).2 hp

theorem support_subset_of_isPath [DecidableEq T.V] {a c a' c' : T.V} (r : T.graph.Walk a c)
    (hr : r.IsPath) (w : T.graph.Walk a' c') (ha : a' = a) (hc : c' = c) :
    r.support ⊆ w.support := by
  subst ha hc
  have : r = w.bypass := (T.isTree.existsUnique_path _ _).unique hr w.bypass_isPath
  rw [this]
  exact w.support_bypass_subset_support

theorem exists_isPath (a c : T.V) : ∃ r : T.graph.Walk a c, r.IsPath :=
  (T.isTree.existsUnique_path a c).exists

noncomputable def path (a c : T.V) : T.graph.Walk a c :=
  (T.exists_isPath a c).choose

theorem path_isPath (a c : T.V) : (T.path a c).IsPath :=
  (T.exists_isPath a c).choose_spec

def orbitHull (x₀ : T.V) : Set T.V :=
  {v | ∃ h : H, v ∈ (T.path x₀ (h • x₀)).support}

theorem mem_orbitHull_self (x₀ : T.V) : x₀ ∈ T.orbitHull x₀ :=
  ⟨1, (T.path x₀ _).start_mem_support⟩

theorem smul_mem_orbitHull (x₀ : T.V) (g : H) {v : T.V} (hv : v ∈ T.orbitHull x₀) :
    g • v ∈ T.orbitHull x₀ := by
  classical
  obtain ⟨h, hv⟩ := hv
  let m := T.smulWalk g (T.path x₀ (h • x₀))
  have hm : m.IsPath := T.smulWalk_isPath g (T.path_isPath _ _)
  have hsub := T.support_subset_of_isPath m hm
    ((T.path x₀ (g • x₀)).reverse.append (T.path x₀ (g • h • x₀))) rfl rfl
  have hgv : g • v ∈ m.support := by
    rw [support_smulWalk]
    exact List.mem_map_of_mem hv
  rcases (Walk.mem_support_append_iff _ _).1 (hsub hgv) with h1 | h1
  · rw [Walk.support_reverse, List.mem_reverse] at h1
    exact ⟨g, h1⟩
  · exact ⟨g * h, by rwa [mul_smul]⟩

theorem orbitHull_connected (x₀ : T.V) : (T.graph.induce (T.orbitHull x₀)).Connected := by
  refine induce_connected_of_patches x₀ (T.mem_orbitHull_self x₀) fun {v} hv => ?_
  obtain ⟨h, hv'⟩ := hv
  refine ⟨{w | w ∈ (T.path x₀ (h • x₀)).support}, fun w hw => ⟨h, hw⟩,
    (T.path x₀ _).start_mem_support, hv', ?_⟩
  exact (T.path x₀ (h • x₀)).connected_induce_support.preconnected _ _

theorem exists_finset_orbitHull (x₀ : T.V) (S : Finset H)
    (hS : Subgroup.closure (S : Set H) = ⊤) :
    ∃ F : Finset T.V, (∀ f ∈ F, f ∈ T.orbitHull x₀) ∧
      ∀ v ∈ T.orbitHull x₀, ∃ g : H, ∃ f ∈ F, v = g • f := by
  classical
  let F : Finset T.V := insert x₀ (S.biUnion fun s => (T.path x₀ (s • x₀)).support.toFinset)
  refine ⟨F, fun f hf => ?_, ?_⟩
  · rcases Finset.mem_insert.1 hf with rfl | hf
    · exact T.mem_orbitHull_self _
    · obtain ⟨s, -, hs⟩ := Finset.mem_biUnion.1 hf
      exact ⟨s, List.mem_toFinset.1 hs⟩
  rintro v ⟨h, hv⟩
  have key : ∀ h : H, ∀ v ∈ (T.path x₀ (h • x₀)).support, ∃ g : H, ∃ f ∈ F, v = g • f := by
    intro h
    have hh : h ∈ Subgroup.closure (S : Set H) := by rw [hS]; exact Subgroup.mem_top h
    induction hh using Subgroup.closure_induction with
    | mem s hs =>
      intro v hv
      exact ⟨1, v, Finset.mem_insert_of_mem (Finset.mem_biUnion.2
        ⟨s, hs, List.mem_toFinset.2 hv⟩), (one_smul H v).symm⟩
    | one =>
      intro v hv
      have hsub := T.support_subset_of_isPath _ (T.path_isPath x₀ ((1 : H) • x₀))
        (Walk.nil : T.graph.Walk x₀ x₀) rfl (one_smul H x₀).symm
      have hv' := hsub hv
      rw [Walk.support_nil, List.mem_singleton] at hv'
      exact ⟨1, x₀, Finset.mem_insert_self _ _, by rw [hv', one_smul]⟩
    | mul a b _ _ iha ihb =>
      intro v hv
      have hsub := T.support_subset_of_isPath _ (T.path_isPath x₀ ((a * b) • x₀))
        ((T.path x₀ (a • x₀)).append (T.smulWalk a (T.path x₀ (b • x₀)))) rfl
          (mul_smul a b x₀).symm
      have hv' := hsub hv
      rcases (Walk.mem_support_append_iff _ _).1 hv' with hv' | hv'
      · exact iha v hv'
      · rw [support_smulWalk] at hv'
        obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hv'
        obtain ⟨g, f, hf, rfl⟩ := ihb w hw
        exact ⟨a * g, f, hf, (mul_smul a g f).symm⟩
    | inv a _ iha =>
      intro v hv
      have hsub := T.support_subset_of_isPath _ (T.path_isPath x₀ (a⁻¹ • x₀))
        (T.smulWalk a⁻¹ (T.path x₀ (a • x₀)).reverse) (inv_smul_smul a x₀) rfl
      have hv' := hsub hv
      rw [support_smulWalk, Walk.support_reverse] at hv'
      obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hv'
      obtain ⟨g, f, hf, rfl⟩ := iha w (List.mem_reverse.1 hw)
      exact ⟨a⁻¹ * g, f, hf, (mul_smul a⁻¹ g f).symm⟩
  exact key h v hv

end TreeAction

end B0192
