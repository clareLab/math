module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace B0156

open Finset

variable {n : ℕ}

def underlyingGraph (E : Finset (Fin n × Fin n)) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel fun x y => (x, y) ∈ E

lemma underlyingGraph_adj {E : Finset (Fin n × Fin n)} {x y : Fin n} :
    (underlyingGraph E).Adj x y ↔ x ≠ y ∧ ((x, y) ∈ E ∨ (y, x) ∈ E) :=
  SimpleGraph.fromRel_adj _ x y

lemma underlyingGraph_mono {E E' : Finset (Fin n × Fin n)} (h : E ⊆ E') :
    underlyingGraph E ≤ underlyingGraph E' := fun x y hxy => by
  rw [underlyingGraph_adj] at hxy ⊢
  rcases hxy with ⟨hne, hxy | hxy⟩
  · exact ⟨hne, Or.inl (h hxy)⟩
  · exact ⟨hne, Or.inr (h hxy)⟩

lemma reachable_of_mem {E : Finset (Fin n × Fin n)} {T : Fin n × Fin n} (hT : T ∈ E) :
    (underlyingGraph E).Reachable T.1 T.2 := by
  by_cases h : T.1 = T.2
  · rw [h]
  · exact (underlyingGraph_adj.mpr ⟨h, Or.inl hT⟩).reachable

lemma abs_sub_le_sum_edges {G : SimpleGraph (Fin n)} (f : Fin n → ℝ) {u v : Fin n}
    (p : G.Walk u v) :
    |f u - f v| ≤ (p.edges.map (Sym2.lift ⟨fun a b => |f a - f b|,
      fun _ _ => abs_sub_comm _ _⟩)).sum := by
  induction p with
  | nil => simp
  | @cons a b c h p ih =>
    simp only [SimpleGraph.Walk.edges_cons, List.map_cons, List.sum_cons, Sym2.lift_mk]
    have := abs_sub_le (f a) (f b) (f c)
    linarith

theorem sq_sub_le_of_reachable {E : Finset (Fin n × Fin n)} {x y : Fin n}
    (h : (underlyingGraph E).Reachable x y) (f : Fin n → ℝ) :
    (f x - f y) ^ 2 ≤ n * ∑ T ∈ E, (f T.1 - f T.2) ^ 2 := by
  classical
  obtain ⟨p⟩ := h
  set q := p.toPath
  set g : Sym2 (Fin n) → ℝ := Sym2.lift ⟨fun a b => |f a - f b|, fun a b => abs_sub_comm _ _⟩
    with hg
  have h1 := abs_sub_le_sum_edges f q.1
  have hnd : q.1.edges.Nodup := q.2.edges_nodup
  rw [← hg, ← List.sum_toFinset g hnd] at h1
  set S := q.1.edges.toFinset with hSdef
  have hS : S.card ≤ n := by
    rw [hSdef, List.toFinset_card_of_nodup hnd, SimpleGraph.Walk.length_edges]
    have := q.2.length_lt
    rw [Fintype.card_fin] at this
    omega
  have h2 : (f x - f y) ^ 2 ≤ (∑ e ∈ S, g e) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  have h3 : (∑ e ∈ S, g e) ^ 2 ≤ S.card * ∑ e ∈ S, g e ^ 2 := sq_sum_le_card_mul_sum_sq
  have h4 : ∑ e ∈ S, g e ^ 2 ≤ ∑ T ∈ E, (f T.1 - f T.2) ^ 2 := by
    have hsub : S ⊆ E.image fun T => s(T.1, T.2) := by
      intro e he
      have he' : e ∈ (underlyingGraph E).edgeSet :=
        q.1.edges_subset_edgeSet (List.mem_toFinset.mp he)
      clear he
      induction e using Sym2.ind with
      | h a b =>
        rw [SimpleGraph.mem_edgeSet, underlyingGraph_adj] at he'
        rcases he' with ⟨-, hab | hba⟩
        · exact mem_image.mpr ⟨(a, b), hab, rfl⟩
        · exact mem_image.mpr ⟨(b, a), hba, Sym2.eq_swap⟩
    calc ∑ e ∈ S, g e ^ 2 ≤ ∑ e ∈ E.image (fun T => s(T.1, T.2)), g e ^ 2 :=
          sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _
      _ ≤ ∑ T ∈ E, g s(T.1, T.2) ^ 2 := sum_image_le_of_nonneg fun _ _ => sq_nonneg _
      _ = ∑ T ∈ E, (f T.1 - f T.2) ^ 2 := by
          refine sum_congr rfl fun T _ => ?_
          rw [hg, Sym2.lift_mk, sq_abs]
  have hS' : (S.card : ℝ) ≤ n := by exact_mod_cast hS
  have h5 : 0 ≤ ∑ e ∈ S, g e ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  calc (f x - f y) ^ 2 ≤ (∑ e ∈ S, g e) ^ 2 := h2
    _ ≤ S.card * ∑ e ∈ S, g e ^ 2 := h3
    _ ≤ n * ∑ e ∈ S, g e ^ 2 := mul_le_mul_of_nonneg_right hS' h5
    _ ≤ n * ∑ T ∈ E, (f T.1 - f T.2) ^ 2 := mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg _)

section Representative

variable (G : SimpleGraph (Fin n)) (L : Finset (Fin n))

noncomputable def componentRepresentative (x : Fin n) : Fin n := by
  classical
  exact (univ.filter fun z => G.Reachable z x ∧ (z ∈ L ↔ x ∈ L)).min' ⟨x, by simp⟩

variable {G L}

lemma componentRepresentative_spec (x : Fin n) :
    G.Reachable (componentRepresentative G L x) x ∧
      (componentRepresentative G L x ∈ L ↔ x ∈ L) := by
  classical
  unfold componentRepresentative
  have h := min'_mem (univ.filter fun z => G.Reachable z x ∧ (z ∈ L ↔ x ∈ L)) ⟨x, by simp⟩
  rw [mem_filter] at h
  convert h.2

lemma componentRepresentative_le {x z : Fin n} (hz : G.Reachable z x) (hzL : z ∈ L ↔ x ∈ L) :
    componentRepresentative G L x ≤ z := by
  classical
  unfold componentRepresentative
  convert min'_le (univ.filter fun z => G.Reachable z x ∧ (z ∈ L ↔ x ∈ L)) z
    (mem_filter.mpr ⟨mem_univ z, hz, hzL⟩)

lemma componentRepresentative_eq {x y : Fin n} (h : G.Reachable x y) (hL : x ∈ L ↔ y ∈ L) :
    componentRepresentative G L x = componentRepresentative G L y := by
  obtain ⟨hx1, hx2⟩ := componentRepresentative_spec (G := G) (L := L) x
  obtain ⟨hy1, hy2⟩ := componentRepresentative_spec (G := G) (L := L) y
  exact le_antisymm (componentRepresentative_le (hy1.trans h.symm) (hy2.trans hL.symm))
    (componentRepresentative_le (hx1.trans h) (hx2.trans hL))

lemma componentRepresentative_idem (x : Fin n) :
    componentRepresentative G L (componentRepresentative G L x) =
      componentRepresentative G L x :=
  componentRepresentative_eq (componentRepresentative_spec x).1 (componentRepresentative_spec x).2

theorem card_image_componentRepresentative_le [DecidableEq G.ConnectedComponent]
    (X : Finset (Fin n)) :
    (X.image (componentRepresentative G L)).card ≤
      2 * (X.image G.connectedComponentMk).card := by
  classical
  have hmaps : Set.MapsTo (fun z => (G.connectedComponentMk z, decide (z ∈ L)))
      (X.image (componentRepresentative G L) : Set (Fin n))
      ((X.image G.connectedComponentMk ×ˢ (univ : Finset Bool) : Finset _) : Set _) := by
    intro z hz
    rw [mem_coe, mem_image] at hz
    obtain ⟨x, hx, rfl⟩ := hz
    rw [mem_coe, mem_product]
    refine ⟨mem_image.mpr ⟨x, hx, ?_⟩, mem_univ _⟩
    exact (SimpleGraph.ConnectedComponent.eq.mpr (componentRepresentative_spec x).1).symm
  have hinj : Set.InjOn (fun z => (G.connectedComponentMk z, decide (z ∈ L)))
      (X.image (componentRepresentative G L) : Set (Fin n)) := by
    intro z₁ hz₁ z₂ hz₂ h12
    rw [mem_coe, mem_image] at hz₁ hz₂
    obtain ⟨x₁, -, rfl⟩ := hz₁
    obtain ⟨x₂, -, rfl⟩ := hz₂
    simp only [Prod.mk.injEq] at h12
    obtain ⟨hc, hd⟩ := h12
    rw [← componentRepresentative_idem (G := G) (L := L) x₁,
      ← componentRepresentative_idem (G := G) (L := L) x₂]
    refine componentRepresentative_eq (SimpleGraph.ConnectedComponent.eq.mp hc) ?_
    simpa using hd
  have h := card_le_card_of_injOn _ hmaps hinj
  rw [card_product, card_univ, Fintype.card_bool] at h
  omega

end Representative

theorem card_image_add_two_mul_le {G G' : SimpleGraph (Fin n)} (hGG : G ≤ G')
    [DecidableEq G.ConnectedComponent] (X : Finset (Fin n))
    (hX : ∀ x ∈ X, ∃ y, G'.Reachable x y ∧ ¬ G.Reachable x y) :
    (X.image G.connectedComponentMk).card + 2 * Nat.card G'.ConnectedComponent ≤
      2 * Nat.card G.ConnectedComponent := by
  classical
  set f : G.ConnectedComponent → G'.ConnectedComponent :=
    SimpleGraph.ConnectedComponent.map (SimpleGraph.Hom.ofLE hGG) with hf
  have hfmk : ∀ v, f (G.connectedComponentMk v) = G'.connectedComponentMk v := fun v => rfl
  set M := X.image G.connectedComponentMk with hM
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  have hA : Fintype.card G.ConnectedComponent =
      ∑ b : G'.ConnectedComponent, (univ.filter fun a => f a = b).card := by
    rw [← card_univ]
    exact card_eq_sum_card_fiberwise fun a _ => mem_coe.mpr (mem_univ (f a))
  have hMs : M.card = ∑ b : G'.ConnectedComponent, (M.filter fun a => f a = b).card :=
    card_eq_sum_card_fiberwise fun a _ => mem_coe.mpr (mem_univ (f a))
  have hpt : ∀ b : G'.ConnectedComponent,
      (M.filter fun a => f a = b).card + 2 ≤ 2 * (univ.filter fun a => f a = b).card := by
    intro b
    have hsub : M.filter (fun a => f a = b) ⊆ univ.filter fun a => f a = b :=
      filter_subset_filter _ (subset_univ M)
    have hle := card_le_card hsub
    induction b using SimpleGraph.ConnectedComponent.ind with
    | h v =>
      have hne : G.connectedComponentMk v ∈ univ.filter fun a => f a = G'.connectedComponentMk v :=
        mem_filter.mpr ⟨mem_univ _, hfmk v⟩
      by_cases hMe : (M.filter fun a => f a = G'.connectedComponentMk v).Nonempty
      · obtain ⟨Γ, hΓ⟩ := hMe
        rw [mem_filter, hM, mem_image] at hΓ
        obtain ⟨⟨x, hx, rfl⟩, hΓv⟩ := hΓ
        obtain ⟨y, hy1, hy2⟩ := hX x hx
        have hx' : G.connectedComponentMk x ∈
            univ.filter fun a => f a = G'.connectedComponentMk v :=
          mem_filter.mpr ⟨mem_univ _, hΓv⟩
        have hy' : G.connectedComponentMk y ∈
            univ.filter fun a => f a = G'.connectedComponentMk v := by
          refine mem_filter.mpr ⟨mem_univ _, ?_⟩
          rw [hfmk, ← hΓv, hfmk]
          exact (SimpleGraph.ConnectedComponent.eq.mpr hy1).symm
        have hxy : G.connectedComponentMk x ≠ G.connectedComponentMk y := fun h =>
          hy2 (SimpleGraph.ConnectedComponent.eq.mp h)
        have h2 : 2 ≤ (univ.filter fun a => f a = G'.connectedComponentMk v).card := by
          have := card_le_card (insert_subset hx' (singleton_subset_iff.mpr hy'))
          rwa [card_pair hxy] at this
        omega
      · rw [not_nonempty_iff_eq_empty] at hMe
        rw [hMe, card_empty]
        have := card_pos.mpr ⟨_, hne⟩
        omega
  have hsum := sum_le_sum fun b (_ : b ∈ (univ : Finset G'.ConnectedComponent)) => hpt b
  rw [sum_add_distrib, ← hMs, sum_const, card_univ, smul_eq_mul, ← mul_sum, ← hA] at hsum
  omega

end B0156
