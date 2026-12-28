module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.Set.Card
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

namespace B0173

open Finset

noncomputable section

variable {n : ℕ}

theorem card_image_le_card_image_of_eq {α β γ : Type*} [DecidableEq β] [DecidableEq γ]
    (X : Finset α) (f : α → β) (g : α → γ) (h : ∀ x ∈ X, ∀ y ∈ X, g x = g y → f x = f y) :
    (X.image f).card ≤ (X.image g).card := by
  classical
  rcases X.eq_empty_or_nonempty with rfl | ⟨a, -⟩
  · simp
  have : Nonempty α := ⟨a⟩
  have hex : ∀ b ∈ X.image f, ∃ a ∈ (X : Set α), f a = b := fun b hb => by
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hb
    exact ⟨x, hx, rfl⟩
  refine card_le_card_of_injOn (fun b => g (Function.invFunOn f (X : Set α) b)) ?_ ?_
  · intro b hb
    exact mem_image_of_mem g (Function.invFunOn_mem (hex b hb))
  · intro b hb b' hb' hbb
    have e1 := Function.invFunOn_eq (hex b hb)
    have e2 := Function.invFunOn_eq (hex b' hb')
    rw [← e1, ← e2]
    exact h _ (Function.invFunOn_mem (hex b hb)) _ (Function.invFunOn_mem (hex b' hb')) hbb

theorem ncard_image_le_ncard_image_of_eq {α β γ : Type*} (X : Finset α) (f : α → β) (g : α → γ)
    (h : ∀ x ∈ X, ∀ y ∈ X, g x = g y → f x = f y) :
    (f '' (X : Set α)).ncard ≤ (g '' (X : Set α)).ncard := by
  classical
  rw [← coe_image, ← coe_image, Set.ncard_coe_finset, Set.ncard_coe_finset]
  exact card_image_le_card_image_of_eq X f g h

theorem connectedComponentMk_surjective (G : SimpleGraph (Fin n)) :
    Function.Surjective G.connectedComponentMk := fun C => by
  obtain ⟨v, hv⟩ := Quot.exists_rep C
  exact ⟨v, hv⟩

theorem card_connectedComponent_le (G : SimpleGraph (Fin n)) :
    Nat.card G.ConnectedComponent ≤ n := by
  have := Nat.card_le_card_of_surjective _ (connectedComponentMk_surjective G)
  simpa using this

theorem card_connectedComponent_merge {G G' : SimpleGraph (Fin n)} (hGG : G ≤ G')
    (X : Finset (Fin n)) (hX : ∀ x ∈ X, ∃ y, G'.Reachable x y ∧ ¬ G.Reachable x y) :
    2 * Nat.card G'.ConnectedComponent +
        (G.connectedComponentMk '' (X : Set (Fin n))).ncard ≤
      2 * Nat.card G.ConnectedComponent := by
  classical
  set π : G.ConnectedComponent → G'.ConnectedComponent :=
    fun C => C.map (SimpleGraph.Hom.ofLE hGG) with hπ
  have hπmk : ∀ v, π (G.connectedComponentMk v) = G'.connectedComponentMk v := fun v => rfl
  set T := X.image G.connectedComponentMk with hT
  rw [← coe_image, Set.ncard_coe_finset, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    ← card_univ, ← card_univ]
  have h1 := card_eq_sum_card_fiberwise (f := π) (s := (univ : Finset G.ConnectedComponent))
    (t := (univ : Finset G'.ConnectedComponent)) (by intro _ _; exact mem_univ _)
  have h2 := card_eq_sum_card_fiberwise (f := π) (s := T)
    (t := (univ : Finset G'.ConnectedComponent)) (by intro _ _; exact mem_univ _)
  rw [← hT, h1, h2, mul_sum, card_eq_sum_ones (univ : Finset G'.ConnectedComponent), mul_sum,
    ← sum_add_distrib]
  refine sum_le_sum fun C' _ => ?_
  have hsub : T.filter (fun a => π a = C') ⊆ univ.filter (fun a => π a = C') :=
    fun a ha => mem_filter.2 ⟨mem_univ _, (mem_filter.1 ha).2⟩
  have hcard := card_le_card hsub
  obtain ⟨v, rfl⟩ := connectedComponentMk_surjective G' C'
  have hne : 1 ≤ (univ.filter (fun a => π a = G'.connectedComponentMk v)).card :=
    card_pos.2 ⟨G.connectedComponentMk v, mem_filter.2 ⟨mem_univ _, hπmk v⟩⟩
  rcases (T.filter (fun a => π a = G'.connectedComponentMk v)).eq_empty_or_nonempty with h0 | h0
  · rw [h0, card_empty]
    omega
  · obtain ⟨C, hC⟩ := h0
    obtain ⟨hCT, hCπ⟩ := mem_filter.1 hC
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hCT
    obtain ⟨y, hy1, hy2⟩ := hX x hx
    have htwo : 2 ≤ (univ.filter (fun a => π a = G'.connectedComponentMk v)).card := by
      have hpair : ({G.connectedComponentMk x, G.connectedComponentMk y} :
          Finset G.ConnectedComponent) ⊆
            univ.filter (fun a => π a = G'.connectedComponentMk v) := by
        intro a ha
        rw [mem_insert, mem_singleton] at ha
        refine mem_filter.2 ⟨mem_univ _, ?_⟩
        rcases ha with rfl | rfl
        · exact hCπ
        · rw [hπmk, ← hCπ, hπmk]
          exact (SimpleGraph.ConnectedComponent.eq.2 hy1).symm
      have hxy : G.connectedComponentMk x ≠ G.connectedComponentMk y := fun h =>
        hy2 (SimpleGraph.ConnectedComponent.eq.1 h)
      have := card_le_card hpair
      rwa [card_pair hxy] at this
    omega

theorem sum_ncard_image_connectedComponent_le (H : ℕ → SimpleGraph (Fin n))
    (hH : ∀ k, H k ≤ H (k + 1)) (X : ℕ → Finset (Fin n))
    (hX : ∀ k, ∀ x ∈ X k, ∃ y, (H (k + 1)).Reachable x y ∧ ¬ (H k).Reachable x y) (N : ℕ) :
    ∑ k ∈ range N, ((H k).connectedComponentMk '' (X k : Set (Fin n))).ncard ≤ 2 * n := by
  have key : ∀ N, 2 * Nat.card (H N).ConnectedComponent +
      ∑ k ∈ range N, ((H k).connectedComponentMk '' (X k : Set (Fin n))).ncard ≤
        2 * Nat.card (H 0).ConnectedComponent := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [sum_range_succ]
      have := card_connectedComponent_merge (hH N) (X N) (hX N)
      omega
  have h0 := card_connectedComponent_le (H 0)
  have := key N
  omega

open scoped Classical in
def componentRep (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (x : Fin n) : Fin n :=
  if h : (S.filter fun z => G.Reachable x z).Nonempty then
    (S.filter fun z => G.Reachable x z).min' h
  else x

theorem componentRep_spec (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) {x : Fin n}
    (hx : x ∈ S) : componentRep G S x ∈ S ∧ G.Reachable x (componentRep G S x) := by
  classical
  unfold componentRep
  have hne : (S.filter fun z => G.Reachable x z).Nonempty :=
    ⟨x, mem_filter.2 ⟨hx, SimpleGraph.Reachable.refl x⟩⟩
  rw [dite_eq_left hne]
  exact mem_filter.1 (min'_mem _ hne)

theorem componentRep_eq (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) {x y : Fin n}
    (hx : x ∈ S) (hxy : G.Reachable x y) : componentRep G S x = componentRep G S y := by
  classical
  unfold componentRep
  have hf : (S.filter fun z => G.Reachable x z) = S.filter fun z => G.Reachable y z :=
    filter_congr fun z _ => ⟨fun h => hxy.symm.trans h, fun h => hxy.trans h⟩
  have hne : (S.filter fun z => G.Reachable y z).Nonempty :=
    hf ▸ ⟨x, mem_filter.2 ⟨hx, SimpleGraph.Reachable.refl x⟩⟩
  simp only [hf]
  rw [dite_eq_left hne, dite_eq_left hne]

theorem ncard_image_componentRep_le (G : SimpleGraph (Fin n)) (S X : Finset (Fin n)) :
    (componentRep G S '' ((X.filter fun x => x ∈ S) : Set (Fin n))).ncard ≤
      (G.connectedComponentMk '' (X : Set (Fin n))).ncard := by
  refine (ncard_image_le_ncard_image_of_eq (X.filter fun x => x ∈ S) _ _
    fun x hx _ _ h => componentRep_eq G S (mem_filter.1 hx).2
      (SimpleGraph.ConnectedComponent.eq.1 h)).trans ?_
  refine Set.ncard_le_ncard (Set.image_mono ?_) (Set.toFinite _)
  intro x hx
  exact (mem_filter.1 hx).1

end

end B0173
