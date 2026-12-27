module

public import B0152.Gluing.Initial
public import B0152.Multigraph.Ball

@[expose] public section

namespace B0152

open B0073 Finset

namespace GluingData

variable {G : GluingData}

structure Admissible (G : GluingData) (height : ∀ i, (G.layer i).V → ℕ) (L g Δ₀ : ℕ) : Prop where
  girth : ∀ i, CycleBound (G.layer i).augmentedEnds Set.univ g
  height_hub : ∀ i, height i (G.hub i) = L
  height_le : ∀ i a, height i ((G.layer i).augmentedEnds a).1 ≤
      height i ((G.layer i).augmentedEnds a).2 + 1 ∧
    height i ((G.layer i).augmentedEnds a).2 ≤ height i ((G.layer i).augmentedEnds a).1 + 1
  height_src : ∀ i d, height i ((G.layer i).src d) = 0
  height_snk : ∀ i d, height i ((G.layer i).snk d) = 0
  src_ne_snk : ∀ i d, (G.layer i).src d ≠ (G.layer i).snk d
  degree : ∀ i v, v ≠ G.hub i → (univ.filter fun a => ((G.layer i).augmentedEnds a).1 = v ∨
    ((G.layer i).augmentedEnds a).2 = v).card ≤ Δ₀
  le_two_mul : g ≤ 2 * L
  three_le : 3 ≤ g
  base_injective : Function.Injective G.baseDemand

def vertexHeight (height : ∀ i, (G.layer i).V → ℕ) (L : ℕ) : G.Vertex → ℕ
  | .inl () => L
  | .inr (.inl ⟨i, _, v⟩) => height i v.1
  | .inr (.inr _) => 0

def hubFree (τ : G.Stage) : Set G.Edge :=
  {s | s ∈ present τ ∧ (edgeEnds s).1 ≠ .inl () ∧ (edgeEnds s).2 ≠ .inl ()}

variable {height : ∀ i, (G.layer i).V → ℕ} {L g Δ₀ : ℕ}

namespace Admissible

variable (hA : G.Admissible height L g Δ₀)
include hA

theorem pos : 0 < L := by
  have := hA.le_two_mul
  have := hA.three_le
  omega

theorem src_ne_hub (i : G.I) (d : (G.layer i).S) : (G.layer i).src d ≠ G.hub i := fun h => by
  have h1 := hA.height_src i d
  rw [h, hA.height_hub] at h1
  exact hA.pos.ne' h1

theorem snk_ne_hub (i : G.I) (d : (G.layer i).S) : (G.layer i).snk d ≠ G.hub i := fun h => by
  have h1 := hA.height_snk i d
  rw [h, hA.height_hub] at h1
  exact hA.pos.ne' h1

theorem vertexHeight_copy (i : G.I) (x : Fin (G.copies i)) (v : (G.layer i).V) :
    vertexHeight height L (copy i x v) = height i v := by
  by_cases h : v = G.hub i
  · rw [h, copy_hub, hA.height_hub]
    rfl
  · rw [copy_of_ne x h]
    rfl

theorem vertexHeight_baseSource (m : Fin G.sessions) :
    vertexHeight height L (baseSource m) = 0 := by
  unfold baseSource
  rw [hA.vertexHeight_copy, hA.height_src]

theorem vertexHeight_baseTarget (m : Fin G.sessions) :
    vertexHeight height L (baseTarget m) = 0 := by
  unfold baseTarget
  rw [hA.vertexHeight_copy, hA.height_snk]

theorem edge_lipschitz (s : G.Edge) :
    vertexHeight height L (edgeEnds s).1 ≤ vertexHeight height L (edgeEnds s).2 + 1 ∧
      vertexHeight height L (edgeEnds s).2 ≤ vertexHeight height L (edgeEnds s).1 + 1 := by
  rcases s with ⟨i, x, a⟩ | ⟨i, m, x, d, b⟩
  · simp only [edgeEnds, hA.vertexHeight_copy]
    exact hA.height_le i a
  · cases b <;> simp only [edgeEnds, hA.vertexHeight_copy, hA.vertexHeight_baseSource,
      hA.vertexHeight_baseTarget, hA.height_src, hA.height_snk] <;> omega

theorem height_le_of_isWalk {x y : G.Vertex} {s : List (G.Edge × G.Vertex)}
    (h : IsWalk edgeEnds x s y) :
    vertexHeight height L x ≤ vertexHeight height L y + s.length ∧
      vertexHeight height L y ≤ vertexHeight height L x + s.length := by
  induction h with
  | nil u => simp
  | @cons u w z a s ha hs ih =>
    have := hA.edge_lipschitz a
    simp only [List.length_cons]
    rcases ha with ha | ha <;> rw [ha] at this <;> simp only at this <;> omega

theorem two_mul_le_length {x y : G.Vertex} {s : List (G.Edge × G.Vertex)}
    (h : IsWalk edgeEnds x s y) (hx : vertexHeight height L x = 0)
    (hy : vertexHeight height L y = 0) (hmem : (.inl () : G.Vertex) ∈ walkVertices x s) :
    2 * L ≤ s.length := by
  obtain ⟨t, ht, r, hr⟩ := h.exists_prefix hmem
  subst hr
  obtain ⟨z, h1, h2⟩ := IsWalk.of_append h
  have hz := IsWalk.eq_of_isWalk h1 ht
  subst hz
  have e1 := (hA.height_le_of_isWalk ht).2
  have e2 := (hA.height_le_of_isWalk h2).1
  have hL : vertexHeight height L (.inl () : G.Vertex) = L := rfl
  rw [hL] at e1 e2
  simp only [List.length_append]
  omega

theorem mem_hubFree {τ : G.Stage} {x y : G.Vertex} {s : List (G.Edge × G.Vertex)}
    (h : IsWalk edgeEnds x s y) (hm : ∀ q ∈ s, q.1 ∈ present τ)
    (hx : vertexHeight height L x = 0) (hy : vertexHeight height L y = 0)
    (hlen : s.length < 2 * L) : ∀ q ∈ s, q.1 ∈ hubFree τ := by
  have hnot : (.inl () : G.Vertex) ∉ walkVertices x s := fun hmem => by
    have := hA.two_mul_le_length h hx hy hmem
    omega
  intro q hq
  obtain ⟨h1, h2⟩ := IsWalk.ends_mem h hq
  exact ⟨hm q hq, fun e => hnot (e ▸ h1), fun e => hnot (e ▸ h2)⟩

theorem mem_ball_hubFree {τ : G.Stage} {x y : G.Vertex} {r : ℕ}
    (h : ¬WalkBound edgeEnds (present τ) x y (r + 1)) (hx : vertexHeight height L x = 0)
    (hy : vertexHeight height L y = 0) (hr : r < 2 * L) : y ∈ ball edgeEnds (hubFree τ) x r := by
  unfold WalkBound at h
  push Not at h
  obtain ⟨s, hs, hm, hl⟩ := h
  exact mem_ball.2 ⟨s, hs, hA.mem_hubFree hs hm hx hy (by omega), by omega⟩

end Admissible

theorem edgeEnds_ne_leaf (s : G.Edge) (m : Fin G.sessions) (b : Bool) :
    (edgeEnds s).1 ≠ leaf m b ∧ (edgeEnds s).2 ≠ leaf m b := by
  rcases s with ⟨i, x, a⟩ | ⟨i, m', x, d, b'⟩
  · exact ⟨copy_ne_leaf _ _ _ _ _, copy_ne_leaf _ _ _ _ _⟩
  · cases b' <;> exact ⟨copy_ne_leaf _ _ _ _ _, copy_ne_leaf _ _ _ _ _⟩

theorem card_neighborSet_le {V A : Type*} [Fintype V] [DecidableEq V] [DecidableEq A]
    (ends : A → V × V) (S : Set A) (z : V) (T : Finset A)
    (hT : ∀ a ∈ S, (ends a).1 = z ∨ (ends a).2 = z → a ∈ T) :
    (neighborSet ends S z).card ≤ T.card := by
  let other : A → V := fun a => if (ends a).1 = z then (ends a).2 else (ends a).1
  calc (neighborSet ends S z).card ≤ (T.image other).card := by
        refine card_le_card fun y hy => ?_
        obtain ⟨a, ha, hj⟩ := mem_neighborSet.1 hy
        refine mem_image.2 ⟨a, hT a ha ?_, ?_⟩
        · rcases hj with hj | hj <;> rw [hj] <;> simp
        · rcases hj with hj | hj <;> simp only [other, hj]
          · simp
          · by_cases hyz : y = z <;> simp [hyz]
    _ ≤ _ := card_image_le

open Classical in
theorem Admissible.card_layerEdge_le (hA : G.Admissible height L g Δ₀) (z : G.Vertex)
    (hz : z ≠ .inl ()) :
    (univ.filter fun s : G.Edge => s.isLeft ∧ ((edgeEnds s).1 = z ∨ (edgeEnds s).2 = z)).card ≤
      Δ₀ := by
  rcases z with ⟨⟩ | ⟨i, x, v, hv⟩ | ⟨m, b⟩
  · exact absurd rfl hz
  · have hzc : (.inr (.inl ⟨i, x, ⟨v, hv⟩⟩) : G.Vertex) = copy i x v := (copy_of_ne x hv).symm
    rw [hzc]
    calc _ ≤ ((univ.filter fun a : (G.layer i).E ⊕ (G.layer i).S =>
            ((G.layer i).augmentedEnds a).1 = v ∨ ((G.layer i).augmentedEnds a).2 = v).image
              fun a => (.inl ⟨i, x, a⟩ : G.Edge)).card := by
          refine card_le_card fun s hs => ?_
          simp only [mem_filter, mem_univ, true_and] at hs
          obtain ⟨hl, he⟩ := hs
          rcases s with ⟨i', x', a⟩ | ⟨i', m, x', d, b⟩
          · simp only [edgeEnds] at he
            have hi : i' = i := by
              rcases he with he | he
              · exact (eq_of_copy_eq hv he.symm).symm
              · exact (eq_of_copy_eq hv he.symm).symm
            subst hi
            refine mem_image.2 ⟨a, mem_filter.2 ⟨mem_univ _, ?_⟩, ?_⟩
            · rcases he with he | he
              · exact Or.inl (copy_inj hv he.symm).2.symm
              · exact Or.inr (copy_inj hv he.symm).2.symm
            · have hx : x = x' := by
                rcases he with he | he
                · exact (copy_inj hv he.symm).1
                · exact (copy_inj hv he.symm).1
              rw [hx]
          · simp at hl
      _ ≤ _ := card_image_le
      _ ≤ Δ₀ := hA.degree i v hv
  · refine le_trans (le_of_eq (card_eq_zero.2 (filter_eq_empty_iff.2 fun s _ hs => ?_)))
      (Nat.zero_le _)
    have := edgeEnds_ne_leaf s m b
    rcases hs.2 with h | h
    · exact this.1 h
    · exact this.2 h

end GluingData

end B0152
