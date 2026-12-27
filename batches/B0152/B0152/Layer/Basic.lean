module

public import B0073.Separation.Characteristic
public import B0152.Multigraph.Cycle
public import B0152.Multigraph.Girth

@[expose] public section

namespace B0152

open B0073 B0073.Construction Finset

namespace Layer

open Classical

noncomputable section

variable (p k : ℕ) [Fact p.Prime]

abbrev Vertex : Type := BaseVertex p k ⊕ Unit ⊕ (PathIndex p k × Fin (pathLength k - 1))

def toVertex : Vertex p k → Construction.Vertex p k
  | .inl x => .inl x
  | .inr (.inl u) => .inr (.inl u)
  | .inr (.inr y) => .inr (.inr (.inl y))

def ofVertex : Construction.Vertex p k → Vertex p k
  | .inl x => .inl x
  | .inr (.inl u) => .inr (.inl u)
  | .inr (.inr (.inl y)) => .inr (.inr y)
  | .inr (.inr (.inr (d, b))) => .inl (if b then earlyEnd p k d else lateEnd p k d)

abbrev network : Network where
  V := Vertex p k
  E := CoreEdge p k
  S := Demand p k
  ends e := (ofVertex p k (edgeEnds p k (edgeOfCore p k e)).1,
    ofVertex p k (edgeEnds p k (edgeOfCore p k e)).2)
  cap _ := 1
  src d := .inl (earlyEnd p k d)
  snk d := .inl (lateEnd p k d)

def hub : Vertex p k := .inr (.inl ())

def height (v : Vertex p k) : ℕ := Construction.height p k (toVertex p k v)

variable {p k}

theorem toVertex_injective : Function.Injective (toVertex p k) := by
  intro x y h
  rcases x with x | ⟨⟩ | x <;> rcases y with y | ⟨⟩ | y <;> simp_all [toVertex]

theorem toVertex_ofVertex (x : Construction.Vertex p k) :
    toVertex p k (ofVertex p k x) = coreVertex p k x := by
  rcases x with x | ⟨⟩ | y | ⟨d, b⟩ <;> rfl

theorem coreVertex_edgeEnds (e : CoreEdge p k) :
    coreVertex p k (edgeEnds p k (edgeOfCore p k e)).1 = (edgeEnds p k (edgeOfCore p k e)).1 ∧
      coreVertex p k (edgeEnds p k (edgeOfCore p k e)).2 =
        (edgeEnds p k (edgeOfCore p k e)).2 := by
  rcases e with x | ⟨π, t⟩
  · exact ⟨rfl, rfl⟩
  · exact ⟨coreVertex_pathVertex π t.val, coreVertex_pathVertex π (t.val + 1)⟩

theorem toVertex_augmentedEnds (a : (network p k).E ⊕ (network p k).S) :
    (toVertex p k ((network p k).augmentedEnds a).1,
      toVertex p k ((network p k).augmentedEnds a).2) = (coreNetwork p k).augmentedEnds a := by
  rcases a with e | d
  · show (toVertex p k (ofVertex p k _), toVertex p k (ofVertex p k _)) = _
    rw [toVertex_ofVertex, toVertex_ofVertex, (coreVertex_edgeEnds e).1,
      (coreVertex_edgeEnds e).2]
    rfl
  · rfl

theorem toVertex_augmentedEnds_fst (a : (network p k).E ⊕ (network p k).S) :
    toVertex p k ((network p k).augmentedEnds a).1 = ((coreNetwork p k).augmentedEnds a).1 :=
  congrArg Prod.fst (toVertex_augmentedEnds a)

theorem toVertex_augmentedEnds_snd (a : (network p k).E ⊕ (network p k).S) :
    toVertex p k ((network p k).augmentedEnds a).2 = ((coreNetwork p k).augmentedEnds a).2 :=
  congrArg Prod.snd (toVertex_augmentedEnds a)

theorem girth (hk : 2 ≤ k) : CycleBound (network p k).augmentedEnds Set.univ (k + 4) := by
  intro n c v hc _
  have key : ∀ j, (coreNetwork p k).augmentedEnds (c j) =
      (toVertex p k (v j), toVertex p k (v (j + 1))) ∨ (coreNetwork p k).augmentedEnds (c j) =
      (toVertex p k (v (j + 1)), toVertex p k (v j)) := by
    intro j
    have e := toVertex_augmentedEnds (c j)
    rcases hc.2.2 j with h | h
    · left
      rw [← e, h]
    · right
      rw [← e, h]
  exact le_of_isCycle hk (v := toVertex p k ∘ v) ⟨hc.1, toVertex_injective.comp hc.2.1, key⟩

theorem height_hub : height p k (hub p k) = pathLength k := rfl

theorem height_src (d : Demand p k) : height p k ((network p k).src d) = 0 := rfl

theorem height_snk (d : Demand p k) : height p k ((network p k).snk d) = 0 := rfl

theorem height_le (a : (network p k).E ⊕ (network p k).S) :
    height p k ((network p k).augmentedEnds a).1 ≤
        height p k ((network p k).augmentedEnds a).2 + 1 ∧
      height p k ((network p k).augmentedEnds a).2 ≤
        height p k ((network p k).augmentedEnds a).1 + 1 := by
  have h := augmentedAdj_ends a
  unfold height
  rw [toVertex_augmentedEnds_fst, toVertex_augmentedEnds_snd]
  exact ⟨h.1.2.1, h.2.2.1⟩

theorem src_ne_snk (d : Demand p k) : (network p k).src d ≠ (network p k).snk d := fun h =>
  (adj_earlyEnd_lateEnd d).ne (Sum.inl_injective h)

theorem coreNetwork_isCycle_bound (hk : 2 ≤ k) :
    ∀ (n : ℕ) (c : Fin (n + 1) → (coreNetwork p k).E ⊕ (coreNetwork p k).S)
      (v : Fin (n + 1) → Construction.Vertex p k),
      IsCycle (coreNetwork p k).augmentedEnds c v → k + 4 ≤ n + 1 :=
  fun _ _ _ h => le_of_isCycle hk h

theorem card_lazebnikUstimenko_neighbors (hk : 2 ≤ k) (b : BaseVertex p k) :
    (univ.filter fun b' => (lazebnikUstimenko (codingField p k) k).Adj b b').card ≤
      fieldOrder p k := by
  rcases b with l | r
  · calc _ ≤ (univ.image fun a : codingField p k => (.inr (rightNeighborVertex l.1 a) :
          BaseVertex p k)).card := by
          refine card_le_card fun b' hb' => ?_
          have hadj := (mem_filter.1 hb').2
          rcases b' with l' | r'
          · simp [lazebnikUstimenko] at hadj
          · exact mem_image.2 ⟨coordinate r'.1 0, mem_univ _,
              congrArg Sum.inr (eq_rightNeighborVertex hadj).symm⟩
      _ ≤ _ := card_image_le
      _ = _ := by rw [card_univ, card_codingField]
  · calc _ ≤ (univ.image fun a : codingField p k => (.inl (leftNeighborVertex r.1 a) :
          BaseVertex p k)).card := by
          refine card_le_card fun b' hb' => ?_
          have hadj := (mem_filter.1 hb').2
          rcases b' with l' | r'
          · exact mem_image.2 ⟨coordinate l'.1 0, mem_univ _,
              congrArg Sum.inl (eq_leftNeighborVertex hk hadj.symm).symm⟩
          · simp [lazebnikUstimenko] at hadj
      _ ≤ _ := card_image_le
      _ = _ := by rw [card_univ, card_codingField]

theorem card_pathIndex_at (b : BaseVertex p k) :
    (univ.filter fun π : PathIndex p k => π.1.1 = b).card ≤ 2 * fieldOrder p k := by
  calc _ ≤ (univ : Finset (Bool × Fin (earlyCount p k))).card :=
        card_le_card_of_injOn (fun π => π.2) (fun _ _ => mem_coe.2 (mem_univ _))
          fun π hπ π' hπ' h => by
            have e1 := (mem_filter.1 (mem_coe.1 hπ)).2
            have e2 := (mem_filter.1 (mem_coe.1 hπ')).2
            exact Prod.ext (Subtype.ext (e1.trans e2.symm)) h
    _ = 2 * earlyCount p k := by simp [card_univ]
    _ ≤ _ := Nat.mul_le_mul_left _ earlyCount_le_fieldOrder

theorem card_augmentedNeighbors_le (hk : 2 ≤ k) (x : Construction.Vertex p k)
    (hx : ∀ y, x ≠ .inr (.inr (.inr y))) (hh : x ≠ .inr (.inl ())) :
    (univ.filter fun y => AugmentedAdj p k x y ∧ AugmentedAdj p k y x).card ≤
      3 * fieldOrder p k + 2 := by
  have hL := three_le_pathLength hk
  rcases x with b | ⟨⟩ | ⟨π, s⟩ | y
  · let S₁ := (univ.filter fun b' => (lazebnikUstimenko (codingField p k) k).Adj b b').image
      fun b' => (.inl b' : Construction.Vertex p k)
    let S₂ := (univ.filter fun π : PathIndex p k => π.1.1 = b).image
      fun π => (.inr (.inr (.inl (π, ⟨0, by omega⟩))) : Construction.Vertex p k)
    calc _ ≤ (S₁ ∪ S₂).card := by
          refine card_le_card fun y hy => ?_
          obtain ⟨h1, h2⟩ := (mem_filter.1 hy).2
          rcases y with b' | ⟨⟩ | ⟨π, s⟩ | ⟨d, c⟩
          · obtain ⟨a, a', ha, ha', hadj⟩ := h1.2.2.1 rfl rfl
            have e1 := Sum.inl_injective ha
            have e2 := Sum.inl_injective ha'
            subst e1
            subst e2
            exact mem_union_left _ (mem_image.2 ⟨b', mem_filter.2 ⟨mem_univ _, hadj⟩, rfl⟩)
          · have := h2.2.1
            simp only [Construction.height] at this
            omega
          · have hs0 : s.val = 0 := by
              have := h2.2.1
              simp only [Construction.height] at this
              omega
            rcases h2.2.2.2 π s rfl with e | e
            · rw [hs0] at e
              have e' : Construction.pathVertex p k π 0 = .inl π.1.1 := by
                simp [Construction.pathVertex]
              rw [e'] at e
              cases e
              refine mem_union_right _ (mem_image.2 ⟨π, mem_filter.2 ⟨mem_univ _, rfl⟩, ?_⟩)
              simp [Fin.ext_iff, hs0]
            · have := congrArg (Construction.height p k) e
              rw [height_pathVertex π (by omega)] at this
              simp [Construction.height] at this
          · obtain ⟨a, a', -, ha', -⟩ := h1.2.2.1 rfl rfl
            cases ha'
      _ ≤ S₁.card + S₂.card := card_union_le _ _
      _ ≤ fieldOrder p k + 2 * fieldOrder p k :=
          add_le_add (card_image_le.trans (card_lazebnikUstimenko_neighbors hk b))
            (card_image_le.trans (card_pathIndex_at b))
      _ ≤ _ := by omega
  · exact absurd rfl hh
  · calc _ ≤ ({Construction.pathVertex p k π s.val,
          Construction.pathVertex p k π (s.val + 2)} : Finset _).card := by
          refine card_le_card fun y hy => ?_
          rcases (mem_filter.1 hy).2.1.2.2.2 π s rfl with e | e <;> simp [e]
      _ ≤ 2 := card_le_two
      _ ≤ _ := by omega
  · exact absurd rfl (hx y)

theorem degree (hk : 2 ≤ k) (v : Vertex p k) (hv : v ≠ hub p k) :
    (univ.filter fun a => ((network p k).augmentedEnds a).1 = v ∨
      ((network p k).augmentedEnds a).2 = v).card ≤ 3 * fieldOrder p k + 2 := by
  have hcore := not_isCycle_of_le (coreNetwork_isCycle_bound (p := p) hk) (by omega : 3 ≤ k + 4)
  have hxleaf : ∀ y, toVertex p k v ≠ .inr (.inr (.inr y)) := by
    intro y
    rcases v with b | ⟨⟩ | y' <;> simp [toVertex]
  have hxhub : toVertex p k v ≠ .inr (.inl ()) := fun h =>
    hv (toVertex_injective (show toVertex p k v = toVertex p k (hub p k) from h))
  let other : (network p k).E ⊕ (network p k).S → Construction.Vertex p k := fun a =>
    if ((network p k).augmentedEnds a).1 = v then toVertex p k ((network p k).augmentedEnds a).2
    else toVertex p k ((network p k).augmentedEnds a).1
  have hmem : ∀ a, ((network p k).augmentedEnds a).1 = v ∨ ((network p k).augmentedEnds a).2 = v →
      ((coreNetwork p k).augmentedEnds a = (toVertex p k v, other a) ∨
        (coreNetwork p k).augmentedEnds a = (other a, toVertex p k v)) := by
    intro a ha
    have e := toVertex_augmentedEnds a
    rw [← e]
    by_cases h1 : ((network p k).augmentedEnds a).1 = v
    · left
      simp only [other, h1, ite_true]
      rfl
    · right
      have h2 : ((network p k).augmentedEnds a).2 = v := ha.resolve_left h1
      simp only [other, h1, h2, ite_false]
      rfl
  calc _ ≤ (univ.filter fun y => AugmentedAdj p k (toVertex p k v) y ∧
        AugmentedAdj p k y (toVertex p k v)).card := by
        refine card_le_card_of_injOn other (fun a ha => ?_) (fun a ha b hb hab => ?_)
        · have h := hmem a (mem_filter.1 (mem_coe.1 ha)).2
          exact mem_coe.2 (mem_filter.2 ⟨mem_univ _, augmentedAdj_of_ends (a := a) h,
            augmentedAdj_of_ends (a := a) h.symm⟩)
        · have h1 := hmem a (mem_filter.1 (mem_coe.1 ha)).2
          have h2 := hmem b (mem_filter.1 (mem_coe.1 hb)).2
          rw [hab] at h1
          refine hcore.2 a b ?_
          rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rw [h1, h2] <;> simp
    _ ≤ _ := card_augmentedNeighbors_le hk (toVertex p k v) hxleaf hxhub

end

end Layer

end B0152
