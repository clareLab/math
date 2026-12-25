module

public import B0113.Allocation
public import B0113.GoodSubfamily
public import B0113.Overlap

@[expose] public section

namespace B0113

open Finset

variable {h w t B E : ℕ}

theorem le_firstDiff_of_ne {x y : Word (Fin h)} {ν : Fin h} (hne : x ν ≠ y ν) :
    firstDiff x y ≤ ν.val := by
  by_contra hc
  exact hne (eq_of_lt_firstDiff (by omega))

theorem le_card_cleanCells (Λ : (Fin h ⊕ Fin w) × Fin E → Fin h → ZMod 2)
    (σg : Fin h × Word (Fin h) → Word (Fin E)) (G : Finset (Fin h × Address B E))
    (x : Word (Fin h)) : h ≤ (cleanCells t B Λ G σg x).card + G.card := by
  have hsub : (univ : Finset (Fin h)).image (fun ν => ((ν, queryAddress t B Λ σg ν x) :
      Fin h × Address B E)) ⊆ cleanCells t B Λ G σg x ∪ G := by
    intro s hs
    rw [mem_image] at hs
    obtain ⟨ν, _, rfl⟩ := hs
    by_cases hG : ((ν, queryAddress t B Λ σg ν x) : Fin h × Address B E) ∈ G
    · exact mem_union_right _ hG
    · exact mem_union_left _ ((mem_cleanCells Λ σg).mpr ⟨hG, rfl⟩)
  have h1 := card_le_card hsub
  rw [card_image_of_injOn fun _ _ _ _ he => congrArg Prod.fst he, card_univ,
    Fintype.card_fin] at h1
  exact h1.trans (card_union_le _ _)

theorem card_disagree_eq (Λ : (Fin h ⊕ Fin w) × Fin E → Fin h → ZMod 2)
    (σg : Fin h × Word (Fin h) → Word (Fin E)) (S : Finset ((Fin h ⊕ Fin w) × Address B E))
    (F : Fin h × Address B E → Bool) (x : Word (Fin h)) :
    ((cleanCells t B Λ (univ.filter fun s : Fin h × Address B E => (Sum.inl s.1, s.2) ∈ S) σg
        x).filter fun s => F s ≠ x s.1).card =
      (univ.filter fun ν : Fin h => ((Sum.inl ν : Fin h ⊕ Fin w), queryAddress t B Λ σg ν x)
        ∉ S ∧ F (ν, queryAddress t B Λ σg ν x) ≠ x ν).card := by
  unfold cleanCells
  rw [filter_image, card_image_of_injOn fun _ _ _ _ he => congrArg Prod.fst he]
  congr 1
  ext ν
  simp

theorem hasAssignment_of_tables (Λ : (Fin h ⊕ Fin w) × Fin E → Fin h → ZMod 2)
    (σg : Fin h × Word (Fin h) → Word (Fin E)) (σv : Fin w × Word (Fin h) → Word (Fin E))
    {q : ℕ} (ht : 0 < t) (hB : 2 ^ 20 * t ≤ B) (hq : h ≤ q)
    (hΛ : SignatureSeparation h w t E Λ)
    (hσ : ∀ (G : Finset (Fin h × Address B E)) (A : Finset (Fin w × Address B E)),
      G.card ≤ 2 * q → A.card ≤ q →
        ∑ x ∈ univ.filter (fun x => 64 * t ≤ cleanCount t B Λ G σg x),
          lowerTail (cleanCount t B Λ G σg x) (majorityHits B Λ σv A x) < 1)
    (S : Finset ((Fin h ⊕ Fin w) × Address B E)) (hS : S.card ≤ h) :
    HasAssignment (fun ν x => queryAddress t B Λ σg ν x) (fun j x => majorityAddress B Λ σv j x)
      S := by
  classical
  set G := univ.filter fun s : Fin h × Address B E => (Sum.inl s.1, s.2) ∈ S with hGdef
  set A := univ.filter fun s : Fin w × Address B E => (Sum.inr s.1, s.2) ∈ S with hAdef
  have hGA : G.card + A.card ≤ h := by
    have hdisj : Disjoint (G.image fun s => ((Sum.inl s.1 : Fin h ⊕ Fin w), s.2))
        (A.image fun s => ((Sum.inr s.1 : Fin h ⊕ Fin w), s.2)) := by
      rw [disjoint_left]
      intro p hp hp'
      rw [mem_image] at hp hp'
      obtain ⟨s, _, rfl⟩ := hp
      obtain ⟨s', _, he⟩ := hp'
      exact Sum.inr_ne_inl (congrArg Prod.fst he)
    have hsub : (G.image fun s => ((Sum.inl s.1 : Fin h ⊕ Fin w), s.2)) ∪
        (A.image fun s => ((Sum.inr s.1 : Fin h ⊕ Fin w), s.2)) ⊆ S := by
      intro p hp
      rw [mem_union, mem_image, mem_image] at hp
      rcases hp with ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩
      · exact (mem_filter.mp hs).2
      · exact (mem_filter.mp hs).2
    have h1 := card_le_card hsub
    have i1 : (G.image fun s => ((Sum.inl s.1 : Fin h ⊕ Fin w), s.2)).card = G.card :=
      card_image_of_injective _ fun s s' he => by simpa [Prod.ext_iff] using he
    have i2 : (A.image fun s => ((Sum.inr s.1 : Fin h ⊕ Fin w), s.2)).card = A.card :=
      card_image_of_injective _ fun s s' he => by simpa [Prod.ext_iff] using he
    rw [card_union_of_disjoint hdisj, i1, i2] at h1
    omega
  set ρ := h - G.card with hρ
  set clean : Word (Fin h) → Finset (Fin h × Address B E) := fun x => cleanCells t B Λ G σg x
    with hcleandef
  set v : Word (Fin h) → ℕ := fun x => majorityHits B Λ σv A x with hvdef
  set a : Word (Fin h) → Word (Fin h) → ℕ := fun x y => laterCount h t (firstDiff x y) with had
  set c : Word (Fin h) → Word (Fin h) → ℕ := fun x y => (addressCollisions t B Λ σg σv x y).card
    with hcd
  have hclean : ∀ x, ρ ≤ (clean x).card := fun x => by
    have := le_card_cleanCells (t := t) Λ σg G x
    simp only [hcleandef]
    omega
  have hv : ∀ x, v x ≤ A.card := fun x => by
    simp only [hvdef]
    rw [← card_majorityCells Λ σv A x]
    exact card_le_card (majorityCells_subset Λ σv A x)
  have hs0 : A.card ≤ ρ := by omega
  have hunion : ∀ x y, x ≠ y → ρ + a x y ≤ (clean x ∪ clean y).card + c x y := by
    intro x y hxy
    have := card_cleanCells_union (t := t) Λ σg σv G hxy
    simp only [had, hcd, hcleandef]
    omega
  have hca : ∀ x y, x ≠ y → 65536 * c x y ≤ a x y := by
    intro x y hxy
    have := addressCollisions_le (B := B) hΛ σg σv hxy
    simp only [had, hcd]
    norm_num at this
    exact this
  have hwindow : ∀ x y, x ≠ y → a x y + t ≤ B → c x y = 0 := fun x y hxy hb =>
    addressCollisions_card_eq_zero Λ σg σv ht hxy hb
  have hvote : ∀ F : Finset (Word (Fin h)),
      ∑ x ∈ F, v x ≤ A.card + ∑ x ∈ F, ∑ y ∈ F.erase x, c x y := fun F =>
    sum_majorityHits_le (t := t) Λ σg σv A F
  obtain ⟨X, hall, hXsum, hrest⟩ :=
    exists_hall_subfamily clean v a c hB hclean hv hs0 hunion hca hwindow hvote
  obtain ⟨P, val, hPc, hPX, hPown⟩ :=
    exists_allocation X v clean (fun x s => x s.1) hall
  set G' := G ∪ P with hG'
  have hG'c : G'.card ≤ 2 * q := by
    rw [hG']
    have := card_union_le G P
    omega
  have hAq : A.card ≤ q := by omega
  have hE3 := hσ G' A hG'c hAq
  set Y := univ.filter fun x : Word (Fin h) => x ∉ X ∧ 0 < v x ∧
    ((P ∩ clean x).filter fun s => val s ≠ x s.1).card < v x with hYdef
  have hYclean : ∀ x ∈ Y, 64 * t ≤ (cleanCells t B Λ G' σg x).card ∧
      4 * v x ≤ (cleanCells t B Λ G' σg x).card := by
    intro x hx
    obtain ⟨hxX, hvx, hm⟩ := (mem_filter.mp hx).2
    set n := (P ∩ clean x).card with hn
    have hsplit : n = ((P ∩ clean x).filter fun s => val s ≠ x s.1).card +
        ((P ∩ clean x).filter fun s => ¬ val s ≠ x s.1).card :=
      (card_filter_add_card_filter_not _).symm
    have hharm : ((P ∩ clean x).filter fun s => ¬ val s ≠ x s.1).card ≤
        ∑ y ∈ X, (t + c x y) := by
      have hsub : ((P ∩ clean x).filter fun s => ¬ val s ≠ x s.1) ⊆
          X.biUnion fun y => (univ.filter fun ν : Fin h => firstDiff x y ≤ ν.val ∧
            (queryAddress t B Λ σg ν x : Address B E) = queryAddress t B Λ σg ν y).image
              fun ν => ((ν, queryAddress t B Λ σg ν x) : Fin h × Address B E) := by
        intro s hs
        rw [mem_filter, mem_inter] at hs
        obtain ⟨⟨hsP, hsx⟩, hval⟩ := hs
        obtain ⟨y, hyX, hsy, hvy⟩ := hPown s hsP
        rw [not_not] at hval
        have hxs := ((mem_cleanCells Λ σg).mp hsx).2
        have hys := ((mem_cleanCells Λ σg).mp hsy).2
        have hne : x s.1 ≠ y s.1 := by rw [← hval]; exact hvy
        rw [mem_biUnion]
        refine ⟨y, hyX, mem_image.mpr ⟨s.1, mem_filter.mpr ⟨mem_univ _,
          le_firstDiff_of_ne hne, hxs.symm.trans hys⟩, Prod.ext rfl hxs.symm⟩⟩
      refine (card_le_card hsub).trans (card_biUnion_le.trans (sum_le_sum fun y hy => ?_))
      have hxy : x ≠ y := fun e => hxX (e ▸ hy)
      exact card_image_le.trans (card_sameAddress_le Λ σg σv ht hxy)
    have hnP : n ≤ ∑ y ∈ X, v y :=
      (card_le_card inter_subset_left).trans (hPc)
    have key := hrest x hxX hvx _ n hm (by omega) hnP
    have hclean' : cleanCells t B Λ G' σg x = clean x \ P := by
      ext s
      simp only [hcleandef, hG', mem_sdiff, mem_union, mem_cleanCells]
      tauto
    have hcard : (cleanCells t B Λ G' σg x).card + n = (clean x).card := by
      rw [hclean', hn, inter_comm, card_sdiff_add_card_inter]
    exact ⟨by omega, by omega⟩
  let bad : Word (Fin h) → Finset (Fin h × Address B E → Bool) := fun x =>
    univ.filter fun F0 => ((cleanCells t B Λ G' σg x).filter fun s => F0 s ≠ x s.1).card < v x
  have hbad : ∀ x ∈ Y, ((bad x).card : ℝ) ≤
      lowerTail (cleanCount t B Λ G' σg x) (majorityHits B Λ σv A x) *
        2 ^ Fintype.card (Fin h × Address B E) := by
    intro x hx
    have h1 := card_few_disagreements_le_lowerTail (cleanCells t B Λ G' σg x) (fun s => x s.1)
      (hYclean x hx).2
    rw [card_cleanCells] at h1
    exact h1
  have hYsub : Y ⊆ univ.filter (fun x => 64 * t ≤ cleanCount t B Λ G' σg x) := by
    intro x hx
    rw [mem_filter, ← card_cleanCells Λ σg]
    exact ⟨mem_univ _, (hYclean x hx).1⟩
  have hsumbad : ((Y.biUnion bad).card : ℝ) < 2 ^ Fintype.card (Fin h × Address B E) := by
    have hpos : (0 : ℝ) < 2 ^ Fintype.card (Fin h × Address B E) := by positivity
    calc ((Y.biUnion bad).card : ℝ) ≤ ∑ x ∈ Y, ((bad x).card : ℝ) := by
          exact_mod_cast card_biUnion_le
      _ ≤ ∑ x ∈ Y, lowerTail (cleanCount t B Λ G' σg x) (majorityHits B Λ σv A x) *
            2 ^ Fintype.card (Fin h × Address B E) := sum_le_sum hbad
      _ = (∑ x ∈ Y, lowerTail (cleanCount t B Λ G' σg x) (majorityHits B Λ σv A x)) *
            2 ^ Fintype.card (Fin h × Address B E) := by rw [sum_mul]
      _ ≤ (∑ x ∈ univ.filter (fun x => 64 * t ≤ cleanCount t B Λ G' σg x),
            lowerTail (cleanCount t B Λ G' σg x) (majorityHits B Λ σv A x)) *
            2 ^ Fintype.card (Fin h × Address B E) :=
          mul_le_mul_of_nonneg_right
            (sum_le_sum_of_subset_of_nonneg hYsub fun x _ _ => lowerTail_nonneg _ _) hpos.le
      _ < 1 * 2 ^ Fintype.card (Fin h × Address B E) := mul_lt_mul_of_pos_right hE3 hpos
      _ = 2 ^ Fintype.card (Fin h × Address B E) := one_mul _
  obtain ⟨F0, hF0⟩ : ∃ F0, F0 ∉ Y.biUnion bad := by
    by_contra hc
    push Not at hc
    have h1 : (univ : Finset (Fin h × Address B E → Bool)).card ≤ (Y.biUnion bad).card :=
      card_le_card fun F0 _ => hc F0
    rw [card_univ, Fintype.card_fun, Fintype.card_bool] at h1
    have h2 : ((2 ^ Fintype.card (Fin h × Address B E) : ℕ) : ℝ) ≤ ((Y.biUnion bad).card : ℝ) := by
      exact_mod_cast h1
    push_cast at h2
    linarith
  set F : Fin h × Address B E → Bool := fun s => if s ∈ P then val s else F0 s with hFdef
  refine ⟨fun ν p => F (ν, p), fun x => ?_⟩
  have hvx : (univ.filter fun j =>
      ((Sum.inr j : Fin h ⊕ Fin w), majorityAddress B Λ σv j x) ∈ S).card = v x := by
    simp only [hvdef, majorityHits, hAdef, mem_filter, mem_univ, true_and]
  have hD := card_disagree_eq (t := t) Λ σg S F x
  rw [← hGdef] at hD
  show (univ.filter fun j => ((Sum.inr j : Fin h ⊕ Fin w), majorityAddress B Λ σv j x) ∈ S).card ≤
    (univ.filter fun ν : Fin h => ((Sum.inl ν : Fin h ⊕ Fin w),
      queryAddress t B Λ σg ν x) ∉ S ∧ F (ν, queryAddress t B Λ σg ν x) ≠ x ν).card
  rw [hvx, ← hD]
  have hP : ∀ T' ⊆ P ∩ clean x, (T'.filter fun s => val s ≠ x s.1).card ≤
      ((clean x).filter fun s => F s ≠ x s.1).card := by
    intro T' hT'
    refine card_le_card fun s hs => ?_
    rw [mem_filter] at hs ⊢
    have hsP := (mem_inter.mp (hT' hs.1)).1
    refine ⟨(mem_inter.mp (hT' hs.1)).2, ?_⟩
    simp only [hFdef, hsP, ite_true]
    exact hs.2
  by_cases hxX : x ∈ X
  · exact (hPX x hxX).trans (hP _ (Subset.refl _))
  by_cases hv0 : v x = 0
  · rw [hv0]
    exact Nat.zero_le _
  by_cases hm : v x ≤ ((P ∩ clean x).filter fun s => val s ≠ x s.1).card
  · exact hm.trans (hP _ (Subset.refl _))
  have hxY : x ∈ Y := mem_filter.mpr ⟨mem_univ _, hxX, by omega, by omega⟩
  have hnot : F0 ∉ bad x := fun hb => hF0 (mem_biUnion.mpr ⟨x, hxY, hb⟩)
  simp only [bad, mem_filter, mem_univ, true_and, not_lt] at hnot
  refine hnot.trans (card_le_card fun s hs => ?_)
  rw [mem_filter] at hs ⊢
  obtain ⟨hsl, hsF⟩ := hs
  rw [mem_cleanCells, hG', mem_union, not_or] at hsl
  refine ⟨(mem_cleanCells Λ σg).mpr ⟨hsl.1.1, hsl.2⟩, ?_⟩
  simp only [hFdef, hsl.1.2, ite_false]
  exact hsF

end B0113
