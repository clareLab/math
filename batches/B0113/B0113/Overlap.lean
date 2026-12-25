module

public import B0113.Signature
public import B0113.MajorityHashing

@[expose] public section

namespace B0113

open Finset

theorem sum_card_le_card_biUnion_add {ι α : Type} [DecidableEq ι] [DecidableEq α]
    (s : Finset ι) (V : ι → Finset α) :
    ∑ x ∈ s, (V x).card ≤
      (s.biUnion V).card + ∑ x ∈ s, ∑ y ∈ s.erase x, (V x ∩ V y).card := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [sum_insert ha, biUnion_insert, sum_insert ha, erase_insert ha]
    have h2 : ∀ x ∈ s, ∑ y ∈ (insert a s).erase x, (V x ∩ V y).card =
        (V x ∩ V a).card + ∑ y ∈ s.erase x, (V x ∩ V y).card := by
      intro x hx
      have hxa : a ≠ x := fun e => ha (e ▸ hx)
      rw [erase_insert_of_ne hxa, sum_insert fun hm => ha (mem_of_mem_erase hm)]
    rw [sum_congr rfl h2, sum_add_distrib]
    have hU := card_union_add_card_inter (V a) (s.biUnion V)
    have hI : (V a ∩ s.biUnion V).card ≤ ∑ y ∈ s, (V a ∩ V y).card := by
      refine (card_le_card ?_).trans card_biUnion_le
      intro z hz
      rw [mem_inter, mem_biUnion] at hz
      obtain ⟨hza, y, hy, hzy⟩ := hz
      exact mem_biUnion.mpr ⟨y, hy, mem_inter.mpr ⟨hza, hzy⟩⟩
    have hsym : ∑ x ∈ s, (V x ∩ V a).card = ∑ y ∈ s, (V a ∩ V y).card :=
      sum_congr rfl fun x _ => by rw [inter_comm]
    omega

section Cells

variable {h w t B E : ℕ}

def cleanCells (t B : ℕ) (Λ : (Fin h ⊕ Fin w) × Fin E → Fin h → ZMod 2)
    (G : Finset (Fin h × Address B E)) (σg : Fin h × Word (Fin h) → Word (Fin E))
    (x : Word (Fin h)) : Finset (Fin h × Address B E) :=
  (univ.filter fun ν : Fin h => (ν, (queryAddress t B Λ σg ν x : Address B E)) ∉ G).image
    fun ν => (ν, queryAddress t B Λ σg ν x)

def majorityCells (B : ℕ) (Λ : (Fin h ⊕ Fin w) × Fin E → Fin h → ZMod 2)
    (σv : Fin w × Word (Fin h) → Word (Fin E)) (A : Finset (Fin w × Address B E))
    (x : Word (Fin h)) : Finset (Fin w × Address B E) :=
  (univ.filter fun j : Fin w => (j, (majorityAddress B Λ σv j x : Address B E)) ∈ A).image
    fun j => (j, majorityAddress B Λ σv j x)

variable (Λ : (Fin h ⊕ Fin w) × Fin E → Fin h → ZMod 2)
  (σg : Fin h × Word (Fin h) → Word (Fin E)) (σv : Fin w × Word (Fin h) → Word (Fin E))

theorem card_cleanCells (G : Finset (Fin h × Address B E)) (x : Word (Fin h)) :
    (cleanCells t B Λ G σg x).card = cleanCount t B Λ G σg x :=
  card_image_of_injOn fun _ _ _ _ he => congrArg Prod.fst he

theorem mem_cleanCells {G : Finset (Fin h × Address B E)} {x : Word (Fin h)}
    {s : Fin h × Address B E} :
    s ∈ cleanCells t B Λ G σg x ↔ s ∉ G ∧ s.2 = queryAddress t B Λ σg s.1 x := by
  unfold cleanCells
  rw [mem_image]
  constructor
  · rintro ⟨ν, hν, rfl⟩
    exact ⟨(mem_filter.mp hν).2, rfl⟩
  · rintro ⟨hs, he⟩
    have e : ((s.1, queryAddress t B Λ σg s.1 x) : Fin h × Address B E) = s := Prod.ext rfl he.symm
    refine ⟨s.1, mem_filter.mpr ⟨mem_univ _, ?_⟩, e⟩
    rw [e]
    exact hs

theorem card_majorityCells (A : Finset (Fin w × Address B E)) (x : Word (Fin h)) :
    (majorityCells B Λ σv A x).card = majorityHits B Λ σv A x :=
  card_image_of_injOn fun _ _ _ _ he => congrArg Prod.fst he

theorem majorityCells_subset (A : Finset (Fin w × Address B E)) (x : Word (Fin h)) :
    majorityCells B Λ σv A x ⊆ A := by
  intro s hs
  unfold majorityCells at hs
  rw [mem_image] at hs
  obtain ⟨j, hj, rfl⟩ := hs
  exact (mem_filter.mp hj).2

theorem card_majorityCells_inter_le (A : Finset (Fin w × Address B E)) {x y : Word (Fin h)}
    (hxy : x ≠ y) :
    (majorityCells B Λ σv A x ∩ majorityCells B Λ σv A y).card ≤
      (addressCollisions t B Λ σg σv x y).card := by
  refine card_le_card_of_injOn (fun s => (Sum.inr s.1 : Fin h ⊕ Fin w)) ?_ ?_
  · intro s hs
    rw [mem_coe, mem_inter] at hs
    unfold majorityCells at hs
    rw [mem_image, mem_image] at hs
    obtain ⟨⟨j, _, hj⟩, ⟨j', _, hj'⟩⟩ := hs
    rw [mem_coe]
    unfold addressCollisions
    rw [mem_filter]
    refine ⟨mem_univ _, ?_, ?_⟩
    · exact firstDiff_lt hxy
    · have h1 : j' = j := by
        have := congrArg Prod.fst (hj'.trans hj.symm)
        exact this
      subst h1
      have h2 := congrArg Prod.snd (hj'.trans hj.symm)
      rw [← hj]
      exact h2.symm
  · intro s hs s' hs' he
    simp only [Sum.inr.injEq] at he
    rw [mem_coe, mem_inter] at hs hs'
    unfold majorityCells at hs hs'
    rw [mem_image] at hs hs'
    obtain ⟨⟨j, _, hj⟩, _⟩ := hs
    obtain ⟨⟨j', _, hj'⟩, _⟩ := hs'
    rw [← hj, ← hj']
    rw [← hj, ← hj'] at he
    simp only at he
    rw [he]

theorem sum_majorityHits_le (A : Finset (Fin w × Address B E)) (s : Finset (Word (Fin h))) :
    ∑ x ∈ s, majorityHits B Λ σv A x ≤
      A.card + ∑ x ∈ s, ∑ y ∈ s.erase x, (addressCollisions t B Λ σg σv x y).card := by
  have h1 := sum_card_le_card_biUnion_add s (majorityCells B Λ σv A)
  have h2 : (s.biUnion (majorityCells B Λ σv A)).card ≤ A.card :=
    card_le_card (biUnion_subset.mpr fun x _ => majorityCells_subset Λ σv A x)
  have h3 : ∑ x ∈ s, ∑ y ∈ s.erase x,
      (majorityCells B Λ σv A x ∩ majorityCells B Λ σv A y).card ≤
      ∑ x ∈ s, ∑ y ∈ s.erase x, (addressCollisions t B Λ σg σv x y).card :=
    sum_le_sum fun x _ => sum_le_sum fun y hy =>
      card_majorityCells_inter_le Λ σg σv A (ne_of_mem_erase hy).symm
  simp only [card_majorityCells] at h1
  omega

theorem card_cleanCells_union (G : Finset (Fin h × Address B E)) {x y : Word (Fin h)}
    (_hxy : x ≠ y) :
    h + laterCount h t (firstDiff x y) ≤
      (cleanCells t B Λ G σg x ∪ cleanCells t B Λ G σg y).card +
        (addressCollisions t B Λ σg σv x y).card + G.card := by
  set Γ := (univ : Finset (Fin h)).image fun ν => ((ν, queryAddress t B Λ σg ν x) :
    Fin h × Address B E) with hΓ
  set Lt := (univ : Finset (Fin h)).filter fun ν => firstDiff x y < batchStart t ν.val with hLt
  set Ld := Lt.filter fun ν => (queryAddress t B Λ σg ν x : Address B E) ≠ queryAddress t B Λ σg ν y
    with hLd
  set D := Ld.image fun ν => ((ν, queryAddress t B Λ σg ν y) : Fin h × Address B E) with hD
  have hΓc : Γ.card = h := by
    rw [hΓ, card_image_of_injOn fun _ _ _ _ he => congrArg Prod.fst he, card_univ,
      Fintype.card_fin]
  have hDc : D.card = Ld.card := card_image_of_injOn fun _ _ _ _ he => congrArg Prod.fst he
  have hsplit : Lt.card = Ld.card + (Lt.filter fun ν =>
      ¬ (queryAddress t B Λ σg ν x : Address B E) ≠ queryAddress t B Λ σg ν y).card :=
    (card_filter_add_card_filter_not _).symm
  have heq : (Lt.filter fun ν =>
      ¬ (queryAddress t B Λ σg ν x : Address B E) ≠ queryAddress t B Λ σg ν y).card ≤
      (addressCollisions t B Λ σg σv x y).card := by
    refine card_le_card_of_injOn (fun ν => (Sum.inl ν : Fin h ⊕ Fin w)) ?_ ?_
    · intro ν hν
      rw [mem_coe, mem_filter, hLt, mem_filter] at hν
      rw [mem_coe]
      unfold addressCollisions
      rw [mem_filter]
      exact ⟨mem_univ _, hν.1.2, not_not.mp hν.2⟩
    · intro ν _ ν' _ he
      exact Sum.inl_injective he
  have hLtc : Lt.card = laterCount h t (firstDiff x y) := rfl
  have hdisj : Disjoint Γ D := by
    rw [disjoint_left]
    intro s hs hs'
    rw [hΓ, mem_image] at hs
    rw [hD, mem_image] at hs'
    obtain ⟨μ, _, rfl⟩ := hs
    obtain ⟨ν, hν, he⟩ := hs'
    have h1 : ν = μ := congrArg Prod.fst he
    subst h1
    have h2 := congrArg Prod.snd he
    rw [hLd, mem_filter] at hν
    exact hν.2 h2.symm
  have hsub : Γ ∪ D ⊆ (cleanCells t B Λ G σg x ∪ cleanCells t B Λ G σg y) ∪ G := by
    intro s hs
    rw [mem_union] at hs
    by_cases hG : s ∈ G
    · exact mem_union_right _ hG
    · refine mem_union_left _ ?_
      rcases hs with hs | hs
      · rw [hΓ, mem_image] at hs
        obtain ⟨μ, _, rfl⟩ := hs
        exact mem_union_left _ ((mem_cleanCells Λ σg).mpr ⟨hG, rfl⟩)
      · rw [hD, mem_image] at hs
        obtain ⟨ν, _, rfl⟩ := hs
        exact mem_union_right _ ((mem_cleanCells Λ σg).mpr ⟨hG, rfl⟩)
  have h1 := card_le_card hsub
  rw [card_union_of_disjoint hdisj] at h1
  have h2 := card_union_le (cleanCells t B Λ G σg x ∪ cleanCells t B Λ G σg y) G
  omega

theorem addressCollisions_card_eq_zero (ht : 0 < t) {x y : Word (Fin h)} (hxy : x ≠ y)
    (hB : laterCount h t (firstDiff x y) + t ≤ B) :
    (addressCollisions t B Λ σg σv x y).card = 0 := by
  rw [card_eq_zero]
  unfold addressCollisions
  rw [filter_eq_empty_iff]
  intro π _ hπ
  exact address_ne_of_window t B E ht Λ σg σv hxy hB π hπ.1 hπ.2

theorem card_sameAddress_le (ht : 0 < t) {x y : Word (Fin h)} (_hxy : x ≠ y) :
    (univ.filter fun ν : Fin h => firstDiff x y ≤ ν.val ∧
      (queryAddress t B Λ σg ν x : Address B E) = queryAddress t B Λ σg ν y).card ≤
      t + (addressCollisions t B Λ σg σv x y).card := by
  set m0 := firstDiff x y with hm0
  have hsub : (univ.filter fun ν : Fin h => m0 ≤ ν.val ∧
      (queryAddress t B Λ σg ν x : Address B E) = queryAddress t B Λ σg ν y) ⊆
      (univ.filter fun ν : Fin h => m0 ≤ ν.val ∧ ν.val < m0 + t) ∪
        (univ.filter fun ν : Fin h => m0 < batchStart t ν.val ∧
          (queryAddress t B Λ σg ν x : Address B E) = queryAddress t B Λ σg ν y) := by
    intro ν hν
    rw [mem_filter] at hν
    rw [mem_union, mem_filter, mem_filter]
    by_cases hb : m0 < batchStart t ν.val
    · exact Or.inr ⟨mem_univ _, hb, hν.2.2⟩
    · have := lt_batchStart_add ht ν.val
      exact Or.inl ⟨mem_univ _, hν.2.1, by omega⟩
  have h1 : (univ.filter fun ν : Fin h => m0 ≤ ν.val ∧ ν.val < m0 + t).card ≤ t := by
    calc _ ≤ (range t).card := by
          refine card_le_card_of_injOn (fun ν => ν.val - m0) ?_ ?_
          · intro ν hν
            rw [mem_coe, mem_filter] at hν
            rw [mem_coe, mem_range]
            show (ν : ℕ) - m0 < t
            omega
          · intro ν hν ν' hν' he
            rw [mem_coe, mem_filter] at hν hν'
            simp only at he
            exact Fin.ext (by omega)
      _ = t := card_range t
  have h2 : (univ.filter fun ν : Fin h => m0 < batchStart t ν.val ∧
      (queryAddress t B Λ σg ν x : Address B E) = queryAddress t B Λ σg ν y).card ≤
      (addressCollisions t B Λ σg σv x y).card := by
    refine card_le_card_of_injOn (fun ν => (Sum.inl ν : Fin h ⊕ Fin w)) ?_ ?_
    · intro ν hν
      rw [mem_coe, mem_filter] at hν
      rw [mem_coe]
      unfold addressCollisions
      rw [mem_filter]
      exact ⟨mem_univ _, hν.2.1, hν.2.2⟩
    · intro ν _ ν' _ he
      exact Sum.inl_injective he
  exact (card_le_card hsub).trans ((card_union_le _ _).trans (by omega))

end Cells

end B0113
