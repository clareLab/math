module

public import B0087.DeterminingSets

@[expose] public section

namespace B0087

open Finset Equiv

section Adversary

variable {I : Type*} [Fintype I] [DecidableEq I]

omit [Fintype I] in
theorem avoids_insert {H : Finset (I × I)} {c : I × I} {p : Perm I} :
    Avoids (insert c H) p ↔ Avoids H p ∧ p c.1 ≠ c.2 := by
  constructor
  · intro h
    refine ⟨fun i hi => h i (mem_insert_of_mem hi), fun hc => h c.1 ?_⟩
    rw [hc]
    exact mem_insert_self _ _
  · rintro ⟨h, hc⟩ i hi
    rcases mem_insert.mp hi with h' | h'
    · apply hc
      rw [← h']
    · exact h i h'

theorem exists_determining_extension (T : QueryTree I) :
    ∀ H : Finset (I × I), (∃ p, Avoids H p) → (∀ p, Avoids H p → T.result p = p) →
      ∃ p K, H ⊆ K ∧ Avoids K p ∧ Determining K ∧ K.card ≤ H.card + T.negatives p := by
  induction T with
  | output a =>
    intro H ⟨p₀, hp₀⟩ hval
    refine ⟨p₀, H, subset_refl _, hp₀, fun q₁ q₂ h₁ h₂ => ?_, by simp [QueryTree.negatives]⟩
    have e1 := hval q₁ h₁
    have e2 := hval q₂ h₂
    simp only [QueryTree.result] at e1 e2
    rw [← e1, e2]
  | query i j next ih =>
    intro H hcons hval
    by_cases hc : ∃ p, Avoids (insert (i, j) H) p
    · have hval' : ∀ p, Avoids (insert (i, j) H) p → (next false).result p = p := by
        intro p hp
        have hpij : p i ≠ j := (avoids_insert.mp hp).2
        have h := hval p (avoids_insert.mp hp).1
        simp only [QueryTree.result] at h
        rwa [decide_eq_false hpij] at h
      obtain ⟨p, K, hsub, hpK, hK, hcard⟩ := ih false _ hc hval'
      have hpij : p i ≠ j := (avoids_insert.mp (avoids_of_subset hsub hpK)).2
      refine ⟨p, K, (subset_insert _ _).trans hsub, hpK, hK, ?_⟩
      simp only [QueryTree.negatives, decide_eq_false hpij, ite_eq_right hpij]
      have := card_insert_le (i, j) H
      omega
    · push Not at hc
      have hval' : ∀ p, Avoids H p → (next true).result p = p := by
        intro p hp
        have hpij : p i = j := by
          by_contra hne
          exact hc p (avoids_insert.mpr ⟨hp, hne⟩)
        have h := hval p hp
        simp only [QueryTree.result] at h
        rwa [decide_eq_true hpij] at h
      obtain ⟨p, K, hsub, hpK, hK, hcard⟩ := ih true H hcons hval'
      have hpij : p i = j := by
        by_contra hne
        exact hc p (avoids_insert.mpr ⟨avoids_of_subset hsub hpK, hne⟩)
      refine ⟨p, K, hsub, hpK, hK, ?_⟩
      simp only [QueryTree.negatives, decide_eq_true hpij, ite_eq_left hpij]
      omega

omit [Fintype I] in
theorem negatives_le_queries (p : Perm I) (T : QueryTree I) : T.negatives p ≤ T.queries p := by
  induction T with
  | output a => simp [QueryTree.negatives, QueryTree.queries]
  | query i j next ih =>
    simp only [QueryTree.negatives, QueryTree.queries]
    have := ih (decide (p i = j))
    split_ifs <;> omega

theorem adversary_bound (H : Finset (I × I)) (T : QueryTree I) (hcons : ∃ p, Avoids H p)
    (hval : ∀ p, Avoids H p → T.result p = p) :
    ∃ p, Avoids H p ∧ (Fintype.card I).choose 2 ≤ H.card + T.negatives p := by
  obtain ⟨p, K, hsub, hpK, hK, hcard⟩ := exists_determining_extension T H hcons hval
  exact ⟨p, avoids_of_subset hsub hpK, (choose_two_le_card hpK hK).trans hcard⟩

end Adversary

section UsedPositions

variable {I : Type*} [Fintype I] [DecidableEq I]

def Incident : I ⊕ I → I × I → Prop
  | Sum.inl i, c => c.1 = i
  | Sum.inr j, c => c.2 = j

open scoped Classical in
noncomputable def star (C : Set (Perm I)) (u : I ⊕ I) : Finset (I × I) :=
  (usedPositions C).filter fun c => Incident u c

def other (u : I ⊕ I) (e : I × I) : I ⊕ I :=
  match u with
  | Sum.inl _ => Sum.inr e.2
  | Sum.inr _ => Sum.inl e.1

def positionAt (p : Perm I) : I ⊕ I → I × I
  | Sum.inl i => (i, p i)
  | Sum.inr j => (p.symm j, j)

omit [DecidableEq I] in
theorem mem_usedPositions {C : Set (Perm I)} {c : I × I} :
    c ∈ usedPositions C ↔ ∃ p ∈ C, p c.1 = c.2 := by
  simp [usedPositions]

omit [DecidableEq I] in
theorem mem_star {C : Set (Perm I)} {u : I ⊕ I} {c : I × I} :
    c ∈ star C u ↔ c ∈ usedPositions C ∧ Incident u c := by
  simp [star]

omit [Fintype I] [DecidableEq I] in
theorem positionAt_used (p : Perm I) (u : I ⊕ I) : p (positionAt p u).1 = (positionAt p u).2 := by
  cases u with
  | inl i => rfl
  | inr j => exact p.apply_symm_apply j

omit [Fintype I] [DecidableEq I] in
theorem incident_positionAt (p : Perm I) (u : I ⊕ I) : Incident u (positionAt p u) := by
  cases u <;> rfl

omit [Fintype I] [DecidableEq I] in
theorem eq_positionAt {p : Perm I} {u : I ⊕ I} {c : I × I} (hc : p c.1 = c.2)
    (hu : Incident u c) : c = positionAt p u := by
  cases u with
  | inl i =>
    change c.1 = i at hu
    exact Prod.ext hu (show c.2 = p i by rw [← hu]; exact hc.symm)
  | inr j =>
    change c.2 = j at hu
    exact Prod.ext (show c.1 = p.symm j by rw [← hu, ← hc, p.symm_apply_apply]) hu

omit [Fintype I] [DecidableEq I] in
theorem incident_other (u : I ⊕ I) (e : I × I) : Incident (other u e) e := by
  cases u <;> rfl

omit [Fintype I] [DecidableEq I] in
theorem eq_of_incident_other {u : I ⊕ I} {e f : I × I} (he : Incident u e) (hf : Incident u f)
    (hfo : Incident (other u e) f) : f = e := by
  cases u with
  | inl i =>
    change e.1 = i at he
    change f.1 = i at hf
    change f.2 = e.2 at hfo
    exact Prod.ext (hf.trans he.symm) hfo
  | inr j =>
    change e.2 = j at he
    change f.2 = j at hf
    change f.1 = e.1 at hfo
    exact Prod.ext hfo (hf.trans he.symm)

theorem card_le_card_usedPositions {C : Set (Perm I)} {p : Perm I} (hp : p ∈ C) :
    Fintype.card I ≤ (usedPositions C).card := by
  have hsub : univ.image (fun i => (i, p i)) ⊆ usedPositions C := by
    intro c hc
    obtain ⟨i, -, rfl⟩ := mem_image.mp hc
    exact mem_usedPositions.mpr ⟨p, hp, rfl⟩
  have := card_le_card hsub
  rwa [card_image_of_injective _ fun a b h => congrArg Prod.fst h, card_univ] at this

def chain (f : I × I → QueryTree I) : List (I × I) → QueryTree I
  | [] => QueryTree.output 1
  | [e] => f e
  | e :: e' :: rest => QueryTree.query e.1 e.2 fun b => bif b then f e else chain f (e' :: rest)

omit [Fintype I] in
theorem chain_spec (f : I × I → QueryTree I) (p : Perm I) (e : I × I) (he : p e.1 = e.2) :
    ∀ L : List (I × I), e ∈ L → (∀ e' ∈ L, p e'.1 = e'.2 → e' = e) →
      (chain f L).result p = (f e).result p ∧
        (chain f L).queries p ≤ L.length - 1 + (f e).queries p := by
  intro L
  induction L with
  | nil => intro h; simp at h
  | cons a L ih =>
    intro hmem huniq
    cases L with
    | nil =>
      have hae : e = a := by simpa using hmem
      subst hae
      simp [chain]
    | cons a' rest =>
      by_cases ha : p a.1 = a.2
      · have hae : a = e := huniq a (by simp) ha
        subst hae
        refine ⟨?_, ?_⟩
        · simp [chain, QueryTree.result, ha]
        · simp [chain, QueryTree.queries, ha]
      · have hne : e ≠ a := fun h => ha (h ▸ he)
        have hmem' : e ∈ a' :: rest := by
          rcases List.mem_cons.mp hmem with h | h
          · exact absurd h hne
          · exact h
        obtain ⟨h1, h2⟩ := ih hmem' fun e' he' hp' => huniq e' (List.mem_cons_of_mem _ he') hp'
        simp only [chain, QueryTree.result, QueryTree.queries, decide_eq_false ha,
          Bool.cond_false, List.length_cons] at h1 h2 ⊢
        refine ⟨h1, ?_⟩
        omega

theorem exists_tree_of_usedPositions (C : Set (Perm I)) : ∃ T : QueryTree I, ∀ p ∈ C,
    T.result p = p ∧ 2 * T.queries p + Fintype.card I ≤ (usedPositions C).card := by
  obtain ⟨n, hn⟩ : ∃ n, (usedPositions C).card = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing C with
  | _ n ih =>
    by_cases hbig : ∃ u, 2 ≤ (star C u).card
    · obtain ⟨u₀, hu₀⟩ := hbig
      obtain ⟨u, hu, humin⟩ := Finset.exists_min_image (univ.filter fun u => 2 ≤ (star C u).card)
        (fun u => (star C u).card) ⟨u₀, by simpa using hu₀⟩
      have hm2 : 2 ≤ (star C u).card := by simpa using hu
      have humin' : ∀ w, 2 ≤ (star C w).card → (star C u).card ≤ (star C w).card :=
        fun w hw => humin w (by simpa using hw)
      have hbound : ∀ e ∈ star C u, (usedPositions {p | p ∈ C ∧ p e.1 = e.2}).card +
          2 * ((star C u).card - 1) ≤ (usedPositions C).card := by
        intro e he
        obtain ⟨heC, heu⟩ := mem_star.mp he
        set w := other u e
        have hew : Incident w e := incident_other u e
        have hw2 : 2 ≤ (star C w).card := by
          obtain ⟨f, hf, hfe⟩ := Finset.exists_mem_ne (by omega : 1 < (star C u).card) e
          obtain ⟨hfC, hfu⟩ := mem_star.mp hf
          obtain ⟨p, hpC, hpf⟩ := mem_usedPositions.mp hfC
          have hg : positionAt p w ∈ star C w :=
            mem_star.mpr ⟨mem_usedPositions.mpr ⟨p, hpC, positionAt_used p w⟩,
              incident_positionAt p w⟩
          have hgne : positionAt p w ≠ e := by
            intro hge
            apply hfe
            have hpe : p e.1 = e.2 := by
              rw [← hge]
              exact positionAt_used p w
            rw [eq_positionAt hpf hfu, eq_positionAt hpe heu]
          have hsub : ({e, positionAt p w} : Finset (I × I)) ⊆ star C w := by
            intro c hc
            rw [mem_insert, mem_singleton] at hc
            rcases hc with rfl | rfl
            · exact mem_star.mpr ⟨heC, hew⟩
            · exact hg
          have := card_le_card hsub
          rwa [card_pair (Ne.symm hgne)] at this
        have hmw := humin' w hw2
        set Ce := usedPositions {p | p ∈ C ∧ p e.1 = e.2}
        have hCe_sub : Ce ⊆ usedPositions C := by
          intro c hc
          obtain ⟨p, ⟨hpC, -⟩, hpc⟩ := mem_usedPositions.mp hc
          exact mem_usedPositions.mpr ⟨p, hpC, hpc⟩
        have hd : ∀ x, Incident x e → Disjoint Ce ((star C x).erase e) := by
          intro x hx
          rw [disjoint_left]
          intro c hc hc'
          obtain ⟨p, ⟨-, hpe⟩, hpc⟩ := mem_usedPositions.mp hc
          obtain ⟨hce, hcs⟩ := mem_erase.mp hc'
          apply hce
          rw [eq_positionAt hpc (mem_star.mp hcs).2, eq_positionAt hpe hx]
        have hd3 : Disjoint ((star C u).erase e) ((star C w).erase e) := by
          rw [disjoint_left]
          intro c hc hc'
          obtain ⟨hce, hcs⟩ := mem_erase.mp hc
          obtain ⟨-, hcs'⟩ := mem_erase.mp hc'
          exact hce (eq_of_incident_other heu (mem_star.mp hcs).2 (mem_star.mp hcs').2)
        have hunion : Ce ∪ (star C u).erase e ∪ (star C w).erase e ⊆ usedPositions C := by
          refine union_subset (union_subset hCe_sub ?_) ?_
          · exact fun c hc => (mem_star.mp (mem_of_mem_erase hc)).1
          · exact fun c hc => (mem_star.mp (mem_of_mem_erase hc)).1
        have hcard := card_le_card hunion
        rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hd w hew, hd3⟩),
          card_union_of_disjoint (hd u heu), card_erase_of_mem he,
          card_erase_of_mem (mem_star.mpr ⟨heC, hew⟩)] at hcard
        omega
      have hlt : ∀ e ∈ star C u, (usedPositions {p | p ∈ C ∧ p e.1 = e.2}).card < n := by
        intro e he
        have := hbound e he
        omega
      classical
      let f : I × I → QueryTree I := fun e =>
        if h : e ∈ star C u then (ih _ (hlt e h) _ rfl).choose else QueryTree.output 1
      refine ⟨chain f (star C u).toList, fun p hp => ?_⟩
      have hpos : positionAt p u ∈ star C u :=
        mem_star.mpr ⟨mem_usedPositions.mpr ⟨p, hp, positionAt_used p u⟩, incident_positionAt p u⟩
      obtain ⟨h1, h2⟩ := chain_spec f p (positionAt p u) (positionAt_used p u) (star C u).toList
        (mem_toList.mpr hpos) fun e' he' hpe' => eq_positionAt hpe' (mem_star.mp
          (mem_toList.mp he')).2
      have hspec := (ih _ (hlt _ hpos) _ rfl).choose_spec p ⟨hp, positionAt_used p u⟩
      have hf : f (positionAt p u) = (ih _ (hlt _ hpos) _ rfl).choose := dite_eq_left hpos
      rw [hf] at h1 h2
      rw [length_toList] at h2
      have hb := hbound _ hpos
      refine ⟨h1.trans hspec.1, ?_⟩
      have := hspec.2
      omega
    · push Not at hbig
      have hsub : ∀ p ∈ C, ∀ q ∈ C, p = q := by
        intro p hp q hq
        ext i
        have hpi : (i, p i) ∈ star C (Sum.inl i) :=
          mem_star.mpr ⟨mem_usedPositions.mpr ⟨p, hp, rfl⟩, rfl⟩
        have hqi : (i, q i) ∈ star C (Sum.inl i) :=
          mem_star.mpr ⟨mem_usedPositions.mpr ⟨q, hq, rfl⟩, rfl⟩
        have := Finset.card_le_one.mp (by have := hbig (Sum.inl i); omega) _ hpi _ hqi
        exact congrArg Prod.snd this
      by_cases hC : ∃ p₀, p₀ ∈ C
      · obtain ⟨p₀, hp₀⟩ := hC
        refine ⟨QueryTree.output p₀, fun p hp => ?_⟩
        have hpp := hsub p₀ hp₀ p hp
        refine ⟨by rw [← hpp]; rfl, ?_⟩
        have := card_le_card_usedPositions hp
        simp only [QueryTree.queries]
        omega
      · push Not at hC
        exact ⟨QueryTree.output 1, fun p hp => absurd hp (hC p)⟩

theorem exists_tree_of_avoids (H : Finset (I × I)) : ∃ T : QueryTree I, ∀ p, Avoids H p →
    T.result p = p ∧ 2 * T.queries p + H.card ≤ Fintype.card I * (Fintype.card I - 1) := by
  obtain ⟨T, hT⟩ := exists_tree_of_usedPositions {p : Perm I | Avoids H p}
  refine ⟨T, fun p hp => ⟨(hT p hp).1, ?_⟩⟩
  have h1 := (hT p hp).2
  have hsub : usedPositions {p : Perm I | Avoids H p} ⊆ Hᶜ := by
    intro c hc
    rw [mem_compl]
    obtain ⟨q, hq, hqc⟩ := mem_usedPositions.mp hc
    have := hq c.1
    rwa [hqc] at this
  have h2 := card_le_card hsub
  rw [card_compl, Fintype.card_prod] at h2
  have h3 := card_le_univ H
  rw [Fintype.card_prod] at h3
  have h4 := Nat.mul_sub_one (Fintype.card I) (Fintype.card I)
  omega

end UsedPositions

section Blocks

variable {I Y : Type*} [Fintype I] [DecidableEq I] [Fintype Y] [DecidableEq Y]

def offBlock (lab : I → Y) : Finset (I × I) :=
  univ.filter fun c => lab c.1 ≠ lab c.2

omit [DecidableEq I] in
theorem card_same_label (lab : I → Y) :
    (univ.filter fun c : I × I => lab c.1 = lab c.2).card =
      ∑ y, (univ.filter fun i => lab i = y).card * (univ.filter fun i => lab i = y).card := by
  rw [card_eq_sum_card_fiberwise (f := fun c : I × I => lab c.1) (t := univ)
    (fun _ _ => mem_univ _)]
  refine sum_congr rfl fun y _ => ?_
  rw [← card_product]
  congr 1
  ext ⟨a, b⟩
  simp only [mem_filter, mem_univ, true_and, mem_product]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h2, h1.symm.trans h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1.trans h2.symm, h1⟩

theorem block_counts (lab : I → Y) :
    (offBlock lab).card + 2 * ∑ y, ((univ.filter fun i => lab i = y).card).choose 2 +
        Fintype.card I = Fintype.card I * Fintype.card I ∧
      ((univ.filter fun c : I × I => lab c.1 = lab c.2).filter fun c => c.1 ≠ c.2).card =
        2 * ∑ y, ((univ.filter fun i => lab i = y).card).choose 2 := by
  have hn : Fintype.card I = ∑ y, (univ.filter fun i => lab i = y).card := by
    rw [← card_univ]
    exact card_eq_sum_card_fiberwise (fun _ _ => mem_univ _)
  have hsq : (univ.filter fun c : I × I => lab c.1 = lab c.2).card =
      2 * ∑ y, ((univ.filter fun i => lab i = y).card).choose 2 + Fintype.card I := by
    rw [card_same_label, hn, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun y _ => ?_
    generalize (univ.filter fun i => lab i = y).card = m
    rw [two_mul_choose_two]
    cases m with
    | zero => rfl
    | succ m =>
      simp only [Nat.add_sub_cancel]
      ring
  have hsplit := card_filter_add_card_filter_not (s := (univ : Finset (I × I)))
    (fun c : I × I => lab c.1 ≠ lab c.2)
  have hnn : ((univ : Finset (I × I)).filter fun c => ¬ lab c.1 ≠ lab c.2) =
      univ.filter fun c : I × I => lab c.1 = lab c.2 := by
    ext c
    simp
  rw [hnn, card_univ, Fintype.card_prod] at hsplit
  have hdiag := card_filter_add_card_filter_not
    (s := univ.filter fun c : I × I => lab c.1 = lab c.2) (fun c : I × I => c.1 ≠ c.2)
  have hd : ((univ.filter fun c : I × I => lab c.1 = lab c.2).filter fun c => ¬ c.1 ≠ c.2) =
      univ.image fun i => (i, i) := by
    ext ⟨a, b⟩
    simp only [mem_filter, mem_univ, true_and, not_not, mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨-, rfl⟩
      exact ⟨a, rfl, rfl⟩
    · rintro ⟨i, rfl, rfl⟩
      exact ⟨rfl, rfl⟩
  rw [hd, card_image_of_injective _ fun a b h => congrArg Prod.fst h, card_univ] at hdiag
  constructor
  · unfold offBlock
    omega
  · omega

omit [DecidableEq I] [Fintype Y] in
theorem avoids_offBlock_iff (lab : I → Y) (p : Perm I) :
    Avoids (offBlock lab) p ↔ ∀ i, lab (p i) = lab i := by
  unfold Avoids offBlock
  simp only [mem_filter, mem_univ, true_and, ne_eq, not_not]
  exact forall_congr' fun i => eq_comm

theorem block_queries (lab : I → Y) (q : ℕ) :
    (∃ T : QueryTree I, ∀ p, (∀ i, lab (p i) = lab i) → T.result p = p ∧ T.queries p ≤ q) ↔
      ∑ y, ((univ.filter fun i => lab i = y).card).choose 2 ≤ q := by
  obtain ⟨hcount, hP⟩ := block_counts lab
  have hmul := Nat.mul_sub_one (Fintype.card I) (Fintype.card I)
  constructor
  · rintro ⟨T, hT⟩
    have h1 : Avoids (offBlock lab) 1 := (avoids_offBlock_iff lab 1).mpr fun i => rfl
    obtain ⟨p, K, hsub, hpK, hK, hcard⟩ := exists_determining_extension T (offBlock lab)
      ⟨1, h1⟩ fun p hp => (hT p ((avoids_offBlock_iff lab p).mp hp)).1
    have hpH := avoids_of_subset hsub hpK
    have hplab := (avoids_offBlock_iff lab p).mp hpH
    have hneg := negatives_le_queries p T
    have hq := (hT p hplab).2
    have hcov := card_le_two_mul_of_cover (p := p) (K := K \ offBlock lab)
      ((univ.filter fun c : I × I => lab c.1 = lab c.2).filter fun c => c.1 ≠ c.2)
      fun c hc => by
        simp only [mem_filter, mem_univ, true_and] at hc
        have hnot : ∀ a b, lab a = lab b → (a, b) ∉ offBlock lab := by
          intro a b hab hmem
          unfold offBlock at hmem
          simp only [mem_filter, mem_univ, true_and] at hmem
          exact hmem hab
        rcases mem_or_mem_of_determining hpK hK hc.2 with h | h
        · exact Or.inl (mem_sdiff.mpr ⟨h, hnot _ _ (by rw [hplab, hc.1])⟩)
        · exact Or.inr (mem_sdiff.mpr ⟨h, hnot _ _ (by rw [hplab, ← hc.1])⟩)
    have hsd : (K \ offBlock lab).card + (offBlock lab).card = K.card :=
      card_sdiff_add_card_eq_card hsub
    omega
  · intro hq
    obtain ⟨T, hT⟩ := exists_tree_of_avoids (offBlock lab)
    refine ⟨T, fun p hp => ⟨(hT p ((avoids_offBlock_iff lab p).mpr hp)).1, ?_⟩⟩
    have := (hT p ((avoids_offBlock_iff lab p).mpr hp)).2
    omega

end Blocks

theorem edgeQueriesWithForbiddenPositions : Statements.EdgeQueriesWithForbiddenPositions :=
  fun _ _ _ => ⟨adversary_bound, exists_tree_of_usedPositions, exists_tree_of_avoids,
    fun _ _ _ => block_queries⟩

end B0087
