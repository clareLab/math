module

public import B0093.KnowledgeState
public import B0093.LowerBound
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Logic.Equiv.Fintype

@[expose] public section

namespace B0093

open Finset DecisionTree KnowledgeState

variable {K : Type} [DecidableEq K]

noncomputable def minElement (r : K → ℕ) (R : Finset K) (h : R.Nonempty) : K :=
  Classical.choose (R.exists_min_image r h)

omit [DecidableEq K] in
theorem minElement_spec (r : K → ℕ) (R : Finset K) (h : R.Nonempty) :
    minElement r R h ∈ R ∧ ∀ y ∈ R, r (minElement r R h) ≤ r y :=
  Classical.choose_spec (R.exists_min_image r h)

noncomputable def searchByRank (r : K → ℕ) : ℕ → Finset K → DecisionTree K
  | 0, _ => leaf true
  | n + 1, R =>
      if h : R.Nonempty then
        node (minElement r R h) fun v =>
          if v then leaf false else searchByRank r n (R.erase (minElement r R h))
      else leaf true

theorem eval_searchByRank (r : K → ℕ) (n : ℕ) (R F : Finset K) (hn : R.card ≤ n) :
    (searchByRank r n R).eval (charVec F) = decide (∀ y ∈ R, y ∉ F) := by
  induction n generalizing R with
  | zero =>
    have : R = ∅ := card_eq_zero.mp (by omega)
    subst this
    simp [searchByRank, eval]
  | succ n ih =>
    rcases R.eq_empty_or_nonempty with rfl | hR
    · simp [searchByRank, eval]
    obtain ⟨hmem, -⟩ := minElement_spec r R hR
    set y := minElement r R hR with hy
    have hcard : (R.erase y).card ≤ n := by rw [card_erase_of_mem hmem]; omega
    simp only [searchByRank, dite_eq_left hR, eval, ← hy]
    by_cases hyF : y ∈ F
    · have : charVec F y = true := by simp [charVec, hyF]
      rw [ite_eq_left this]
      simp only [eval]
      symm
      simp only [decide_eq_false_iff_not, not_forall, not_not]
      exact ⟨y, hmem, hyF⟩
    · have : charVec F y = false := by simp [charVec, hyF]
      rw [ite_eq_right (by rw [this]; exact Bool.false_ne_true)]
      rw [ih _ hcard]
      congr 1
      apply propext
      constructor
      · intro h z hz
        by_cases hzy : z = y
        · rw [hzy]; exact hyF
        · exact h z (mem_erase.mpr ⟨hzy, hz⟩)
      · intro h z hz
        exact h z (mem_of_mem_erase hz)

theorem numQueries_searchByRank (r : K → ℕ) (hr : Function.Injective r) (n : ℕ) (R A : Finset K)
    (hn : R.card ≤ n) (hA : A ⊆ R) :
    (searchByRank r n R).numQueries (charVec A) = (R.filter fun y => ∀ z ∈ A, r y ≤ r z).card := by
  induction n generalizing R with
  | zero =>
    have : R = ∅ := card_eq_zero.mp (by omega)
    subst this
    simp [searchByRank, numQueries]
  | succ n ih =>
    rcases R.eq_empty_or_nonempty with rfl | hR
    · simp [searchByRank, numQueries]
    obtain ⟨hmem, hmin⟩ := minElement_spec r R hR
    set y := minElement r R hR with hy
    have hcard : (R.erase y).card ≤ n := by rw [card_erase_of_mem hmem]; omega
    have hy_ok : ∀ z ∈ A, r y ≤ r z := fun z hz => hmin z (hA hz)
    simp only [searchByRank, dite_eq_left hR, numQueries, ← hy]
    by_cases hyA : y ∈ A
    · have : charVec A y = true := by simp [charVec, hyA]
      rw [ite_eq_left this]
      simp only [numQueries, zero_add]
      symm
      rw [card_eq_one]
      refine ⟨y, ?_⟩
      ext x
      simp only [mem_filter, mem_singleton]
      constructor
      · rintro ⟨hx, hxA⟩
        by_contra hxy
        have h1 := hxA y hyA
        have h2 := hmin x hx
        exact hxy (hr (le_antisymm h1 h2))
      · rintro rfl
        exact ⟨hmem, hy_ok⟩
    · have : charVec A y = false := by simp [charVec, hyA]
      rw [ite_eq_right (by rw [this]; exact Bool.false_ne_true)]
      have hA' : A ⊆ R.erase y := fun z hz => mem_erase.mpr ⟨fun h => hyA (h ▸ hz), hA hz⟩
      rw [ih _ hcard hA']
      conv_rhs => rw [← insert_erase hmem]
      rw [filter_insert, ite_eq_left hy_ok, card_insert_of_notMem]
      simp

noncomputable def rank [Fintype K] (π : Equiv.Perm K) (y : K) : ℕ :=
  (Fintype.equivFin K (π y) : ℕ)

omit [DecidableEq K] in
theorem rank_injective [Fintype K] (π : Equiv.Perm K) : Function.Injective (rank π) := by
  intro x y h
  have := Fin.ext h
  exact π.injective ((Fintype.equivFin K).injective this)

noncomputable def minPerms [Fintype K] (B : Finset K) (y : K) : Finset (Equiv.Perm K) :=
  univ.filter fun π => ∀ z ∈ B, rank π y ≤ rank π z

theorem card_minPerms_le [Fintype K] (B : Finset K) (y y' : K) (hy : y ∈ B) (hy' : y' ∈ B) :
    (minPerms B y).card ≤ (minPerms B y').card := by
  apply card_le_card_of_injOn (fun π => π * Equiv.swap y y')
  · intro π hπ
    simp only [minPerms, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hπ ⊢
    intro z hz
    have hsw : Equiv.swap y y' z ∈ B := by
      rw [Equiv.swap_apply_def]
      split_ifs
      · exact hy'
      · exact hy
      · exact hz
    have := hπ _ hsw
    simpa [rank, Equiv.Perm.mul_apply, Equiv.swap_apply_right] using this
  · intro π _ π' _ h
    exact mul_right_cancel h

theorem sum_card_minPerms [Fintype K] (B : Finset K) (hB : B.Nonempty) :
    ∑ y ∈ B, (minPerms B y).card = Fintype.card (Equiv.Perm K) := by
  simp only [minPerms, card_filter]
  rw [sum_comm, ← card_univ, card_eq_sum_ones]
  apply sum_congr rfl
  intro π _
  rw [← card_filter, card_eq_one]
  obtain ⟨y, hy, hmin⟩ := B.exists_min_image (rank π) hB
  refine ⟨y, ?_⟩
  ext x
  simp only [mem_filter, mem_singleton]
  constructor
  · rintro ⟨hx, hxB⟩
    exact rank_injective π (le_antisymm (hxB y hy) (hmin x hx))
  · rintro rfl
    exact ⟨hy, hmin⟩

theorem card_mul_card_minPerms [Fintype K] (B : Finset K) (y : K) (hy : y ∈ B) :
    B.card * (minPerms B y).card = Fintype.card (Equiv.Perm K) := by
  rw [← sum_card_minPerms B ⟨y, hy⟩]
  symm
  apply sum_const_nat
  intro y' hy'
  exact le_antisymm (card_minPerms_le B y' y hy' hy) (card_minPerms_le B y y' hy hy')

theorem sum_numQueries_searchByRank_nat [Fintype K] (R A : Finset K) (hA : A ⊆ R) :
    (∑ π : Equiv.Perm K, (searchByRank (rank π) R.card R).numQueries (charVec A)) =
      ∑ y ∈ R, (minPerms A y).card := by
  have h1 : ∀ π : Equiv.Perm K, (searchByRank (rank π) R.card R).numQueries (charVec A) =
      ∑ y ∈ R, if ∀ z ∈ A, rank π y ≤ rank π z then 1 else 0 := by
    intro π
    rw [numQueries_searchByRank _ (rank_injective π) _ R A le_rfl hA, card_filter]
    exact sum_congr rfl fun y _ => by congr
  simp_rw [h1]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  rw [minPerms, card_filter]

theorem minPerms_insert [Fintype K] (A : Finset K) (y : K) :
    minPerms (insert y A) y = minPerms A y := by
  ext π
  simp [minPerms]

theorem sum_numQueries_searchByRank [Fintype K] (R A : Finset K) (hA : A ⊆ R) :
    (∑ π : Equiv.Perm K, ((searchByRank (rank π) R.card R).numQueries (charVec A) : ℚ)) =
      (Fintype.card (Equiv.Perm K) : ℚ) * expectedFirstHit R.card A.card := by
  set M := Fintype.card (Equiv.Perm K) with hM
  rw [← Nat.cast_sum, sum_numQueries_searchByRank_nat R A hA, Nat.cast_sum]
  rcases A.eq_empty_or_nonempty with rfl | hAne
  · have : ∀ y, (minPerms (∅ : Finset K) y).card = M := by
      intro y
      simp [minPerms, hM]
    simp only [this, sum_const, nsmul_eq_mul, expectedFirstHit, card_empty, Nat.cast_zero,
      ite_true, zero_add, div_one, add_sub_cancel_right]
    ring
  have hf : 1 ≤ A.card := hAne.card_pos
  have hfq : (A.card : ℚ) ≠ 0 := by exact_mod_cast (by omega : A.card ≠ 0)
  have hin : ∀ y ∈ A, ((minPerms A y).card : ℚ) = M / A.card := by
    intro y hy
    rw [eq_div_iff hfq, mul_comm]
    exact_mod_cast card_mul_card_minPerms A y hy
  have hout : ∀ y ∈ R \ A, ((minPerms A y).card : ℚ) = M / (A.card + 1) := by
    intro y hy
    have hyA : y ∉ A := (mem_sdiff.mp hy).2
    have h := card_mul_card_minPerms (insert y A) y (mem_insert_self y A)
    rw [minPerms_insert, card_insert_of_notMem hyA] at h
    rw [eq_div_iff (by positivity), mul_comm]
    exact_mod_cast h
  rw [← sum_sdiff hA, sum_congr rfl hout, sum_congr rfl hin, sum_const, sum_const,
    card_sdiff_of_subset hA, nsmul_eq_mul, nsmul_eq_mul]
  rw [Nat.cast_sub (card_le_card hA)]
  unfold expectedFirstHit
  rw [ite_eq_right (by omega), sub_zero]
  field_simp
  ring

theorem expectedFirstHit_le {n f r R : ℕ} (hnf : n ≤ f) (hfr : f ≤ r) (hrR : r ≤ R) :
    expectedFirstHit r f ≤ expectedFirstHit R n := by
  unfold expectedFirstHit
  have hR : (r : ℚ) ≤ R := by exact_mod_cast hrR
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rcases Nat.eq_zero_or_pos f with rfl | hf
    · simp only [Nat.cast_zero, zero_add, div_one, ite_true]
      linarith
    · rw [ite_eq_right (by omega), ite_eq_left rfl, sub_zero]
      have hr1 : (1 : ℚ) ≤ r := by exact_mod_cast (by omega : 1 ≤ r)
      have hf1 : (1 : ℚ) ≤ f := by exact_mod_cast hf
      rw [div_le_iff₀ (by positivity)]
      simp only [Nat.cast_zero, zero_add, div_one]
      nlinarith
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), sub_zero, sub_zero]
    apply div_le_div₀ (by positivity) (by linarith) (by positivity)
    exact_mod_cast (by omega : n + 1 ≤ f + 1)

def searchBound (B c : ℕ) : ℚ := ∑ ℓ ∈ range c, expectedFirstHit (B - (ℓ + 1)) (c - (ℓ + 1))

theorem searchBound_zero (B : ℕ) : searchBound B 0 = 0 := by simp [searchBound]

theorem searchBound_succ (B c : ℕ) :
    searchBound B (c + 1) = expectedFirstHit (B - 1) c + searchBound (B - 1) c := by
  unfold searchBound
  rw [sum_range_succ', add_comm]
  congr 1
  apply sum_congr rfl
  intro ℓ _
  congr 1 <;> omega

theorem searchBound_mono {B B' c : ℕ} (hc : c ≤ B') (hB : B' ≤ B) :
    searchBound B' c ≤ searchBound B c := by
  apply sum_le_sum
  intro ℓ _
  exact expectedFirstHit_le le_rfl (by omega) (by omega)

theorem searchBound_eq_harmonicBound (c : ℕ) :
    ∀ N, c ≤ N → searchBound N c = harmonicBound (N - c) c := by
  induction c with
  | zero => intro N _; simp [searchBound_zero, harmonicBound]
  | succ c ih =>
    intro N hc
    rw [searchBound_succ, ih (N - 1) (by omega), show N - (c + 1) = N - 1 - c by omega,
      harmonicBound_succ (N - 1) c (by omega)]

noncomputable def randomOrderSearch [Fintype K] (π : Equiv.Perm K) : MemorylessAlgorithm K :=
  fun τ u β =>
    stepTree (((initial : KnowledgeState K).ofTranscript τ).advance u β)
      ((searchByRank (rank π)
          (((initial : KnowledgeState K).ofTranscript τ).advance u β).untouched.card
          (((initial : KnowledgeState K).ofTranscript τ).advance u β).untouched).map
        fun j => (j, false))

theorem prePostBits_comp (F : Finset K) (u : Update K) :
    prePostBits F u ∘ (fun j => (j, false)) = charVec (applyUpdate F u) := by
  funext j
  simp [prePostBits]

theorem randomOrderSearch_zeroError [Fintype K] (π : Equiv.Perm K) (t : ℕ) :
    ZeroError (randomOrderSearch π) (fun _ => True) t := by
  intro F σ u _ _ _
  have hc := consistent_advance (consistent_ofTranscript (consistent_initial F) σ) u
  apply eval_stepTree hc
  intro h1 _
  rw [eval_map, prePostBits_comp, eval_searchByRank _ _ _ _ le_rfl]
  have hsub := subset_untouched_of_ones_eq_empty hc h1
  congr 1
  apply propext
  constructor
  · intro h
    ext j
    simp only [notMem_empty, iff_false]
    intro hj
    exact h j (hsub hj) hj
  · intro h y _ hy
    rw [h] at hy
    exact notMem_empty y hy

def searchCount : KnowledgeState K → Finset K → List (Update K) → ℕ
  | _, _, [] => 0
  | s, F, u :: us => (if NeedsSearch (s.advance u (decide (u.1 ∈ F))) then 1 else 0) +
      searchCount (s.update (transcriptEntry F u)) (applyUpdate F u) us

theorem searchCount_le_length (s : KnowledgeState K) (F : Finset K) (σ : List (Update K)) :
    searchCount s F σ ≤ σ.length := by
  induction σ generalizing s F with
  | nil => simp [searchCount]
  | cons u us ih =>
    simp only [searchCount, List.length_cons]
    have := ih (s.update (transcriptEntry F u)) (applyUpdate F u)
    split_ifs <;> omega

theorem card_erase_inter_add (s : KnowledgeState K) (F : Finset K) (u : Update K) :
    ((F ∩ s.untouched).erase u.1).card + (if u.1 ∈ s.untouched ∧ u.1 ∈ F then 1 else 0) =
      (F ∩ s.untouched).card := by
  split_ifs with hc
  · have hm : u.1 ∈ F ∩ s.untouched := mem_inter.mpr ⟨hc.2, hc.1⟩
    rw [card_erase_of_mem hm]
    have := card_pos.mpr ⟨u.1, hm⟩
    omega
  · rw [erase_eq_of_notMem fun h => hc ⟨(mem_inter.mp h).2, (mem_inter.mp h).1⟩, add_zero]

theorem searchCount_le (s : KnowledgeState K) (F : Finset K) (σ : List (Update K)) :
    searchCount s F σ ≤ (F ∩ s.untouched).card + if s.known = none then 1 else 0 := by
  induction σ generalizing s F with
  | nil => simp [searchCount]
  | cons u us ih =>
    have h := ih (s.update (transcriptEntry F u)) (applyUpdate F u)
    rw [inter_untouched_update, known_update] at h
    have hcard := card_erase_inter_add s F u
    simp only [searchCount]
    simp only [needsSearch_advance_iff]
    split_ifs at h hcard ⊢ <;> first | omega | simp_all

def remainingBound [Fintype K] (s : KnowledgeState K) : ℕ :=
  s.untouched.card + if s.known = none ∧ s.untouched ≠ univ then 1 else 0

theorem remainingBound_search [Fintype K] (s : KnowledgeState K) (F : Finset K) (u : Update K)
    (h : NeedsSearch (s.advance u (decide (u.1 ∈ F)))) :
    remainingBound (s.update (transcriptEntry F u)) = (s.untouched.erase u.1).card ∧
      (s.untouched.erase u.1).card + 1 ≤ remainingBound s := by
  rw [needsSearch_advance_iff] at h
  obtain ⟨hz, hk⟩ := h
  refine ⟨?_, ?_⟩
  · simp [remainingBound, known_update, hz, untouched_update]
  · unfold remainingBound
    by_cases hi : u.1 ∈ s.untouched
    · rw [card_erase_of_mem hi]
      have := card_pos.mpr ⟨u.1, hi⟩
      split_ifs <;> omega
    · rw [erase_eq_of_notMem hi]
      have hk' : s.known = none := by simpa [hi] using hk
      have hne : s.untouched ≠ univ := fun h => hi (h ▸ mem_univ _)
      rw [ite_eq_left ⟨hk', hne⟩]

theorem remainingBound_not_search [Fintype K] (s : KnowledgeState K) (F : Finset K) (u : Update K)
    (_h : ¬NeedsSearch (s.advance u (decide (u.1 ∈ F)))) :
    remainingBound (s.update (transcriptEntry F u)) ≤ remainingBound s := by
  rw [needsSearch_advance_iff] at _h
  unfold remainingBound
  rw [known_update, untouched_update]
  by_cases hi : u.1 ∈ s.untouched
  · rw [card_erase_of_mem hi]
    have := card_pos.mpr ⟨u.1, hi⟩
    split_ifs <;> omega
  · rw [erase_eq_of_notMem hi]
    by_cases hz : applyUpdate s.ones u = ∅
    · simp [hz]
    · simp only [hz, ite_false, hi, false_and]
      split_ifs <;> omega

theorem sum_step_randomOrderSearch [Fintype K] (τ : List (TranscriptEntry K)) (F : Finset K)
    (u : Update K) (hc : Consistent ((initial : KnowledgeState K).ofTranscript τ) F) :
    (∑ π, ((randomOrderSearch π τ u (decide (u.1 ∈ F))).numQueries (prePostBits F u) : ℚ)) =
      if NeedsSearch
          (((initial : KnowledgeState K).ofTranscript τ).advance u (decide (u.1 ∈ F))) then
        (Fintype.card (Equiv.Perm K) : ℚ) *
          expectedFirstHit (((initial : KnowledgeState K).ofTranscript τ).untouched.erase u.1).card
            (applyUpdate F u).card
      else 0 := by
  set a := ((initial : KnowledgeState K).ofTranscript τ).advance u (decide (u.1 ∈ F)) with ha
  have hca : Consistent a (applyUpdate F u) := consistent_advance hc u
  split_ifs with hs
  · simp only [randomOrderSearch, ← ha, stepTree_of_needsSearch hs, numQueries_map,
      prePostBits_comp]
    exact sum_numQueries_searchByRank a.untouched (applyUpdate F u)
      (subset_untouched_of_ones_eq_empty hca hs.1)
  · simp only [randomOrderSearch, ← ha, numQueries_stepTree_of_not_needsSearch hs, Nat.cast_zero,
      sum_const_zero]

theorem randomOrderSearch_cost [Fintype K] (σ : List (Update K)) :
    ∀ (τ : List (TranscriptEntry K)) (F : Finset K),
      Consistent ((initial : KnowledgeState K).ofTranscript τ) F →
      searchCount ((initial : KnowledgeState K).ofTranscript τ) F σ ≤
          remainingBound ((initial : KnowledgeState K).ofTranscript τ) ∧
        (∑ π, (totalQueries (randomOrderSearch π) τ F σ : ℚ)) ≤
          (Fintype.card (Equiv.Perm K) : ℚ) *
            searchBound (remainingBound ((initial : KnowledgeState K).ofTranscript τ))
              (searchCount ((initial : KnowledgeState K).ofTranscript τ) F σ) := by
  induction σ with
  | nil => intro τ F _; simp [searchCount, totalQueries, searchBound_zero]
  | cons u us ih =>
    intro τ F hc
    set s := (initial : KnowledgeState K).ofTranscript τ with hs
    have hc' : Consistent ((initial : KnowledgeState K).ofTranscript (τ ++ [transcriptEntry F u]))
        (applyUpdate F u) := by
      rw [ofTranscript_append_singleton, ← hs]
      exact consistent_update hc u
    obtain ⟨ih1, ih2⟩ := ih _ _ hc'
    rw [ofTranscript_append_singleton, ← hs] at ih1 ih2
    have hcost : ∀ π, (totalQueries (randomOrderSearch π) τ F (u :: us) : ℚ) =
        ((randomOrderSearch π τ u (decide (u.1 ∈ F))).numQueries (prePostBits F u) : ℚ) +
          (totalQueries (randomOrderSearch π) (τ ++ [transcriptEntry F u]) (applyUpdate F u) us :
            ℚ) := by
      intro π
      simp only [totalQueries, Nat.cast_add]
    simp_rw [hcost]
    rw [sum_add_distrib, sum_step_randomOrderSearch τ F u hc, ← hs]
    have hM : (0 : ℚ) ≤ Fintype.card (Equiv.Perm K) := Nat.cast_nonneg _
    simp only [searchCount]
    by_cases hsearch : NeedsSearch (s.advance u (decide (u.1 ∈ F)))
    · rw [ite_eq_left hsearch, ite_eq_left hsearch]
      obtain ⟨hB', hB⟩ := remainingBound_search s F u hsearch
      rw [hB'] at ih1 ih2
      have hca : Consistent (s.advance u (decide (u.1 ∈ F))) (applyUpdate F u) :=
        consistent_advance hc u
      have hsub : applyUpdate F u ⊆ s.untouched.erase u.1 :=
        subset_untouched_of_ones_eq_empty hca hsearch.1
      have hcF : searchCount (s.update (transcriptEntry F u)) (applyUpdate F u) us ≤
          (applyUpdate F u).card := by
        have := searchCount_le (s.update (transcriptEntry F u)) (applyUpdate F u) us
        rw [inter_untouched_update, known_update] at this
        have hz : applyUpdate s.ones u = ∅ := by
          have := hsearch.1
          rwa [ones_advance] at this
        rw [ite_eq_left hz] at this
        simp only [reduceCtorEq, ite_false, add_zero] at this
        have heq : (F ∩ s.untouched).erase u.1 = applyUpdate F u := by
          rw [← inter_untouched_update, untouched_update, inter_eq_left.mpr hsub]
        rwa [heq] at this
      have hFR := card_le_card hsub
      set c' := searchCount (s.update (transcriptEntry F u)) (applyUpdate F u) us
      refine ⟨by omega, ?_⟩
      rw [add_comm 1 c', searchBound_succ]
      have h1 : expectedFirstHit (s.untouched.erase u.1).card (applyUpdate F u).card ≤
          expectedFirstHit (remainingBound s - 1) c' := expectedFirstHit_le hcF hFR (by omega)
      have h2 :
          searchBound (s.untouched.erase u.1).card c' ≤ searchBound (remainingBound s - 1) c' :=
        searchBound_mono ih1 (by omega)
      calc _ ≤ (Fintype.card (Equiv.Perm K) : ℚ) * expectedFirstHit (s.untouched.erase u.1).card
              (applyUpdate F u).card + (Fintype.card (Equiv.Perm K) : ℚ) *
              searchBound (s.untouched.erase u.1).card c' := by linarith
        _ ≤ _ := by
          rw [mul_add]
          exact add_le_add (mul_le_mul_of_nonneg_left h1 hM) (mul_le_mul_of_nonneg_left h2 hM)
    · rw [ite_eq_right hsearch, ite_eq_right hsearch, zero_add, zero_add]
      have hB := remainingBound_not_search s F u hsearch
      refine ⟨by omega, ?_⟩
      exact ih2.trans (mul_le_mul_of_nonneg_left (searchBound_mono ih1 hB) hM)

theorem randomOrderSearch_bound [Fintype K] (F : Finset K) (σ : List (Update K)) :
    ∃ k ≤ min σ.length (Fintype.card K),
      (∑ π, (totalQueries (randomOrderSearch π) [] F σ : ℚ)) / (Fintype.card (Equiv.Perm K) : ℚ) ≤
        harmonicBound (Fintype.card K - k) k := by
  have hinit : (initial : KnowledgeState K).ofTranscript [] = initial := rfl
  have hB : remainingBound (initial : KnowledgeState K) = Fintype.card K := by
    simp [remainingBound, initial]
  obtain ⟨h1, h2⟩ := randomOrderSearch_cost σ [] F (by rw [hinit]; exact consistent_initial F)
  rw [hinit, hB] at h1 h2
  set k := searchCount (initial : KnowledgeState K) F σ
  refine ⟨k, le_min (searchCount_le_length _ _ _) h1, ?_⟩
  have hpos : (0 : ℚ) < Fintype.card (Equiv.Perm K) := by exact_mod_cast Fintype.card_pos
  rw [div_le_iff₀ hpos, ← searchBound_eq_harmonicBound k _ h1, mul_comm]
  exact h2

theorem memorylessUpperBound [Fintype K] :
    ∃ O : Equiv.Perm K → MemorylessAlgorithm K, (∀ π t, ZeroError (O π) (fun _ => True) t) ∧
      ∀ (F : Finset K) (σ : List (Update K)), ∃ k ≤ min σ.length (Fintype.card K),
        (∑ π, (totalQueries (O π) [] F σ : ℚ)) / (Fintype.card (Equiv.Perm K) : ℚ) ≤
          harmonicBound (Fintype.card K - k) k :=
  ⟨randomOrderSearch, randomOrderSearch_zeroError, randomOrderSearch_bound⟩

end B0093
