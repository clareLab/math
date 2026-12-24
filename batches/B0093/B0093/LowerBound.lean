module

public import B0093.EmptinessTrees
public import B0093.OrderedDraws
public import Mathlib.NumberTheory.Harmonic.Defs

@[expose] public section

namespace B0093

open Finset DecisionTree

variable {K : Type} [DecidableEq K]

def restrictToPostBits (i : K) : DecisionTree (K × Bool) → DecisionTree K
  | leaf y => leaf y
  | node q next =>
      if q.2 = true ∧ q.1 = i then restrictToPostBits i (next true)
      else node q.1 fun v => restrictToPostBits i (next v)

theorem restrictToPostBits_spec (i : K) (G : Finset K) (hi : i ∉ G) (T : DecisionTree (K × Bool)) :
    (restrictToPostBits i T).eval (charVec G) = T.eval (prePostBits (insert i G) (i, false)) ∧
      (restrictToPostBits i T).numQueries (charVec G) ≤
        T.numQueries (prePostBits (insert i G) (i, false)) := by
  have hpost : (insert i G).erase i = G := erase_insert hi
  induction T with
  | leaf y => simp [restrictToPostBits, eval, numQueries]
  | node q next ih =>
    by_cases hq : q.2 = true ∧ q.1 = i
    · have hx : prePostBits (insert i G) (i, false) q = true := by
        simp [prePostBits, hq.1, hq.2, charVec]
      obtain ⟨h1, h2⟩ := ih true
      simp only [restrictToPostBits, hq, and_self, ite_true, eval, numQueries, hx]
      exact ⟨h1, by omega⟩
    · have hx : prePostBits (insert i G) (i, false) q = charVec G q.1 := by
        obtain ⟨j, b⟩ := q
        simp only [not_and] at hq
        cases b
        · simp [prePostBits, applyUpdate, hpost]
        · have hj : j ≠ i := hq rfl
          simp [prePostBits, charVec, hj]
      obtain ⟨h1, h2⟩ := ih (charVec G q.1)
      simp only [restrictToPostBits, hq, ite_false, eval, numQueries, hx]
      exact ⟨h1, by omega⟩

def deletionEntry (j : K) : TranscriptEntry K := ((j, false), true, false)

theorem transcript_deletions (X : Finset K) (hX : X.Nonempty) (l : List K) (hl : l.Nodup)
    (hXl : ∀ j ∈ l, j ∉ X) :
    transcript (X ∪ l.toFinset) (deletions l) = l.map deletionEntry ∧
      (deletions l).foldl applyUpdate (X ∪ l.toFinset) = X := by
  induction l with
  | nil => simp [deletions, transcript]
  | cons j l ih =>
    obtain ⟨hjl, hl'⟩ := List.nodup_cons.mp hl
    have hjX : j ∉ X := hXl j List.mem_cons_self
    have ih' := ih hl' fun k hk => hXl k (List.mem_cons_of_mem _ hk)
    have hj : j ∉ X ∪ l.toFinset := by
      simp only [mem_union, List.mem_toFinset, not_or]
      exact ⟨hjX, hjl⟩
    have happ : applyUpdate (X ∪ (j :: l).toFinset) (j, false) = X ∪ l.toFinset := by
      simp only [applyUpdate, List.toFinset_cons, union_insert, Bool.false_eq_true, ite_false]
      exact erase_insert hj
    have hne : X ∪ l.toFinset ≠ ∅ := by
      obtain ⟨x, hx⟩ := hX
      exact ne_empty_of_mem (mem_union_left _ hx)
    have hentry : transcriptEntry (X ∪ (j :: l).toFinset) (j, false) = deletionEntry j := by
      unfold transcriptEntry deletionEntry
      rw [happ]
      simp [hne]
    refine ⟨?_, ?_⟩
    · simp only [deletions, List.map_cons, transcript]
      rw [← deletions, hentry, happ, ih'.1]
    · simp only [deletions, List.map_cons, List.foldl_cons]
      rw [← deletions, happ, ih'.2]

def simulatedTree (O : MemorylessAlgorithm K) (p : List K) (i : K) : DecisionTree K :=
  restrictToPostBits i (O (p.map deletionEntry) (i, false) true)

theorem simulatedTree_exact (O : MemorylessAlgorithm K) (t : ℕ) (hO : ZeroError O IsDeletion t)
    (p : List K) (hp : p.Nodup) (hpt : p.length < t) (i : K) (hip : i ∉ p) (U : Finset K)
    (hU : ∀ x ∈ U, x ∉ p) (hiU : i ∉ U) : DecidesEmptinessOn (simulatedTree O p i) U := by
  intro G hG
  have hiG : i ∉ G := fun h => hiU (hG h)
  have hX : (insert i G).Nonempty := insert_nonempty _ _
  have hXp : ∀ j ∈ p, j ∉ insert i G := by
    intro j hj hjX
    rcases mem_insert.mp hjX with rfl | hjG
    · exact hip hj
    · exact hU j (hG hjG) hj
  obtain ⟨htr, hfold⟩ := transcript_deletions (insert i G) hX p hp hXp
  have hcl : ∀ v ∈ deletions p, IsDeletion v := by
    intro v hv
    simp only [deletions, List.mem_map] at hv
    obtain ⟨j, _, rfl⟩ := hv
    rfl
  have hlen : (deletions p).length < t := by simpa [deletions] using hpt
  have h := hO (insert i G ∪ p.toFinset) (deletions p) (i, false) hcl rfl hlen
  rw [htr, hfold] at h
  have hmem : decide (i ∈ insert i G) = true := by simp
  rw [hmem] at h
  rw [simulatedTree, (restrictToPostBits_spec i G hiG _).1, h]
  simp [applyUpdate, erase_insert hiG]

def pathCost (O : MemorylessAlgorithm K) : List K → List K → ℕ
  | _, [] => 0
  | p, i :: l => (simulatedTree O p i).numQueries (charVec l.toFinset) + pathCost O (p ++ [i]) l

theorem pathCost_le_totalQueries (O : MemorylessAlgorithm K) (L p : List K)
    (h : (p ++ L).Nodup) :
    pathCost O p L ≤ totalQueries O (p.map deletionEntry) L.toFinset (deletions L) := by
  induction L generalizing p with
  | nil => simp [pathCost, totalQueries, deletions]
  | cons i l ih =>
    have hnd : (l).Nodup := ((List.nodup_append.mp h).2.1).of_cons
    have hil : i ∉ l := (List.nodup_cons.mp (List.nodup_append.mp h).2.1).1
    have hil' : i ∉ l.toFinset := by simpa using hil
    have happ : applyUpdate (insert i l.toFinset) (i, false) = l.toFinset := by
      simp only [applyUpdate, Bool.false_eq_true, ite_false]
      exact erase_insert hil'
    have hsim := (restrictToPostBits_spec i l.toFinset hil'
      (O (p.map deletionEntry) (i, false) true)).2
    have hcost : totalQueries O (p.map deletionEntry) (i :: l).toFinset (deletions (i :: l)) =
        (O (p.map deletionEntry) (i, false) true).numQueries
            (prePostBits (insert i l.toFinset) (i, false)) +
          totalQueries O (p.map deletionEntry ++ [transcriptEntry (insert i l.toFinset) (i, false)])
            l.toFinset (deletions l) := by
      simp only [deletions, List.map_cons, totalQueries, List.toFinset_cons, mem_insert_self,
        decide_true, happ]
    rw [hcost]
    simp only [pathCost]
    apply Nat.add_le_add hsim
    rcases l with _ | ⟨j, l'⟩
    · simp [pathCost]
    · have hne : ¬(j :: l').toFinset = ∅ := by simp
      have hentry : transcriptEntry (insert i (j :: l').toFinset) (i, false) = deletionEntry i := by
        simp only [transcriptEntry, deletionEntry, mem_insert_self, decide_true, happ, hne,
          decide_false]
      rw [hentry, show p.map deletionEntry ++ [deletionEntry i] = (p ++ [i]).map deletionEntry by
        simp]
      exact ih (p ++ [i]) (by simpa using h)

theorem harmonicBound_succ (R k : ℕ) (hk : k ≤ R) :
    harmonicBound (R - k) (k + 1) = expectedFirstHit R k + harmonicBound (R - k) k := by
  unfold harmonicBound expectedFirstHit
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · simp
  · rw [ite_eq_right hk0.ne', harmonic_succ]
    have hk1 : ((k - 1 : ℕ) : ℚ) = (k : ℚ) - 1 := by
      rw [Nat.cast_sub (by omega)]
      simp
    rw [hk1, Nat.add_sub_cancel, Nat.cast_sub hk]
    have hk2 : (k : ℚ) + 1 ≠ 0 := by positivity
    push_cast
    field_simp
    ring

theorem harmonicBound_le_drawMean (O : MemorylessAlgorithm K) (t : ℕ)
    (hO : ZeroError O IsDeletion t) (k : ℕ) :
    ∀ (p : List K) (U : Finset K), p.Nodup → (∀ x ∈ U, x ∉ p) → k ≤ U.card →
      p.length + k ≤ t →
      harmonicBound (U.card - k) k ≤ drawMean U k fun l => (pathCost O p l : ℚ) := by
  induction k with
  | zero =>
    intro p U _ _ _ _
    simp [harmonicBound, drawMean, pathCost]
  | succ k ih =>
    intro p U hp hU hk hpt
    have hUne : U.Nonempty := card_pos.mp (by omega)
    apply le_drawMean_succ _ _ _ _ hUne
    intro i hi
    have hip : i ∉ p := hU i hi
    have hcard : (U.erase i).card = U.card - 1 := card_erase_of_mem hi
    simp only [pathCost, Nat.cast_add]
    rw [drawMean_add]
    have h1 : expectedFirstHit (U.card - 1) k ≤
        drawMean (U.erase i) k fun l => ((simulatedTree O p i).numQueries
          (charVec l.toFinset) : ℚ) := by
      rw [drawMean_toFinset (U.erase i) k fun G => ((simulatedTree O p i).numQueries
        (charVec G) : ℚ)]
      have hex : DecidesEmptinessOn (simulatedTree O p i) (U.erase i) :=
        simulatedTree_exact O t hO p hp (by omega) i hip (U.erase i)
          (fun x hx => hU x (mem_of_mem_erase hx)) (notMem_erase i U)
      have hav := expectedFirstHit_le_average _ _ hex k
      have hpos : (0 : ℚ) < ((U.erase i).card.choose k : ℚ) := by
        exact_mod_cast Nat.choose_pos (by omega)
      rw [le_div_iff₀ hpos, ← hcard]
      exact hav
    have h2 : harmonicBound (U.card - 1 - k) k ≤
        drawMean (U.erase i) k fun l => (pathCost O (p ++ [i]) l : ℚ) := by
      have := ih (p ++ [i]) (U.erase i)
        (List.nodup_append.mpr ⟨hp, List.nodup_singleton i, by
          intro a ha b hb heq
          rw [List.mem_singleton] at hb
          exact hip (hb ▸ heq ▸ ha)⟩)
        (by
          intro x hx hxp
          rcases List.mem_append.mp hxp with hxp | hxp
          · exact hU x (mem_of_mem_erase hx) hxp
          · simp only [List.mem_singleton] at hxp
            subst hxp
            exact notMem_erase x U hx)
        (by omega) (by simp; omega)
      rwa [hcard] at this
    have hid := harmonicBound_succ (U.card - 1) k (by omega)
    have hsub : U.card - (k + 1) = U.card - 1 - k := by omega
    rw [hsub, hid]
    linarith

theorem memorylessLowerBound [Fintype K] (t : ℕ) (A : Type) [Fintype A]
    (O : A → MemorylessAlgorithm K) (w : A → ℚ) (hw : ∀ a, 0 ≤ w a) (hw1 : ∑ a, w a = 1)
    (hO : ∀ a, ZeroError (O a) IsDeletion t) (ht : t ≤ Fintype.card K) :
    ∃ L : List K, L.Nodup ∧ L.length = t ∧
      harmonicBound (Fintype.card K - t) t ≤
        ∑ a, w a * (totalQueries (O a) [] L.toFinset (deletions L) : ℚ) := by
  set g : List K → ℚ := fun l => ∑ a, w a * (totalQueries (O a) [] l.toFinset (deletions l) : ℚ)
  have hmember : ∀ a, harmonicBound (Fintype.card K - t) t ≤
      drawMean univ t fun l => (totalQueries (O a) [] l.toFinset (deletions l) : ℚ) := by
    intro a
    have h := harmonicBound_le_drawMean (O a) t (hO a) t [] univ List.nodup_nil (by simp)
      (by simpa using ht) (by simp)
    rw [card_univ] at h
    refine h.trans (drawMean_mono _ _ _ _ fun l hl => ?_)
    have := pathCost_le_totalQueries (O a) l [] (by simpa using hl.1)
    simpa using (Nat.cast_le (α := ℚ)).mpr this
  have hmix : harmonicBound (Fintype.card K - t) t ≤ drawMean univ t g := by
    have : drawMean univ t g = ∑ a, w a * drawMean univ t fun l =>
        (totalQueries (O a) [] l.toFinset (deletions l) : ℚ) :=
      drawMean_sum_mul univ univ t w _
    rw [this]
    calc harmonicBound (Fintype.card K - t) t
        = ∑ a, w a * harmonicBound (Fintype.card K - t) t := by rw [← sum_mul, hw1, one_mul]
      _ ≤ _ := sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hmember a) (hw a)
  obtain ⟨L, ⟨hL, -, hLt⟩, hle⟩ := exists_isDraw_le univ t g (by simpa using ht)
  exact ⟨L, hL, hLt, hmix.trans hle⟩

end B0093
