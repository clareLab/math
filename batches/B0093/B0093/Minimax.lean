module

public import B0093.UpperBound

@[expose] public section

namespace B0093

open Finset

variable {K : Type} [DecidableEq K]

theorem zeroError_mono {O : MemorylessAlgorithm K} {P : Update K → Prop} {t t' : ℕ}
    (h : ZeroError O P t) (ht : t' ≤ t) : ZeroError O P t' :=
  fun F σ u hσ hu hlen => h F σ u hσ hu (lt_of_lt_of_le hlen ht)

theorem zeroError_deletion {O : MemorylessAlgorithm K} {t : ℕ}
    (h : ZeroError O (fun _ => True) t) : ZeroError O IsDeletion t :=
  fun F σ u _ _ hlen => h F σ u (fun _ _ => trivial) trivial hlen

theorem harmonicBound_le_minimaxValue (N T k : ℕ) (hk : k ≤ min T N) :
    harmonicBound (N - k) k ≤ minimaxValue N T := by
  unfold minimaxValue
  exact le_sup' (fun k => harmonicBound (N - k) k) (mem_range.mpr (by omega))

theorem achievesExpectedCost_minimaxValue [Fintype K] (P : Update K → Prop) (T : ℕ)
    (hP : ∀ O : MemorylessAlgorithm K, ZeroError O (fun _ => True) T → ZeroError O P T) :
    AchievesExpectedCost K P T (minimaxValue (Fintype.card K) T) := by
  set M := Fintype.card (Equiv.Perm K)
  have hM : (0 : ℚ) < M := by exact_mod_cast Fintype.card_pos
  refine ⟨Equiv.Perm K, inferInstance, randomOrderSearch, fun _ => 1 / (M : ℚ),
    fun _ => by positivity, ?_, fun π => hP _ (randomOrderSearch_zeroError π T), ?_⟩
  · rw [sum_const, card_univ, nsmul_eq_mul, mul_one_div, div_self hM.ne']
  · intro F σ _ hlen
    obtain ⟨k, hk, hle⟩ := randomOrderSearch_bound F σ
    have hsum : ∑ π : Equiv.Perm K, 1 / (M : ℚ) * (totalQueries (randomOrderSearch π) [] F σ : ℚ) =
        (∑ π, (totalQueries (randomOrderSearch π) [] F σ : ℚ)) / M := by
      rw [sum_div]
      apply sum_congr rfl
      intro π _
      ring
    rw [hsum]
    exact hle.trans (harmonicBound_le_minimaxValue _ _ _ (by omega))

theorem minimaxValue_le [Fintype K] (P : Update K → Prop) (T : ℕ) (q : ℚ)
    (hP : ∀ O : MemorylessAlgorithm K, ZeroError O P T → ZeroError O IsDeletion T)
    (hPc : ∀ v : Update K, IsDeletion v → P v) (h : AchievesExpectedCost K P T q) :
    minimaxValue (Fintype.card K) T ≤ q := by
  obtain ⟨A, _, O, w, hw, hw1, hO, hcost⟩ := h
  unfold minimaxValue
  apply sup'_le
  intro k hk
  have hk' : k ≤ min T (Fintype.card K) := Nat.lt_succ_iff.mp (mem_range.mp hk)
  obtain ⟨L, _, hL, hle⟩ := memorylessLowerBound k A O w hw hw1
    (fun a => zeroError_mono (hP _ (hO a)) (by omega)) (by omega)
  refine hle.trans (hcost _ _ ?_ (by simp only [deletions, List.length_map]; omega))
  intro v hv
  apply hPc
  simp only [deletions, List.mem_map] at hv
  obtain ⟨j, _, rfl⟩ := hv
  rfl

theorem memorylessMinimax [Fintype K] (T : ℕ) :
    IsLeast {q | AchievesExpectedCost K IsDeletion T q} (minimaxValue (Fintype.card K) T) ∧
      IsLeast {q | AchievesExpectedCost K (fun _ => True) T q}
        (minimaxValue (Fintype.card K) T) :=
  ⟨⟨achievesExpectedCost_minimaxValue _ T fun _ h => zeroError_deletion h,
      fun q hq => minimaxValue_le _ T q (fun _ h => h) (fun _ h => h) hq⟩,
    ⟨achievesExpectedCost_minimaxValue _ T fun _ h => h,
      fun q hq => minimaxValue_le _ T q (fun _ h => zeroError_deletion h) (fun _ _ => trivial) hq⟩⟩

end B0093
