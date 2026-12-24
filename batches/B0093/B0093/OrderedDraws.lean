module

public import B0093.DecisionTrees
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace B0093

open Finset

variable {K : Type} [DecidableEq K]

def drawMean : Finset K → ℕ → (List K → ℚ) → ℚ
  | _, 0, g => g []
  | U, k + 1, g => (∑ i ∈ U, drawMean (U.erase i) k fun l => g (i :: l)) / U.card

def IsDraw (U : Finset K) (k : ℕ) (l : List K) : Prop :=
  l.Nodup ∧ (∀ x ∈ l, x ∈ U) ∧ l.length = k

theorem isDraw_cons {U : Finset K} {k : ℕ} {i : K} {l : List K} (hi : i ∈ U)
    (hl : IsDraw (U.erase i) k l) : IsDraw U (k + 1) (i :: l) := by
  obtain ⟨h1, h2, h3⟩ := hl
  refine ⟨List.nodup_cons.mpr ⟨fun h => ?_, h1⟩, ?_, by simp [h3]⟩
  · exact notMem_erase i U (h2 i h)
  · intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hi
    · exact mem_of_mem_erase (h2 x hx)

theorem drawMean_mono (U : Finset K) (k : ℕ) (g g' : List K → ℚ)
    (h : ∀ l, IsDraw U k l → g l ≤ g' l) : drawMean U k g ≤ drawMean U k g' := by
  induction k generalizing U g g' with
  | zero => exact h [] ⟨List.nodup_nil, by simp, rfl⟩
  | succ k ih =>
    simp only [drawMean]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply sum_le_sum
    intro i hi
    exact ih _ _ _ fun l hl => h _ (isDraw_cons hi hl)

theorem drawMean_sum_mul {A : Type} (s : Finset A) (U : Finset K) (k : ℕ) (w : A → ℚ)
    (g : A → List K → ℚ) :
    drawMean U k (fun l => ∑ a ∈ s, w a * g a l) = ∑ a ∈ s, w a * drawMean U k (g a) := by
  induction k generalizing U g with
  | zero => rfl
  | succ k ih =>
    simp only [drawMean]
    simp_rw [ih, mul_div_assoc', ← sum_div]
    congr 1
    rw [sum_comm]
    simp_rw [mul_sum]

theorem drawMean_add (U : Finset K) (k : ℕ) (g h : List K → ℚ) :
    drawMean U k (fun l => g l + h l) = drawMean U k g + drawMean U k h := by
  induction k generalizing U g h with
  | zero => rfl
  | succ k ih =>
    simp only [drawMean]
    simp_rw [ih, sum_add_distrib, add_div]

theorem le_drawMean_succ (U : Finset K) (k : ℕ) (g : List K → ℚ) (c : ℚ) (hU : U.Nonempty)
    (h : ∀ i ∈ U, c ≤ drawMean (U.erase i) k fun l => g (i :: l)) :
    c ≤ drawMean U (k + 1) g := by
  simp only [drawMean]
  have hc : (0 : ℚ) < U.card := by exact_mod_cast hU.card_pos
  rw [le_div_iff₀ hc]
  calc c * U.card = ∑ _i ∈ U, c := by rw [sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ _ := sum_le_sum h

theorem exists_isDraw_le (U : Finset K) (k : ℕ) (g : List K → ℚ) (hk : k ≤ U.card) :
    ∃ l, IsDraw U k l ∧ drawMean U k g ≤ g l := by
  induction k generalizing U g with
  | zero => exact ⟨[], ⟨List.nodup_nil, by simp, rfl⟩, le_rfl⟩
  | succ k ih =>
    have hU : U.Nonempty := card_pos.mp (by omega)
    obtain ⟨i, hi, hmax⟩ := exists_max_image U
      (fun i => drawMean (U.erase i) k fun l => g (i :: l)) hU
    have hk' : k ≤ (U.erase i).card := by rw [card_erase_of_mem hi]; omega
    obtain ⟨l, hl, hle⟩ := ih (U.erase i) (fun l => g (i :: l)) hk'
    refine ⟨i :: l, isDraw_cons hi hl, le_trans ?_ hle⟩
    simp only [drawMean]
    have hc : (0 : ℚ) < U.card := by exact_mod_cast hU.card_pos
    rw [div_le_iff₀ hc]
    calc ∑ j ∈ U, drawMean (U.erase j) k (fun l => g (j :: l))
        ≤ ∑ _j ∈ U, drawMean (U.erase i) k (fun l => g (i :: l)) := sum_le_sum hmax
      _ = _ := by rw [sum_const, nsmul_eq_mul, mul_comm]

theorem sum_powersetCard_erase_insert (U : Finset K) (k : ℕ) (h : Finset K → ℚ) :
    ∑ i ∈ U, ∑ G ∈ (U.erase i).powersetCard k, h (insert i G) =
      (k + 1 : ℚ) * ∑ G ∈ U.powersetCard (k + 1), h G := by
  have step : ∀ i ∈ U, ∑ G ∈ (U.erase i).powersetCard k, h (insert i G) =
      ∑ G ∈ (U.powersetCard (k + 1)).filter (fun G => i ∈ G), h G := by
    intro i hi
    apply sum_nbij' (insert i) (fun G => G.erase i)
    · intro G hG
      rw [mem_powersetCard] at hG
      obtain ⟨hGU, hGc⟩ := hG
      have hiG : i ∉ G := fun h => notMem_erase i U (hGU h)
      rw [mem_filter, mem_powersetCard]
      refine ⟨⟨insert_subset hi (hGU.trans (erase_subset _ _)), ?_⟩, mem_insert_self _ _⟩
      rw [card_insert_of_notMem hiG, hGc]
    · intro G hG
      rw [mem_filter, mem_powersetCard] at hG
      obtain ⟨⟨hGU, hGc⟩, hiG⟩ := hG
      rw [mem_powersetCard]
      refine ⟨erase_subset_erase _ hGU, ?_⟩
      rw [card_erase_of_mem hiG, hGc, Nat.add_sub_cancel]
    · intro G hG
      rw [mem_powersetCard] at hG
      exact erase_insert fun h => notMem_erase i U (hG.1 h)
    · intro G hG
      rw [mem_filter] at hG
      exact insert_erase hG.2
    · intro G _
      rfl
  rw [sum_congr rfl step]
  rw [sum_comm' (t' := U.powersetCard (k + 1)) (s' := fun G => G)]
  · rw [mul_sum]
    apply sum_congr rfl
    intro G hG
    rw [sum_const, (mem_powersetCard.mp hG).2, nsmul_eq_mul]
    push_cast
    ring
  · intro i G
    simp only [mem_filter, mem_powersetCard]
    constructor
    · rintro ⟨hi, ⟨hGU, hGc⟩, hiG⟩
      exact ⟨hiG, hGU, hGc⟩
    · rintro ⟨hiG, hGU, hGc⟩
      exact ⟨hGU hiG, ⟨hGU, hGc⟩, hiG⟩

theorem drawMean_toFinset (U : Finset K) (k : ℕ) (h : Finset K → ℚ) :
    drawMean U k (fun l => h l.toFinset) =
      (∑ G ∈ U.powersetCard k, h G) / (U.card.choose k : ℚ) := by
  induction k generalizing U h with
  | zero => simp [drawMean]
  | succ k ih =>
    simp only [drawMean, List.toFinset_cons]
    rcases U.eq_empty_or_nonempty with rfl | hU
    · simp
    have hn : 1 ≤ U.card := hU.card_pos
    have hsum : ∑ i ∈ U, drawMean (U.erase i) k (fun l => h (insert i l.toFinset)) =
        (∑ i ∈ U, ∑ G ∈ (U.erase i).powersetCard k, h (insert i G)) /
          ((U.card - 1).choose k : ℚ) := by
      rw [sum_div]
      apply sum_congr rfl
      intro i hi
      rw [ih (U.erase i) (fun G => h (insert i G)), card_erase_of_mem hi]
    rw [hsum, sum_powersetCard_erase_insert, div_div]
    have hc := Nat.add_one_mul_choose_eq (U.card - 1) k
    rw [Nat.sub_add_cancel hn] at hc
    have hc' : ((U.card - 1).choose k : ℚ) * (U.card : ℚ) =
        (k + 1 : ℚ) * (U.card.choose (k + 1) : ℚ) := by
      have : ((U.card : ℚ)) * ((U.card - 1).choose k : ℚ) =
          (U.card.choose (k + 1) : ℚ) * ((k : ℚ) + 1) := by exact_mod_cast hc
      linarith
    rw [hc', mul_div_mul_left _ _ (by positivity)]

end B0093
