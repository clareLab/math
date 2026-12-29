module

public import B0178.Configuration.PrismSlope

@[expose] public section

namespace B0178

open Function PrismPoint

variable {N l : ℕ} {K : Type} [Field K] {i j : Fin (prismSize N)}

def prismValue (x : PrismPoint N l) (t : PrismParam N → K) : K := prismAssignment t x

theorem hasSlope_base (c : Fin 2) (q : PrismParam N) :
    HasSlope (prismValue (K := K) (l := l) (base c)) q (if .inr c = q then 1 else 0) := by
  intro t u v
  by_cases h : Sum.inr c = q <;> simp [prismValue, prismAssignment, prismFlow, h]

theorem hasSlope_A (q : PrismParam N) :
    HasSlope (prismValue (K := K) (l := l) A) q 0 := by
  intro t u v
  simp [prismValue, prismAssignment, prismFlow]

theorem hasSlope_X1 (q : PrismParam N) :
    HasSlope (prismValue (K := K) (l := l) X1) q 0 := by
  intro t u v
  simp [prismValue, prismAssignment, prismFlow]

theorem hasSlope_Z0 (q : PrismParam N) :
    HasSlope (prismValue (K := K) (l := l) Z0) q 0 := by
  intro t u v
  simp [prismValue, prismAssignment, prismFlow]

theorem hasSlope_B (q : PrismParam N) :
    HasSlope (prismValue (K := K) (l := l) B) q 0 := by
  intro t u v
  simp [prismValue, prismAssignment, prismFlow]

theorem prismSign_one_ne_zero (i : Fin (prismSize N)) : prismSign i (1 : K) ≠ 0 := by
  unfold prismSign
  split <;> simp

theorem exists_slope_edge_sub (c d : Fin 2) (h : c ≠ d ∨ (i ≠ j ∧ i.val % 2 = j.val % 2)) :
    ∃ (q : PrismParam N) (a : K), HasSlope
      (prismValue (l := l) (edge c i) - prismValue (l := l) (edge d j)) q a ∧ a ≠ 0 := by
  by_cases hcd : c = d
  · subst d
    obtain ⟨hne, heq⟩ := h.resolve_left (by simp)
    have hi := prismPosition_parity i
    have hj := prismPosition_parity j
    have hn := (prismPosition_injective N).ne hne
    rcases lt_or_gt_of_ne hn with h | h
    · obtain ⟨k, h₁, h₂⟩ := exists_rungParam_between
        (show prismPosition i + 2 ≤ prismPosition j by omega)
      exact ⟨_, _, (hasSlope_edge_rung c i k).sub (hasSlope_edge_rung c j k),
        by simp [h₁, not_lt.mpr h₂, prismSign_one_ne_zero]⟩
    · obtain ⟨k, h₁, h₂⟩ := exists_rungParam_between
        (show prismPosition j + 2 ≤ prismPosition i by omega)
      exact ⟨_, _, (hasSlope_edge_rung c i k).sub (hasSlope_edge_rung c j k),
        by simp [h₁, not_lt.mpr h₂, prismSign_one_ne_zero]⟩
  · exact ⟨_, _, (hasSlope_edge_base c c i).sub (hasSlope_edge_base d c j),
      by simp [Ne.symm hcd]⟩

theorem exists_slope_edge (c : Fin 2) (i : Fin (prismSize N)) :
    ∃ (q : PrismParam N) (a : K), HasSlope (prismValue (l := l) (edge c i)) q a ∧ a ≠ 0 :=
  ⟨_, _, hasSlope_edge_base c c i, by simp⟩

theorem exists_slope_edge_rung (c : Fin 2) (hi : i ≠ prismZero N) :
    ∃ (q : RungParam N) (a : K), HasSlope (prismValue (l := l) (edge c i)) (.inl q) a ∧ a ≠ 0 := by
  let k : RungParam N := ⟨prismZero N, not_isMissing_prismZero N, by simp [prismZero]⟩
  have hn : i.val ≠ 0 := fun h => hi (Fin.ext h)
  have he : prismPosition i < prismPosition k.val := by simp [prismPosition, hn, k, prismZero]
  exact ⟨k, _, hasSlope_edge_rung c i k, by simp [he, prismSign_one_ne_zero]⟩

theorem exists_slope_separating_rung (c : Fin 2)
    (h : prismPosition i + 3 ≤ prismPosition j) (hn : j ≠ prismPrev i)
    (r : {r // ¬ IsMissing N r}) :
    ∃ (q : RungParam N) (a b : K), HasSlope (prismValue (l := l) (rung r)) (.inl q) a ∧
      HasSlope (prismValue (l := l) (edge c i) - prismValue (l := l) (edge c j)) (.inl q) b ∧
      ((a = 0 ∧ b ≠ 0) ∨ (a ≠ 0 ∧ b = 0)) := by
  by_cases hr : r.val = prismOne N
  · obtain ⟨k, hk⟩ := exists_rungParam_outside hn
    refine ⟨k, _, _, hasSlope_rung_rung r k,
      (hasSlope_edge_rung c i k).sub (hasSlope_edge_rung c j k), Or.inr ⟨?_, ?_⟩⟩
    · simp [hr, prismSign_one_ne_zero]
    · rcases hk with h₁ | h₁
      · simp [not_lt.mpr h₁, show ¬ prismPosition j < prismPosition k.val by omega]
      · simp [h₁, show prismPosition i < prismPosition k.val by omega]
  · obtain ⟨k, hi, hj, hne⟩ := exists_rungParam_between_ne h (prismPosition r.val)
    have hn' : r.val ≠ k.val := fun he => hne (congrArg prismPosition he.symm)
    refine ⟨k, _, _, hasSlope_rung_rung r k,
      (hasSlope_edge_rung c i k).sub (hasSlope_edge_rung c j k), Or.inl ⟨?_, ?_⟩⟩
    · simp [hr, hn']
    · simp [hi, not_lt.mpr hj, prismSign_one_ne_zero]

end B0178
