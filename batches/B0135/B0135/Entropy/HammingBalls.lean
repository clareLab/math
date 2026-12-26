module

public import B0135.Entropy.Basic
public import B0135.Entropy.Counting
public import B0135.Entropy.Patterns

@[expose] public section

namespace B0135

open Finset

theorem ncard_agreeOutside_le {V C : Type*} [Fintype V] [Finite C] (t : V → C) (B : Finset V) :
    {s : V → C | ∀ v ∉ B, s v = t v}.ncard ≤ Nat.card C ^ B.card := by
  classical
  have hinj : Set.InjOn (fun s : V → C => fun b : B => s b)
      {s : V → C | ∀ v ∉ B, s v = t v} := by
    intro s hs s' hs' h
    funext v
    by_cases hv : v ∈ B
    · exact congrFun h ⟨v, hv⟩
    · rw [hs v hv, hs' v hv]
  have h := Set.ncard_le_ncard_of_injOn _ (fun s _ => Set.mem_univ _) hinj (Set.toFinite _)
  rw [Set.ncard_univ, Nat.card_fun, Nat.card_eq_fintype_card (α := B), Fintype.card_coe] at h
  exact h

open Classical in
theorem ncard_le_of_hammingClose {V C : Type*} [Fintype V] [Finite C] (S T : Set (V → C))
    {κ : ℝ} (h0 : 0 < κ) (h1 : κ ≤ 1 / 2)
    (hST : ∀ s ∈ S, ∃ t ∈ T, ((univ.filter fun v => s v ≠ t v).card : ℝ) ≤
      κ * Fintype.card V) :
    (S.ncard : ℝ) ≤ T.ncard * Real.exp (Fintype.card V * Real.binEntropy κ) *
      (Nat.card C : ℝ) ^ (κ * Fintype.card V) := by
  classical
  set m := Fintype.card V
  set small := (univ : Finset V).powerset.filter fun B => (B.card : ℝ) ≤ κ * m
  set P : (V → C) → Finset V → Set (V → C) := fun t B => {s | ∀ v ∉ B, s v = t v}
  have hTf : T.Finite := Set.toFinite T
  have hsub : S ⊆ ⋃ t ∈ hTf.toFinset, ⋃ B ∈ small, P t B := by
    intro s hs
    obtain ⟨t, ht, hst⟩ := hST s hs
    simp only [Set.mem_iUnion]
    refine ⟨t, hTf.mem_toFinset.2 ht, univ.filter fun v => s v ≠ t v, ?_, ?_⟩
    · simp only [small, mem_filter, mem_powerset, subset_univ, true_and]
      exact hst
    · intro v hv
      simpa using hv
  have hP : ∀ t ∈ hTf.toFinset, ∀ B ∈ small,
      ((P t B).ncard : ℝ) ≤ (Nat.card C : ℝ) ^ (κ * m) := by
    intro t _ B hB
    have hBm : (B.card : ℝ) ≤ κ * m := (mem_filter.1 hB).2
    have h1' : ((P t B).ncard : ℝ) ≤ ((Nat.card C ^ B.card : ℕ) : ℝ) := by
      exact_mod_cast ncard_agreeOutside_le t B
    rcases Nat.eq_zero_or_pos m with hm | hm
    · have hB0 : B.card = 0 := by
        have : B.card ≤ m := card_le_univ B
        omega
      calc ((P t B).ncard : ℝ) ≤ ((Nat.card C ^ B.card : ℕ) : ℝ) := h1'
        _ = (Nat.card C : ℝ) ^ (κ * m) := by
            rw [hB0, pow_zero, Nat.cast_one, hm, Nat.cast_zero, mul_zero, Real.rpow_zero]
    · have hV : Nonempty V := Fintype.card_pos_iff.1 hm
      have hC : 1 ≤ Nat.card C := by
        obtain ⟨v⟩ := hV
        exact Nat.one_le_iff_ne_zero.2 (Nat.card_ne_zero.2 ⟨⟨t v⟩, inferInstance⟩)
      have hC1 : (1 : ℝ) ≤ Nat.card C := by exact_mod_cast hC
      calc ((P t B).ncard : ℝ) ≤ ((Nat.card C ^ B.card : ℕ) : ℝ) := h1'
        _ = (Nat.card C : ℝ) ^ ((B.card : ℕ) : ℝ) := by
            rw [Real.rpow_natCast, Nat.cast_pow]
        _ ≤ (Nat.card C : ℝ) ^ (κ * m) := Real.rpow_le_rpow_of_exponent_le hC1 hBm
  have hfin : ∀ t B, (P t B).Finite := fun t B => Set.toFinite _
  calc (S.ncard : ℝ) ≤ ((⋃ t ∈ hTf.toFinset, ⋃ B ∈ small, P t B).ncard : ℝ) := by
        exact_mod_cast Set.ncard_le_ncard hsub (Set.toFinite _)
    _ ≤ ∑ t ∈ hTf.toFinset, ((⋃ B ∈ small, P t B).ncard : ℝ) := by
        exact_mod_cast Finset.set_ncard_biUnion_le _ _
    _ ≤ ∑ t ∈ hTf.toFinset, ∑ B ∈ small, ((P t B).ncard : ℝ) := by
        refine sum_le_sum fun t _ => ?_
        exact_mod_cast Finset.set_ncard_biUnion_le _ _
    _ ≤ ∑ _t ∈ hTf.toFinset, ∑ _B ∈ small, (Nat.card C : ℝ) ^ (κ * m) :=
        sum_le_sum fun t ht => sum_le_sum fun B hB => hP t ht B hB
    _ = (T.ncard : ℝ) * ((small.card : ℝ) * (Nat.card C : ℝ) ^ (κ * m)) := by
        rw [sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, Set.ncard_eq_toFinset_card T hTf]
    _ ≤ (T.ncard : ℝ) * (Real.exp (m * Real.binEntropy κ) * (Nat.card C : ℝ) ^ (κ * m)) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (by positivity))
          (Nat.cast_nonneg _)
        have := card_filter_powerset_le_exp (univ : Finset V) h0 h1
        rw [card_univ] at this
        exact this
    _ = _ := by ring

theorem logCard_div_le_add_of_hammingClose {V C : Type*} [Finite V] [Nonempty V] [Finite C]
    (S T : Set (V → C)) {κ η : ℝ} (h0 : 0 < κ) (h1 : κ ≤ 1 / 2)
    (hκη : Real.binEntropy κ + κ * Real.log (Nat.card C) ≤ η)
    (hST : ∀ s ∈ S, ∃ t ∈ T, ({v | s v ≠ t v}.ncard : ℝ) ≤ κ * Nat.card V) :
    logCard S.ncard / (Nat.card V : EReal) ≤
      (η : EReal) + logCard T.ncard / (Nat.card V : EReal) := by
  classical
  let : Fintype V := Fintype.ofFinite V
  have hd : 0 < Nat.card V := Nat.card_pos
  rcases Nat.eq_zero_or_pos S.ncard with hS | hS
  · rw [hS, logCard_zero_div _ hd.ne']
    exact bot_le
  obtain ⟨s, hs⟩ := Set.nonempty_of_ncard_ne_zero hS.ne'
  have hST' : ∀ s ∈ S, ∃ t ∈ T, ((univ.filter fun v => s v ≠ t v).card : ℝ) ≤
      κ * Fintype.card V := by
    intro s hs
    obtain ⟨t, ht, h⟩ := hST s hs
    refine ⟨t, ht, ?_⟩
    rw [← Nat.card_eq_fintype_card, ← ncard_setOf_eq_card_filter]
    exact h
  obtain ⟨t₀, ht₀, -⟩ := hST s hs
  have hT : 0 < T.ncard := Set.ncard_pos (Set.toFinite T) |>.2 ⟨t₀, ht₀⟩
  have hC : 0 < Nat.card C := by
    obtain ⟨v⟩ := ‹Nonempty V›
    exact Nat.card_pos_iff.2 ⟨⟨s v⟩, inferInstance⟩
  have hbound := ncard_le_of_hammingClose S T h0 h1 hST'
  rw [← Nat.card_eq_fintype_card] at hbound
  rw [logCard_div_eq hS.ne', logCard_div_eq hT.ne', ← EReal.coe_add, EReal.coe_le_coe_iff]
  have hd' : (0 : ℝ) < Nat.card V := by exact_mod_cast hd
  have hC' : (0 : ℝ) < Nat.card C := by exact_mod_cast hC
  have hT' : (0 : ℝ) < T.ncard := by exact_mod_cast hT
  have hlog : Real.log S.ncard ≤ Real.log T.ncard + Nat.card V * Real.binEntropy κ +
      κ * Nat.card V * Real.log (Nat.card C) := by
    calc Real.log S.ncard ≤ Real.log (T.ncard * Real.exp (Nat.card V * Real.binEntropy κ) *
          (Nat.card C : ℝ) ^ (κ * Nat.card V)) :=
          Real.log_le_log (by exact_mod_cast hS) hbound
      _ = _ := by
          rw [Real.log_mul (by positivity) (by positivity), Real.log_mul hT'.ne' (by positivity),
            Real.log_exp, Real.log_rpow hC']
  rw [div_le_iff₀ hd', add_mul, div_mul_cancel₀ _ hd'.ne']
  nlinarith [mul_le_mul_of_nonneg_left hκη hd'.le]

theorem exists_small_parameter (L δ ε : ℝ) (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ κ : ℝ, 0 < κ ∧ κ ≤ δ ∧ κ ≤ 1 / 2 ∧ Real.binEntropy κ + κ * L ≤ ε := by
  have hcont : Continuous fun κ : ℝ => Real.binEntropy κ + κ * L := by fun_prop
  obtain ⟨η, hη, hηf⟩ := Metric.continuous_iff.1 hcont 0 ε hε
  have hpos : 0 < min (η / 2) (min δ (1 / 2)) := by positivity
  refine ⟨min (η / 2) (min δ (1 / 2)), hpos, (min_le_right _ _).trans (min_le_left _ _),
    (min_le_right _ _).trans (min_le_right _ _), ?_⟩
  have h := hηf (min (η / 2) (min δ (1 / 2))) (by
    rw [Real.dist_eq, sub_zero, abs_of_pos hpos]
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith))
  rw [Real.dist_eq] at h
  simp only [Real.binEntropy_zero, zero_mul, add_zero, sub_zero] at h
  exact (le_abs_self _).trans h.le

end B0135
