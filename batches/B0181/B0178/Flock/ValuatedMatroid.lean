module

public import B0178.Flock.Exchange

@[expose] public section

noncomputable section

namespace B0178

open Module

variable {K α : Type} [Field K] [Fintype α] [DecidableEq α]
  {V : (α → ℤ) → Submodule K (α → K)} {r : ℕ}

omit [Fintype α] in
theorem exists_ne_zero_sub_single (hV : IsFlock K r V) {a : α → ℤ} {i k : α}
    (hik : i ≠ k) (h : ∃ w ∈ V a, w i ≠ 0) : ∃ w ∈ V (a - Pi.single k 1), w i ≠ 0 := by
  obtain ⟨w, hw, hwi⟩ := h
  have h₁ := hV.2 (a - Pi.single k 1) k
  rw [sub_add_cancel] at h₁
  have hz : zeroAt K k w ∈ (V a).map (zeroAt K k) := ⟨w, hw, rfl⟩
  rw [← h₁] at hz
  refine ⟨_, hz.1, ?_⟩
  rw [zeroAt_apply, ite_eq_right hik]
  exact hwi

omit [Fintype α] in
theorem exists_ne_zero_sub_single_pow (hV : IsFlock K r V) {i k : α} (hik : i ≠ k)
    (n : ℕ) : ∀ a : α → ℤ, (∃ w ∈ V a, w i ≠ 0) →
      ∃ w ∈ V (a - Pi.single k (n : ℤ)), w i ≠ 0 := by
  induction n with
  | zero =>
    intro a h
    simpa using h
  | succ n ih =>
    intro a h
    have e : a - Pi.single k ((n + 1 : ℕ) : ℤ) = a - Pi.single k (n : ℤ) - Pi.single k 1 := by
      rw [sub_sub, ← Pi.single_add, Nat.cast_succ]
    rw [e]
    exact exists_ne_zero_sub_single hV hik (ih a h)

omit [Fintype α] in
theorem exists_ne_zero_sub_sum (hV : IsFlock K r V) {i : α} (n : ℕ)
    (S : Finset α) (hiS : i ∉ S) : ∀ a : α → ℤ, (∃ w ∈ V a, w i ≠ 0) →
      ∃ w ∈ V (a - ∑ k ∈ S, Pi.single k (n : ℤ)), w i ≠ 0 := by
  induction S using Finset.induction_on with
  | empty =>
    intro a h
    simpa using h
  | insert k S hk ih =>
    intro a h
    have hik : i ≠ k := fun h' => hiS (h' ▸ Finset.mem_insert_self k S)
    rw [Finset.sum_insert hk, add_comm, ← sub_sub]
    exact exists_ne_zero_sub_single_pow hV hik n _
      (ih (fun h' => hiS (Finset.mem_insert_of_mem h')) a h)

omit [DecidableEq α] in
theorem exists_abs_flockValuation_le (V : (α → ℤ) → Submodule K (α → K)) (r : ℕ) :
    ∃ Q : ℕ, ∀ D : Finset α, -(Q : ℤ) ≤ flockValuation V r D ∧ flockValuation V r D ≤ Q := by
  refine ⟨∑ D : Finset α, (flockValuation V r D).natAbs, fun D => ?_⟩
  have h₁ : (flockValuation V r D).natAbs ≤ ∑ D : Finset α, (flockValuation V r D).natAbs :=
    Finset.single_le_sum (f := fun D => (flockValuation V r D).natAbs)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ D)
  have h₂ : (((flockValuation V r D).natAbs : ℕ) : ℤ) ≤
      ((∑ D : Finset α, (flockValuation V r D).natAbs : ℕ) : ℤ) := by exact_mod_cast h₁
  rw [← Int.abs_eq_natAbs] at h₂
  exact ⟨by have := neg_abs_le (flockValuation V r D); linarith,
    by have := le_abs_self (flockValuation V r D); linarith⟩

theorem flockValuation_exchange (hV : IsFlock K r V) {B C : Finset α}
    (hB : ∃ a, Function.Bijective (restrictTo (V a) ↑B))
    (hC : ∃ a, Function.Bijective (restrictTo (V a) ↑C)) {i : α} (hi : i ∈ B) (hiC : i ∉ C) :
    ∃ j ∈ C, j ∉ B ∧ (∃ a, Function.Bijective (restrictTo (V a) ↑(insert j (B.erase i)))) ∧
      (∃ a, Function.Bijective (restrictTo (V a) ↑(insert i (C.erase j)))) ∧
      flockValuation V r (insert j (B.erase i)) + flockValuation V r (insert i (C.erase j)) ≤
        flockValuation V r B + flockValuation V r C := by
  classical
  by_contra hfail
  have hf : ∀ j ∈ C, j ∉ B →
      (∃ a, Function.Bijective (restrictTo (V a) ↑(insert j (B.erase i)))) →
      (∃ a, Function.Bijective (restrictTo (V a) ↑(insert i (C.erase j)))) →
      flockValuation V r B + flockValuation V r C <
        flockValuation V r (insert j (B.erase i)) + flockValuation V r (insert i (C.erase j)) := by
    intro j hj hjB h₁ h₂
    by_contra h
    exact hfail ⟨j, hj, hjB, h₁, h₂, not_lt.1 h⟩
  obtain ⟨Q, hQ⟩ := exists_abs_flockValuation_le V r
  have hQ0 : (0 : ℤ) ≤ Q := Nat.cast_nonneg Q
  obtain ⟨t, ht⟩ : ∃ t : α → ℤ, ∀ e, t e =
      if ∃ a, Function.Bijective (restrictTo (V a) ↑(insert e (B.erase i))) then
        flockValuation V r (insert e (B.erase i)) - flockValuation V r B
      else 4 * (Q : ℤ) + 1 := ⟨_, fun e => rfl⟩
  have ht₁ : ∀ e, -2 * (Q : ℤ) ≤ t e ∧ t e ≤ 4 * Q + 1 := by
    intro e
    rw [ht e]
    split_ifs
    · have := hQ (insert e (B.erase i))
      have := hQ B
      constructor <;> linarith
    · constructor <;> linarith
  obtain ⟨w, hw⟩ : ∃ w : α → ℤ, ∀ e, w e =
      if e = i then 0 else if e ∈ B then 8 * (Q : ℤ) + 2 else if e ∈ C then t e
        else -(8 * (Q : ℤ) + 2) := ⟨_, fun e => rfl⟩
  have hBw : Function.Bijective (restrictTo (V w) ↑B) := by
    refine bijective_of_forall_exchange hV hB w fun b hb d hd hsupp => ?_
    have hdi : d ≠ i := fun h => hd (h ▸ hi)
    have h₁ := hQ (insert d (B.erase b))
    have h₂ := hQ B
    have hwd : w d = if d ∈ C then t d else -(8 * (Q : ℤ) + 2) := by
      rw [hw d]
      simp only [hdi, hd, ↓reduceIte]
    by_cases hbi : b = i
    · subst hbi
      have hwb : w b = 0 := by rw [hw b]; simp
      rw [hwd, hwb]
      split_ifs
      · rw [ht d, ite_eq_left hsupp]
        linarith
      · linarith
    · have hwb : w b = 8 * (Q : ℤ) + 2 := by rw [hw b]; simp [hbi, hb]
      have := ht₁ d
      rw [hwd, hwb]
      split_ifs <;> linarith
  have hloop : ∃ x ∈ V w, x i ≠ 0 :=
    exists_ne_zero_of_projectionRank_ne_zero
      (by rw [projectionRank_singleton_of_bijective (Finset.mem_coe.2 hi) hBw]; exact one_ne_zero)
  set S : Finset α := (B.filter fun e => e ∉ C).erase i with hS
  have hloop' := exists_ne_zero_sub_sum hV (2 * (8 * Q + 2)) S (Finset.notMem_erase i _) w hloop
  have hcast : (((2 * (8 * Q + 2) : ℕ) : ℤ)) = 2 * (8 * (Q : ℤ) + 2) := by push_cast; ring
  rw [hcast] at hloop'
  set w' : α → ℤ := w - ∑ k ∈ S, Pi.single k (2 * (8 * (Q : ℤ) + 2)) with hw'
  have hw'e : ∀ e, w' e = w e - if e ∈ S then 2 * (8 * (Q : ℤ) + 2) else 0 := by
    intro e
    rw [hw', Pi.sub_apply, sum_single_apply]
  have hmemS : ∀ e, e ∈ S ↔ e ≠ i ∧ e ∈ B ∧ e ∉ C := by
    intro e
    rw [hS, Finset.mem_erase, Finset.mem_filter]
  have hw'C : ∀ e ∈ C, w' e = if e ∈ B then 8 * (Q : ℤ) + 2 else t e := by
    intro e he
    have hei : e ≠ i := fun h => hiC (h ▸ he)
    have heS : e ∉ S := fun h => ((hmemS e).1 h).2.2 he
    rw [hw'e e, hw e]
    simp only [hei, heS, he, ↓reduceIte, sub_zero]
  have hw'i : w' i = 0 := by
    have hiS : i ∉ S := Finset.notMem_erase i _
    rw [hw'e i, hw i]
    simp [hiS]
  have hw'out : ∀ e, e ∉ C → e ≠ i → w' e = -(8 * (Q : ℤ) + 2) := by
    intro e he hei
    rw [hw'e e, hw e]
    by_cases heB : e ∈ B
    · have heS : e ∈ S := (hmemS e).2 ⟨hei, heB, he⟩
      simp only [hei, heB, heS, ↓reduceIte]
      ring
    · have heS : e ∉ S := fun h => heB ((hmemS e).1 h).2.1
      simp only [hei, heB, heS, he, ↓reduceIte, sub_zero]
  have hCw : Function.Bijective (restrictTo (V w') ↑C) := by
    refine bijective_of_forall_exchange hV hC w' fun c hc d hd hsupp => ?_
    have h₁ := hQ (insert d (C.erase c))
    have h₂ := hQ C
    rw [hw'C c hc]
    by_cases hcB : c ∈ B
    · simp only [hcB, ↓reduceIte]
      by_cases hdi : d = i
      · subst hdi
        rw [hw'i]
        linarith
      · rw [hw'out d hd hdi]
        linarith
    · simp only [hcB, ↓reduceIte]
      have := ht₁ c
      by_cases hdi : d = i
      · subst hdi
        rw [hw'i]
        by_cases hsB : ∃ a, Function.Bijective (restrictTo (V a) ↑(insert c (B.erase d)))
        · have := hf c hc hcB hsB hsupp
          rw [ht c, ite_eq_left hsB]
          linarith
        · rw [ht c, ite_eq_right hsB]
          linarith
      · rw [hw'out d hd hdi]
        linarith
  obtain ⟨j, hj, hbij⟩ := exists_bijective_insert_erase hCw hiC hloop'.choose_spec.1
    hloop'.choose_spec.2
  have h₁ := flockValuation_eq hV hbij
  have h₂ := flockValuation_eq hV hCw
  have h₃ := sum_insert_erase (f := w') hj hiC
  rw [hw'i, hw'C j hj] at h₃
  have h₄ := hQ (insert i (C.erase j))
  have h₅ := hQ C
  by_cases hjB : j ∈ B
  · simp only [hjB, ↓reduceIte] at h₃
    linarith
  · simp only [hjB, ↓reduceIte] at h₃
    by_cases hsB : ∃ a, Function.Bijective (restrictTo (V a) ↑(insert j (B.erase i)))
    · have := hf j hj hjB hsB ⟨w', hbij⟩
      rw [ht j, ite_eq_left hsB] at h₃
      linarith
    · rw [ht j, ite_eq_right hsB] at h₃
      linarith

theorem isMatroidValuation_flockValuation (hV : IsFlock K r V) {M : Matroid α}
    (hM : ∀ B : Set α, M.IsBase B ↔ ∃ a, Function.Bijective (restrictTo (V a) B)) :
    IsMatroidValuation M (flockValuation V r) := by
  intro B C hB hC i hi
  rw [Finset.mem_sdiff] at hi
  obtain ⟨j, hj, hjB, h₁, h₂, h₃⟩ :=
    flockValuation_exchange hV ((hM _).1 hB) ((hM _).1 hC) hi.1 hi.2
  exact ⟨j, Finset.mem_sdiff.2 ⟨hj, hjB⟩, (hM _).2 h₁, (hM _).2 h₂, h₃⟩

theorem exists_isMatroidValuation (hV : IsFlock K r V) {M : Matroid α}
    (hM : ∀ B : Set α, M.IsBase B ↔
      ∃ a, Function.Bijective fun w : V a => fun j : B => (w : α → K) j) :
    ∃ ν : Finset α → ℤ, IsMatroidValuation M ν ∧
      ∀ (a : α → ℤ) (B : Finset α), (Function.Bijective fun w : V a =>
        fun j : (B : Set α) => (w : α → K) j) ↔ B ∈ initialBases M ν a :=
  ⟨flockValuation V r, isMatroidValuation_flockValuation hV hM,
    fun a B => bijective_iff_mem_initialBases hV hM a B⟩

end B0178
