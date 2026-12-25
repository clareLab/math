module

public import B0127.Groups.XorGameSolution
public import Mathlib.Data.List.GetD

@[expose] public section

namespace B0127.Groups

open B0060 B0060.Statements HaltingGameValue

variable {m : ℕ} {T : List (ℕ × ℕ × ℕ × Bool)}

theorem getI_mem_of_lt {γ : ℕ} (h : γ < T.length) : T.getI γ ∈ T := by
  rw [List.getI_eq_getElem _ h]
  exact List.getElem_mem h

theorem exists_of_matchAns_eq_false {t : ℕ × ℕ × ℕ × Bool} {y a b : ℕ}
    (h : matchAns t y a b = false) :
    ∃ i : Fin 3, y = ![t.1, t.2.1, t.2.2.1] i ∧ ansBit a i ≠ ansBit b 0 := by
  have hP := of_decide_eq_false h
  by_contra hne
  apply hP
  refine ⟨fun h₁ => ?_, fun h₁ => ?_, fun h₁ => ?_⟩ <;> by_contra h₂
  · exact hne ⟨0, h₁, h₂⟩
  · exact hne ⟨1, h₁, h₂⟩
  · exact hne ⟨2, h₁, h₂⟩

section Realization

variable {𝒜 : Type*} [CStarAlgebra 𝒜] {X : ℕ → 𝒜}

theorem letterProj_of_lt {y b : ℕ} (hb : b < 2) :
    letterProj X y b = halfProj (X y) (ansBit b 0) := by
  interval_cases b <;> rfl

theorem letterProj_of_le {y b : ℕ} (hb : 2 ≤ b) : letterProj X y b = 0 := by
  simp [letterProj, show b ≠ 0 by omega, show b ≠ 1 by omega]

variable (hsa : ∀ n, IsSelfAdjoint (X n)) (hsq : ∀ n, X n * X n = 1)
  (hT : ∀ t ∈ T, CommutingTriple (X t.1) (X t.2.1) (X t.2.2.1) (sgnOf t.2.2.2))
include hsa hsq hT

omit hsa in
theorem gameProj_eq_zero {x a : ℕ} (h : validAns m T x a = false) : gameProj m T X x a = 0 := by
  by_cases h1 : x < m
  · rw [validAns_letter h1] at h
    have h2 : ¬ a < 2 := by simpa using h
    simp [gameProj, h1, letterProj, show a ≠ 0 by omega, show a ≠ 1 by omega]
  · by_cases h2 : x - m < T.length
    · have h' := h
      simp only [validAns, h1, h2, ↓reduceIte] at h'
      simp only [gameProj, h1, h2, ↓reduceIte]
      exact tripleProj_eq_zero hsq (hT _ (getI_mem_of_lt h2)) h'
    · have h3 : a ≠ 0 := by
        simp only [validAns, h1, h2, ↓reduceIte, decide_eq_false_iff_not] at h
        exact h
      simp [gameProj, h1, h2, h3]

omit hsa in
theorem gameProj_mul_eq_zero {x y a b : ℕ} (hc : consistentAns m T x y a b = false) :
    gameProj m T X x a * gameProj m T X y b = 0 := by
  unfold consistentAns at hc
  split_ifs at hc with h1 h2
  · obtain ⟨i, hi, hne⟩ := exists_of_matchAns_eq_false hc
    have e1 : gameProj m T X x a = tripleProj X (T.getI (x - m)) a := by
      simp [gameProj, Nat.not_lt.mpr h1.1, h1.2.1]
    have e2 : gameProj m T X y b = letterProj X y b := by simp [gameProj, h1.2.2]
    rw [e1, e2]
    by_cases hb : b < 2
    · rw [letterProj_of_lt hb]
      exact tripleProj_mul_halfProj hsq (hT _ (getI_mem_of_lt h1.2.1)) i hi hne
    · rw [letterProj_of_le (by omega), mul_zero]
  · obtain ⟨i, hi, hne⟩ := exists_of_matchAns_eq_false hc
    have e1 : gameProj m T X y b = tripleProj X (T.getI (y - m)) b := by
      simp [gameProj, Nat.not_lt.mpr h2.1, h2.2.1]
    have e2 : gameProj m T X x a = letterProj X x a := by simp [gameProj, h2.2.2]
    rw [e1, e2]
    by_cases ha : a < 2
    · rw [letterProj_of_lt ha]
      exact halfProj_mul_tripleProj hsq (hT _ (getI_mem_of_lt h2.2.1)) i hi hne.symm
    · rw [letterProj_of_le (by omega), zero_mul]

theorem isSolution_xorGame :
    IsSolution (gameSystem (xorGame m T).syncGame) (gameAssignment
      fun (x : Fin ((xorGame m T).nX + 1)) (a : Fin ((xorGame m T).nA + 1)) =>
        gameProj m T X x a) := by
  have hM : ∀ (x : Fin ((xorGame m T).nX + 1)) (a : Fin ((xorGame m T).nA + 1)),
      IsStarProjection (gameProj m T X x a) := by
    intro x a
    unfold gameProj letterProj
    split_ifs
    all_goals first
      | exact halfProj_proj (hsa _) (hsq _) _
      | exact IsStarProjection.zero _
      | exact IsStarProjection.one _
      | exact tripleProj_isStarProjection hsa hsq (hT _ (getI_mem_of_lt (by assumption))) _
  have hs : ∀ x : Fin ((xorGame m T).nX + 1),
      ∑ a : Fin ((xorGame m T).nA + 1), gameProj m T X x a = 1 := by
    intro x
    show ∑ a : Fin 8, gameProj m T X x a = 1
    by_cases h1 : (x : ℕ) < m
    · simp only [gameProj, h1, ↓reduceIte]
      rw [Fintype.sum_eq_add ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp) (fun c hc => ?_)]
      · simp [letterProj, halfProj_add]
      · have h0 : (c : ℕ) ≠ 0 := fun h => hc.1 (Fin.ext h)
        have h1' : (c : ℕ) ≠ 1 := fun h => hc.2 (Fin.ext h)
        simp [letterProj, h0, h1']
    · by_cases h2 : (x : ℕ) - m < T.length
      · simp only [gameProj, h1, h2, ↓reduceIte]
        exact sum_tripleProj
      · simp only [gameProj, h1, h2, ↓reduceIte]
        rw [Fintype.sum_eq_single ⟨0, by omega⟩ (fun c hc => ?_)]
        · simp
        · simp [show (c : ℕ) ≠ 0 from fun h => hc (Fin.ext h)]
  refine isSolution_gameSystem hM hs (fun x y a b _ hD => ?_)
  rcases xorGame_D_eq_false hD with ⟨rfl, hab⟩ | hacc
  · exact mul_eq_zero_of_sum_eq_one (hM x) (hs x) hab
  · simp only [accAns, Bool.and_eq_false_iff] at hacc
    rcases hacc with (hx | hy) | hc
    · rw [gameProj_eq_zero hsq hT hx, zero_mul]
    · rw [gameProj_eq_zero hsq hT hy, mul_zero]
    · exact gameProj_mul_eq_zero hsq hT hc

end Realization

theorem exists_tripleOK_of_isSolution {𝒜 : Type*} [CStarAlgebra 𝒜]
    (hm : ∀ t ∈ T, t.1 < m ∧ t.2.1 < m ∧ t.2.2.1 < m)
    {p : Fin ((xorGame m T).nX + 1) × Fin ((xorGame m T).nA + 1) → Bool → 𝒜}
    (hp : IsSolution (gameSystem (xorGame m T).syncGame) p) :
    ∃ X : ℕ → 𝒜, (∀ n, IsSelfAdjoint (X n)) ∧ (∀ n, X n * X n = 1) ∧
      ∀ t ∈ T, CommutingTriple (X t.1) (X t.2.1) (X t.2.2.1) (sgnOf t.2.2.2) := by
  have hproj : ∀ x a, IsStarProjection (p (x, a) true) := fun x a => hp.game_proj (x, a)
  have hsum : ∀ x, ∑ a, p (x, a) true = 1 := hp.game_sum
  have hforb : ∀ (x y : Fin ((xorGame m T).nX + 1)) (a b : Fin ((xorGame m T).nA + 1)),
      accAns m T x y a b = false → p (x, a) true * p (y, b) true = 0 :=
    fun x y a b h => hp.game_forbidden (q := (x, y, a, b))
      (Or.inr ⟨xorGame_mu_pos x y, xorGame_D_of_accAns h⟩)
  have hzero : ∀ (x : Fin ((xorGame m T).nX + 1)) (a : Fin ((xorGame m T).nA + 1)),
      validAns m T x a = false → p (x, a) true = 0 := by
    intro x a h
    have h2 := hforb x x a a (by simp [accAns, h])
    rwa [(hproj x a).isIdempotentElem.eq] at h2
  let a₀ : Fin ((xorGame m T).nA + 1) := ⟨0, Nat.succ_pos _⟩
  let a₁ : Fin ((xorGame m T).nA + 1) := ⟨1, by show 1 < 8; omega⟩
  let lq : (v : ℕ) → v < m → Fin ((xorGame m T).nX + 1) := fun v hv =>
    ⟨v, by show v < m + T.length + 1; omega⟩
  have hl01 : ∀ v (hv : v < m), p (lq v hv, a₀) true + p (lq v hv, a₁) true = 1 := by
    intro v hv
    rw [← hsum (lq v hv), Fintype.sum_eq_add a₀ a₁ (by simp [a₀, a₁]) (fun c hc => ?_)]
    have h0 : (c : ℕ) ≠ 0 := fun h => hc.1 (Fin.ext h)
    have h1 : (c : ℕ) ≠ 1 := fun h => hc.2 (Fin.ext h)
    exact hzero _ _ (by
      show validAns m T v c = false
      rw [validAns_letter hv]
      simp only [decide_eq_false_iff_not, not_lt]
      omega)
  let X : ℕ → 𝒜 := fun n => if hn : n < m then p (lq n hn, a₀) true - p (lq n hn, a₁) true else 1
  have hXsa : ∀ n, IsSelfAdjoint (X n) := by
    intro n
    by_cases hn : n < m
    · simp only [X, hn, ↓reduceDIte]
      exact (hproj _ _).isSelfAdjoint.sub (hproj _ _).isSelfAdjoint
    · simp only [X, hn, ↓reduceDIte]
      exact IsSelfAdjoint.one _
  have hXsq : ∀ n, X n * X n = 1 := by
    intro n
    by_cases hn : n < m
    · simp only [X, hn, ↓reduceDIte]
      exact sub_mul_sub_of_add_eq_one (hproj _ _).isIdempotentElem.eq (hl01 n hn)
    · simp only [X, hn, ↓reduceDIte, one_mul]
  refine ⟨X, hXsa, hXsq, fun t ht => ?_⟩
  obtain ⟨γ, hγ, hγt⟩ := List.getElem_of_mem ht
  have htg : T.getI γ = t := by rw [List.getI_eq_getElem _ hγ]; exact hγt
  subst htg
  let tq : Fin ((xorGame m T).nX + 1) := ⟨m + γ, by show m + γ < m + T.length + 1; omega⟩
  let Q : Fin ((xorGame m T).nA + 1) → 𝒜 := fun α => p (tq, α) true
  have hQ : ∀ α β, α ≠ β → Q α * Q β = 0 := fun α β h =>
    mul_eq_zero_of_sum_eq_one (fun a => hproj tq a) (hsum tq) h
  have hQ2 : ∀ α, Q α * Q α = Q α := fun α => (hproj tq α).isIdempotentElem.eq
  have hrep : ∀ i : Fin 3, X (![(T.getI γ).1, (T.getI γ).2.1, (T.getI γ).2.2.1] i) =
      ∑ α : Fin ((xorGame m T).nA + 1), sgnOf (ansBit α i) * Q α := by
    intro i
    have hu : ![(T.getI γ).1, (T.getI γ).2.1, (T.getI γ).2.2.1] i < m := by
      obtain ⟨h0, h1, h2⟩ := hm _ ht
      fin_cases i
      · exact h0
      · exact h1
      · exact h2
    set u := ![(T.getI γ).1, (T.getI γ).2.1, (T.getI γ).2.2.1] i with hui
    have hQP : ∀ α c : Fin ((xorGame m T).nA + 1), ansBit α i ≠ ansBit c 0 →
        Q α * p (lq u hu, c) true = 0 := by
      intro α c hne
      have hacc : accAns m T (m + γ) u α c = false := by
        simp only [accAns, consistentAns_triple hγ hu, matchAns_eq_false _ i hui hne,
          Bool.and_false]
      exact hforb tq (lq u hu) α c hacc
    have hX : X u = p (lq u hu, a₀) true - p (lq u hu, a₁) true := by simp only [X, hu, ↓reduceDIte]
    rw [hX]
    calc p (lq u hu, a₀) true - p (lq u hu, a₁) true
        = (∑ α, Q α) * (p (lq u hu, a₀) true - p (lq u hu, a₁) true) := by
          rw [show (∑ α, Q α) = 1 from hsum tq, one_mul]
      _ = ∑ α, Q α * (p (lq u hu, a₀) true - p (lq u hu, a₁) true) := Finset.sum_mul _ _ _
      _ = ∑ α : Fin ((xorGame m T).nA + 1), sgnOf (ansBit α i) * Q α :=
          Finset.sum_congr rfl fun α _ => by
            have hsplit : Q α * p (lq u hu, a₀) true + Q α * p (lq u hu, a₁) true = Q α := by
              rw [← mul_add, hl01 u hu, mul_one]
            cases hb : ansBit α i
            · have h1 : Q α * p (lq u hu, a₁) true = 0 := hQP α a₁ (by
                rw [hb]; exact fun h => Bool.false_ne_true (h.trans ansBit_one_zero))
              rw [h1, add_zero] at hsplit
              simp only [mul_sub, h1, sub_zero, hsplit, sgnOf, Bool.false_eq_true, ↓reduceIte,
                one_mul]
            · have h0 : Q α * p (lq u hu, a₀) true = 0 := hQP α a₀ (by
                rw [hb]; exact fun h => Bool.false_ne_true (ansBit_zero_zero.symm.trans h.symm))
              rw [h0, zero_add] at hsplit
              simp only [mul_sub, h0, zero_sub, hsplit, sgnOf, ↓reduceIte, neg_one_mul]
  have e0 : X (T.getI γ).1 =
      ∑ α : Fin ((xorGame m T).nA + 1), sgnOf (ansBit α 0) * Q α := hrep 0
  have e1 : X (T.getI γ).2.1 =
      ∑ α : Fin ((xorGame m T).nA + 1), sgnOf (ansBit α 1) * Q α := hrep 1
  have e2 : X (T.getI γ).2.2.1 =
      ∑ α : Fin ((xorGame m T).nA + 1), sgnOf (ansBit α 2) * Q α := hrep 2
  have hmul := sum_sgnOf_mul_sum Q hQ hQ2
  have hval : ∀ α : Fin ((xorGame m T).nA + 1),
      decide ((ansBit α 0 ^^ ansBit α 1 ^^ ansBit α 2) = (T.getI γ).2.2.2) = false →
      Q α = 0 := fun α h => hzero tq α (by
        rw [show (tq : ℕ) = m + γ from rfl, validAns_triple hγ]; exact h)
  refine ⟨?_, ?_, ?_, ?_⟩
  · show Commute _ _
    rw [e0, e1]
    show _ * _ = _ * _
    rw [hmul, hmul]
    simp only [Bool.xor_comm]
  · show Commute _ _
    rw [e0, e2]
    show _ * _ = _ * _
    rw [hmul, hmul]
    simp only [Bool.xor_comm]
  · show Commute _ _
    rw [e1, e2]
    show _ * _ = _ * _
    rw [hmul, hmul]
    simp only [Bool.xor_comm]
  · rw [e0, e1, e2, hmul, hmul]
    calc ∑ α : Fin ((xorGame m T).nA + 1), sgnOf ((ansBit α 0 ^^ ansBit α 1) ^^ ansBit α 2) * Q α
        = ∑ α : Fin ((xorGame m T).nA + 1), sgnOf (T.getI γ).2.2.2 * Q α :=
          Finset.sum_congr rfl fun α _ => by
            by_cases hv : ((ansBit α 0 ^^ ansBit α 1) ^^ ansBit α 2) = (T.getI γ).2.2.2
            · rw [hv]
            · rw [hval α (decide_eq_false hv), mul_zero, mul_zero]
      _ = sgnOf (T.getI γ).2.2.2 := by rw [← Finset.mul_sum, hsum tq, mul_one]

end B0127.Groups
