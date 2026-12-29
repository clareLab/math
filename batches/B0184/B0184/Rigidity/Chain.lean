module

public import B0184.Rigidity.Decoding

@[expose] public section

noncomputable section

namespace B0184

open Finset Real Classical

section Shannon

variable {Ω α β : Type} [Fintype Ω] [Fintype α] [Fintype β] {μ : Ω → ℝ}

theorem condEntropy_le_two_records (hμ : IsLaw μ) (L : Ω → α) (W : Ω → β) (C D : Ω → ℕ) :
    condEntropy μ L W ≤ condEntropy μ L (fun ω => (C ω, W ω)) +
      condEntropy μ L (fun ω => (D ω, W ω)) + condMutualInfo μ C D W := by
  let v : Fin 4 → Ω → ℕ := ![fun ω => code (L ω), fun ω => code (W ω), C, D]
  have d0 : Determines v {0} L := determines_code fun _ => rfl
  have d1 : Determines v {1} W := determines_code fun _ => rfl
  have d2 : Determines v {2} C := determines_eq fun _ => rfl
  have d3 : Determines v {3} D := determines_eq fun _ => rfl
  have h01 := entropy_sets hμ.1 (determines_congr (determines_pair d0 d1) (by decide :
    ({0} : Finset (Fin 4)) ∪ {1} = {0, 1}))
  have h012 := entropy_sets hμ.1 (determines_congr (determines_pair d0 (determines_pair d2 d1))
    (by decide : ({0} : Finset (Fin 4)) ∪ ({2} ∪ {1}) = {0, 1, 2}))
  have h013 := entropy_sets hμ.1 (determines_congr (determines_pair d0 (determines_pair d3 d1))
    (by decide : ({0} : Finset (Fin 4)) ∪ ({3} ∪ {1}) = {0, 1, 3}))
  have h12 := entropy_sets hμ.1 (determines_congr (determines_pair d2 d1)
    (by decide : ({2} : Finset (Fin 4)) ∪ {1} = {1, 2}))
  have h13 := entropy_sets hμ.1 (determines_congr (determines_pair d3 d1)
    (by decide : ({3} : Finset (Fin 4)) ∪ {1} = {1, 3}))
  have h1 := entropy_sets hμ.1 d1
  have hn := cmi_sets_nonneg hμ v {2} {3} {0, 1} {0, 1, 2} {0, 1, 3} {0, 1, 2, 3}
  have hm := setEntropy_mono hμ.1 v (s := {1, 2, 3}) (t := {0, 1, 2, 3}) (by decide)
  unfold condEntropy
  rw [cmi_sets hμ.1 d2 d3 d1 {1, 2} {1, 3} {1, 2, 3}, h01, h012, h013, h12, h13, h1]
  linarith

theorem mutualInfo_le_records (hμ : IsLaw μ) (W : Ω → α) (Z : Ω → β) (C D : Ω → ℕ) :
    mutualInfo μ W Z ≤ mutualInfo μ W C + mutualInfo μ W D + condMutualInfo μ C D W +
      condMutualInfo μ W Z (fun ω => (C ω, D ω)) := by
  let v : Fin 4 → Ω → ℕ := ![fun ω => code (W ω), fun ω => code (Z ω), C, D]
  have d0 : Determines v {0} W := determines_code fun _ => rfl
  have d1 : Determines v {1} Z := determines_code fun _ => rfl
  have d2 : Determines v {2} C := determines_eq fun _ => rfl
  have d3 : Determines v {3} D := determines_eq fun _ => rfl
  have d23 : Determines v {2, 3} (fun ω => (C ω, D ω)) :=
    determines_congr (determines_pair d2 d3) (by decide)
  have n1 := cmi_sets_nonneg hμ v {2} {3} ∅ {2} {3} {2, 3}
  have n2 := cmi_sets_nonneg hμ v {0} {2, 3} {1} {0, 1} {1, 2, 3} {0, 1, 2, 3}
  rw [mi_sets hμ.1 d0 d1 {0, 1}, mi_sets hμ.1 d0 d2 {0, 2}, mi_sets hμ.1 d0 d3 {0, 3},
    cmi_sets hμ.1 d2 d3 d0 {0, 2} {0, 3} {0, 2, 3},
    cmi_sets hμ.1 d0 d1 d23 {0, 2, 3} {1, 2, 3} {0, 1, 2, 3}]
  have e0 : setEntropy μ v ∅ = 0 := by
    have := entropy_sets hμ.1 (f := fun _ : Ω => ()) (v := v) (s := ∅) fun _ _ => by simp
    rw [← this, entropy_const hμ]
  rw [e0] at n1
  linarith

end Shannon

section Coordinates

variable {Ω γ V : Type} [Fintype Ω] [Fintype V] {μ : Ω → ℝ} {m : ℕ}

def subvector (S : Finset (Fin (m + 1))) (w : Fin (m + 1) → V) : Fin (m + 1) → Option V :=
  fun j => if j ∈ S then some (w j) else none

omit [Fintype V] in
theorem condEntropy_coords (hμ : IsLaw μ) (W : Ω → Fin (m + 1) → V) (C : Ω → γ) :
    ∑ i, condEntropy μ (fun ω => W ω i) (fun ω => (C ω, rest i (W ω))) ≤ condEntropy μ W C := by
  have key : ∀ S : Finset (Fin (m + 1)),
      ∑ i ∈ S, condEntropy μ (fun ω => W ω i) (fun ω => (C ω, rest i (W ω))) ≤
        condEntropy μ (fun ω => subvector S (W ω)) C := by
    intro S
    induction S using Finset.induction_on with
    | empty => simpa using condEntropy_nonneg hμ (fun ω => subvector ∅ (W ω)) C
    | insert j S hj ih =>
      rw [sum_insert hj]
      have e : condEntropy μ (fun ω => subvector (insert j S) (W ω)) C =
          condEntropy μ (fun ω => (subvector S (W ω), W ω j)) C := by
        unfold condEntropy
        congr 1
        refine entropy_congr hμ.1 fun ω ω' _ _ => ?_
        simp only [Prod.mk.injEq, subvector, funext_iff, mem_insert]
        constructor
        · rintro ⟨h1, h2⟩
          refine ⟨⟨fun k => ?_, by simpa using h1 j⟩, h2⟩
          by_cases hk : k ∈ S
          · have := h1 k
            simp only [hk, or_true, ↓reduceIte, Option.some.injEq] at this
            simp [hk, this]
          · simp [hk]
        · rintro ⟨⟨h1, h2⟩, h3⟩
          refine ⟨fun k => ?_, h3⟩
          by_cases hk : k = j
          · subst hk
            simp [h2]
          · have := h1 k
            by_cases hs : k ∈ S
            · simp only [hs, ↓reduceIte, Option.some.injEq] at this
              simp [hs, this]
            · simp [hk, hs]
      rw [e, condEntropy_chain hμ]
      have hr : IsFnOf μ (fun ω => (subvector S (W ω), C ω)) (fun ω => (C ω, rest j (W ω))) := by
        intro ω ω' _ _ eq
        simp only [Prod.mk.injEq] at eq ⊢
        refine ⟨funext fun k => ?_, eq.1⟩
        unfold subvector
        by_cases hk : k ∈ S
        · have hkj : k ≠ j := fun h => hj (h ▸ hk)
          simp only [hk, ↓reduceIte]
          exact congrArg some (congrFun eq.2 ⟨k, hkj⟩)
        · simp [hk]
      have := condEntropy_mono hμ (fun ω => W ω j) hr
      linarith
  have h := key univ
  have e : condEntropy μ (fun ω => subvector univ (W ω)) C = condEntropy μ W C := by
    unfold condEntropy
    congr 1
    · exact entropy_congr hμ.1 fun ω ω' _ _ => by simp [subvector, funext_iff]
  rw [e] at h
  exact h

omit [Fintype V] in
theorem mutualInfo_coords (hμ : IsLaw μ) (W : Ω → Fin (m + 1) → V) (C : Ω → γ)
    (hW : entropy μ W = ∑ i, entropy μ (fun ω => W ω i)) :
    mutualInfo μ W C ≤ ∑ i, mutualInfo μ (fun ω => W ω i) (fun ω => (C ω, rest i (W ω))) := by
  have h := condEntropy_coords hμ W C
  have e : ∀ {β δ : Type} (f : Ω → β) (g : Ω → δ),
      mutualInfo μ f g = entropy μ f - condEntropy μ f g := fun f g => by
    unfold mutualInfo condEntropy
    ring
  rw [e, hW]
  simp only [e]
  rw [sum_sub_distrib]
  linarith

end Coordinates

section Label

variable {Ω γ V : Type} [Fintype Ω] [Fintype V] {ν : Ω → ℝ}

theorem mutualInfo_le_of_target (hν : IsLaw ν) (W : Ω → V) (U : Ω → γ) (q : V → ℝ) :
    mutualInfo ν W U ≤ entropyModulus (Fintype.card V)
      (∑ ω, ν ω * ∑ w, |posterior ν W U ω w - q w|) := by
  have hl := isLaw_law hν W
  have ht : ∀ ω, tv (posterior ν W U ω) (law ν W) ≤ tv (posterior ν W U ω) q + tv q (law ν W) :=
    fun ω => by
      unfold tv
      rw [← add_div, ← sum_add_distrib]
      exact div_le_div_of_nonneg_right (sum_le_sum fun w _ => abs_sub_le _ _ _) zero_le_two
  have hc : tv q (law ν W) ≤ ∑ ω, ν ω * tv q (posterior ν W U ω) := by
    have h1 : ∀ w, q w - law ν W w = ∑ ω, ν ω * (q w - posterior ν W U ω w) := by
      intro w
      rw [← posterior_expectation hν W U w]
      simp only [mul_sub, sum_sub_distrib, ← sum_mul, hν.2, one_mul]
    have key : ∑ w, |q w - law ν W w| ≤ ∑ ω, ν ω * ∑ w, |q w - posterior ν W U ω w| := by
      calc ∑ w, |q w - law ν W w| = ∑ w, |∑ ω, ν ω * (q w - posterior ν W U ω w)| :=
            sum_congr rfl fun w _ => by rw [h1 w]
        _ ≤ ∑ w, ∑ ω, ν ω * |q w - posterior ν W U ω w| :=
            sum_le_sum fun w _ => (abs_sum_le_sum_abs _ _).trans (le_of_eq
              (sum_congr rfl fun ω _ => by rw [abs_mul, abs_of_nonneg (hν.1 ω)]))
        _ = ∑ ω, ν ω * ∑ w, |q w - posterior ν W U ω w| := by
            rw [sum_comm]
            simp only [mul_sum]
    unfold tv
    rw [show ∑ ω, ν ω * ((∑ w, |q w - posterior ν W U ω w|) / 2) =
        (∑ ω, ν ω * ∑ w, |q w - posterior ν W U ω w|) / 2 by
      rw [sum_div]
      exact sum_congr rfl fun ω _ => by ring]
    exact div_le_div_of_nonneg_right key zero_le_two
  have hδ : ∑ ω, ν ω * tv (posterior ν W U ω) (law ν W) ≤
      ∑ ω, ν ω * ∑ w, |posterior ν W U ω w - q w| := by
    have h2 : ∑ ω, ν ω * tv (posterior ν W U ω) (law ν W) ≤
        ∑ ω, ν ω * tv (posterior ν W U ω) q + tv q (law ν W) := by
      calc _ ≤ ∑ ω, ν ω * (tv (posterior ν W U ω) q + tv q (law ν W)) :=
            sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (ht ω) (hν.1 ω)
        _ = _ := by simp only [mul_add, sum_add_distrib, ← sum_mul, hν.2, one_mul]
    have h3 : tv q (law ν W) ≤ ∑ ω, ν ω * tv (posterior ν W U ω) q :=
      hc.trans (le_of_eq (sum_congr rfl fun ω _ => by rw [tv_comm]))
    have h4 : ∑ ω, ν ω * ∑ w, |posterior ν W U ω w - q w| =
        2 * ∑ ω, ν ω * tv (posterior ν W U ω) q := by
      rw [mul_sum]
      exact sum_congr rfl fun ω _ => by rw [two_tv]; ring
    linarith
  have hmean := condEntropy_mean hν W U
  have he : entropy ν W = entropy (law ν W) id := (Alphabet.H_law ν W).trans (Alphabet.H_id _)
  have hstep : entropy ν W - condEntropy ν W U ≤
      ∑ ω, ν ω * entropyModulus (Fintype.card V) (tv (posterior ν W U ω) (law ν W)) := by
    rw [hmean, he, show entropy (law ν W) id = ∑ ω, ν ω * entropy (law ν W) id by
      rw [← sum_mul, hν.2, one_mul], ← sum_sub_distrib]
    refine sum_le_sum fun ω _ => ?_
    rcases (hν.1 ω).eq_or_lt with h0 | h0
    · rw [← h0]
      simp
    rw [← mul_sub]
    refine mul_le_mul_of_nonneg_left ?_ h0.le
    have := entropy_transport (posterior_law hν W U h0) hl le_rfl le_rfl
    linarith
  have havg := entropyModulus_average hν (Fintype.card V)
    (x := fun ω => tv (posterior ν W U ω) (law ν W)) (fun ω => tv_nonneg _ _) hδ
  have e2 : mutualInfo ν W U = entropy ν W - condEntropy ν W U := by
    unfold mutualInfo condEntropy
    ring
  rw [e2]
  linarith

end Label

end B0184
