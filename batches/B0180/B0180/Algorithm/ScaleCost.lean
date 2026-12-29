module

public import B0180.Algorithm.Record
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

open B0041 B0041.Statements

namespace B0180.Ram

open Finset B0041.Statements

variable {d n Q base K : ℕ}

theorem Triple.loop_budget {e : Term} {k N : ℕ} {I : ℕ → State → Prop} {P : State → Prop}
    {b : Command} {T : ℕ → ℕ} (he : ∀ σ, P σ → (e.val Q base σ).toNat = N)
    (h0 : ∀ σ, P σ → I 0 σ)
    (hb : ∀ i < N, Triple Q base b (fun σ => ∃ τ, I i τ ∧ σ = τ.write 1 k i)
      (I (i + 1)) (T i)) :
    Triple Q base (.loop k e b) P (I N)
      (e.toExpression.length + 32 + N * 47 + ∑ i ∈ range N, T i) := by
  intro σ hσ
  rw [Command.exec_loop, Command.cost_loop, he σ hσ]
  have key : ∀ m i τ, i + m = N → I i τ →
      I N (loopRun (b.exec Q base) k m i τ) ∧
        loopCost (b.exec Q base) (b.cost Q base) k m i τ + ∑ j ∈ range i, T j ≤
          m * 47 + ∑ j ∈ range N, T j := by
    intro m
    induction m with
    | zero =>
      intro i τ hm h
      rw [show i = N by omega] at h ⊢
      exact ⟨h, by simp [loopCost]⟩
    | succ m ih =>
      intro i τ hm h
      obtain ⟨h1, h2⟩ := hb i (by omega) _ ⟨τ, h, rfl⟩
      obtain ⟨h3, h4⟩ := ih (i + 1) _ (by omega) h1
      rw [sum_range_succ] at h4
      refine ⟨h3, ?_⟩
      rw [loopCost, Nat.succ_mul]
      omega
  obtain ⟨h1, h2⟩ := key N 0 σ (by omega) (h0 σ hσ)
  rw [sum_range_zero] at h2
  exact ⟨h1, by omega⟩

variable {s : Fin d → Equiv.Perm (Fin n)}

theorem scaleIndex_le_card (s : Fin d → Equiv.Perm (Fin n)) : scaleIndex s ≤ n := by
  rw [scaleIndex_eq]
  exact Nat.findGreatest_le _

theorem scale_pow_le (h : ¬PairwiseCommuting s) (j : ℕ) :
    scl (scaleIndex s) j ^ d ≤ n := by
  have hp : 1 ≤ (univ.filter (IsDefect s)).card := by
    by_contra hn
    have hc : (univ.filter (IsDefect s)).card = 0 := by omega
    have he := defectCount_le_card_defect s
    rw [hc, zero_mul] at he
    exact h (pairwiseCommuting_of_defect_zero s (Nat.eq_zero_of_le_zero he))
  have hs : ScaleProp s (scaleIndex s) := by rw [scaleIndex_eq]; exact scaleProp_greatest _
  refine (Nat.pow_le_pow_left (scl_anti (scaleIndex s) (Nat.zero_le j)) d).trans ?_
  rw [scl, Nat.sub_zero, ← pow_mul]
  exact (Nat.le_mul_of_pos_right _ hp).trans hs

variable [NeZero d]

theorem scale_le_card (h : ¬PairwiseCommuting s) (j : ℕ) : scl (scaleIndex s) j ≤ n := by
  have h1 := Nat.pow_le_pow_right (one_le_scl (scaleIndex s) j) (NeZero.pos d)
  rw [pow_one] at h1
  exact h1.trans (scale_pow_le h j)

theorem sum_cent_le (s : Fin d → Equiv.Perm (Fin n)) (K : ℕ) :
    ∑ j ∈ range (K + 1), (cent s K j).card ≤ n := by
  have hi : Set.InjOn Prod.snd (↑(CS s K) : Set (ℕ × Fin n)) := by
    rintro ⟨j, x⟩ hx ⟨k, y⟩ hy (he : x = y)
    subst y
    have e : j = k := cent_unique (mem_CS.1 hx).2 (mem_CS.1 hy).2
    rw [e]
  have hc : (CS s K).card ≤ n := by
    rw [← card_image_of_injOn hi]
    simpa using card_le_univ ((CS s K).image Prod.snd)
  have he := sum_CS (s := s) K (fun _ => 1)
  simp only [sum_const, smul_eq_mul, mul_one] at he
  exact he.ge.trans hc

theorem sum_scales_le (h : ¬PairwiseCommuting s) :
    ∑ j ∈ range (scaleIndex s + 1), scl (scaleIndex s) j ≤ 2 * n := by
  let k := scaleIndex s
  have hg := sum_Ico_scl_le (d := 2) (by decide) k
  simp only [show 2 - 1 = (1 : ℕ) by decide, pow_one, mul_one] at hg
  have h0 := scale_le_card h 0
  rw [scl, Nat.sub_zero] at h0
  rw [← sum_range_add_sum_Ico _ (show 1 ≤ k + 1 by omega), sum_range_one]
  rw [scl, Nat.sub_zero]
  unfold k at *
  omega

noncomputable def scaleBudget (s : Fin d → Equiv.Perm (Fin n)) (K T U j : ℕ) :=
  (T * (1 + scl K j) + U * (cent s K j).card) * (n + 1) ^ 2

theorem sum_scaleBudget_le (h : ¬PairwiseCommuting s) (T U : ℕ) :
    ∑ j ∈ range (scaleIndex s + 1), scaleBudget s (scaleIndex s) T U j ≤
      (3 * T + U) * (n + 1) ^ 3 := by
  have hc := sum_cent_le s (scaleIndex s)
  have hs := sum_scales_le h
  have hk := scaleIndex_le_card s
  unfold scaleBudget
  rw [← sum_mul, sum_add_distrib, ← mul_sum, ← mul_sum, sum_add_distrib, sum_const,
    card_range, smul_eq_mul, mul_one, pow_succ _ 2]
  have h1 := Nat.mul_le_mul_left T (show scaleIndex s + 1 +
      ∑ j ∈ range (scaleIndex s + 1), scl (scaleIndex s) j ≤ 3 * (n + 1) by omega)
  have h2 := Nat.mul_le_mul_left U (hc.trans (show n ≤ n + 1 by omega))
  exact (Nat.mul_le_mul_right _ (Nat.add_le_add h1 h2)).trans (le_of_eq (by ring))

end B0180.Ram
