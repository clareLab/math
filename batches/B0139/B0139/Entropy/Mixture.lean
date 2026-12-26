module

public import B0139.Entropy.Basic

@[expose] public section

namespace B0139

open Finset Real

variable {Ω α β γ : Type*} [Fintype Ω] [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  [Fintype γ] [DecidableEq γ] {P : Ω → ℝ}

omit [Fintype α] [Fintype β] in
theorem sum_law_pair_snd (P : Ω → ℝ) (c : Ω → α) (x : Ω → β) (y : Ω → γ) (t : α) (u : β) :
    ∑ v, law P (fun ω => (c ω, (x ω, y ω))) (t, (u, v)) = law P (fun ω => (c ω, x ω)) (t, u) := by
  unfold law
  rw [← sum_fiberwise (univ.filter fun ω => (c ω, x ω) = (t, u)) y P]
  refine sum_congr rfl fun v _ => ?_
  congr 1
  ext ω
  simp only [mem_filter, mem_univ, true_and, Prod.mk.injEq]
  tauto

omit [Fintype α] [Fintype γ] in
theorem sum_law_pair_fst (P : Ω → ℝ) (c : Ω → α) (x : Ω → β) (y : Ω → γ) (t : α) (v : γ) :
    ∑ u, law P (fun ω => (c ω, (x ω, y ω))) (t, (u, v)) = law P (fun ω => (c ω, y ω)) (t, v) := by
  unfold law
  rw [← sum_fiberwise (univ.filter fun ω => (c ω, y ω) = (t, v)) x P]
  refine sum_congr rfl fun u _ => ?_
  congr 1
  ext ω
  simp only [mem_filter, mem_univ, true_and, Prod.mk.injEq]
  tauto

theorem mixture_le (hP : IsLaw P) (a : Ω → α) (b : Ω → β) (G : α → β → ℝ)
    (hG0 : ∀ x y, 0 ≤ G x y) (hpos : ∀ ω, 0 < P ω → 0 < G (a ω) (b ω)) :
    ∑ ω, P ω * -log (∑ x, law P a x * G x (b ω)) ≤
      entropyNats P a + entropyNats P b - entropyNats P (fun ω => (a ω, b ω)) +
        ∑ ω, P ω * -log (G (a ω) (b ω)) := by
  set Q : β → ℝ := fun y => ∑ x, law P a x * G x y
  have hQ0 : ∀ y, 0 ≤ Q y := fun y => sum_nonneg fun x _ =>
    mul_nonneg (law_nonneg hP.1 a x) (hG0 x y)
  have hQpos : ∀ ω, 0 < P ω → 0 < Q (b ω) := fun ω h0 =>
    lt_of_lt_of_le (mul_pos (law_pos hP.1 a h0) (hpos ω h0))
      (single_le_sum (f := fun x => law P a x * G x (b ω))
        (fun x _ => mul_nonneg (law_nonneg hP.1 a x) (hG0 x (b ω))) (mem_univ (a ω)))
  set qq : α × β → ℝ := fun z => law P a z.1 * law P b z.2 * G z.1 z.2 / Q z.2
  have hq0 : ∀ z, 0 ≤ qq z := fun z => div_nonneg (mul_nonneg (mul_nonneg
    (law_nonneg hP.1 a _) (law_nonneg hP.1 b _)) (hG0 _ _)) (hQ0 _)
  have hq1 : ∑ z, qq z ≤ 1 := by
    rw [Fintype.sum_prod_type, sum_comm]
    calc ∑ y, ∑ x, qq (x, y) = ∑ y, law P b y * (Q y / Q y) := by
          refine sum_congr rfl fun y _ => ?_
          change ∑ x, law P a x * law P b y * G x y / Q y = _
          rw [← sum_div, mul_div_assoc']
          congr 1
          rw [mul_sum]
          exact sum_congr rfl fun x _ => by ring
      _ ≤ ∑ y, law P b y := sum_le_sum fun y _ => by
          rcases (hQ0 y).eq_or_lt with h | h
          · rw [← h]
            simp [law_nonneg hP.1 b y]
          · rw [div_self h.ne', mul_one]
      _ = 1 := by rw [sum_law, hP.2]
  have hqpos : ∀ ω, 0 < P ω → 0 < qq (a ω, b ω) := fun ω h0 =>
    div_pos (mul_pos (mul_pos (law_pos hP.1 a h0) (law_pos hP.1 b h0)) (hpos ω h0))
      (hQpos ω h0)
  have hG := entropyNats_le_gibbs hP (fun ω => (a ω, b ω)) qq hq0 hq1 hqpos
  have hR : ∑ ω, P ω * -log (qq (a ω, b ω)) = entropyNats P a + entropyNats P b +
      ∑ ω, P ω * -log (G (a ω) (b ω)) - ∑ ω, P ω * -log (Q (b ω)) := by
    rw [entropyNats_eq_sum P a, entropyNats_eq_sum P b, ← sum_add_distrib, ← sum_add_distrib,
      ← sum_sub_distrib]
    refine sum_congr rfl fun ω _ => ?_
    rcases (hP.1 ω).eq_or_lt with h0 | h0
    · rw [← h0]
      ring
    · have a1 := law_pos hP.1 a h0
      have a2 := law_pos hP.1 b h0
      have a3 := hpos ω h0
      have a4 := hQpos ω h0
      change P ω * -log (law P a (a ω) * law P b (b ω) * G (a ω) (b ω) / Q (b ω)) = _
      rw [log_div (mul_pos (mul_pos a1 a2) a3).ne' a4.ne', log_mul (mul_pos a1 a2).ne' a3.ne',
        log_mul a1.ne' a2.ne']
      ring
  change ∑ ω, P ω * -log (Q (b ω)) ≤ _
  linarith

end B0139
