module

public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Pi

@[expose] public section

namespace B0139

open Finset Real

variable {Ω β γ δ : Type*} [Fintype Ω]

def law (P : Ω → ℝ) [DecidableEq β] (f : Ω → β) (y : β) : ℝ :=
  ∑ ω ∈ univ.filter (fun ω => f ω = y), P ω

noncomputable def entropyNats (P : Ω → ℝ) [Fintype β] [DecidableEq β] (f : Ω → β) : ℝ :=
  ∑ y, negMulLog (law P f y)

def IsLaw (P : Ω → ℝ) : Prop := (∀ ω, 0 ≤ P ω) ∧ ∑ ω, P ω = 1

section Law

variable {P : Ω → ℝ} [DecidableEq β]

theorem sum_law [Fintype β] (P : Ω → ℝ) (f : Ω → β) : ∑ y, law P f y = ∑ ω, P ω :=
  sum_fiberwise univ f P

theorem law_nonneg (hP : ∀ ω, 0 ≤ P ω) (f : Ω → β) (y : β) : 0 ≤ law P f y :=
  sum_nonneg fun ω _ => hP ω

theorem le_law (hP : ∀ ω, 0 ≤ P ω) (f : Ω → β) (ω : Ω) : P ω ≤ law P f (f ω) :=
  single_le_sum (f := P) (fun ω _ => hP ω) (mem_filter.mpr ⟨mem_univ ω, rfl⟩)

theorem law_le_one (hP : IsLaw P) (f : Ω → β) (y : β) : law P f y ≤ 1 := by
  rw [← hP.2]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun ω _ _ => hP.1 ω

theorem law_pos (hP : ∀ ω, 0 ≤ P ω) (f : Ω → β) {ω : Ω} (h : 0 < P ω) : 0 < law P f (f ω) :=
  lt_of_lt_of_le h (le_law hP f ω)

theorem law_le_law [DecidableEq γ] (hP : ∀ ω, 0 ≤ P ω) {f : Ω → β} {g : Ω → γ}
    (h : ∀ ω ω', g ω = g ω' → f ω = f ω') (ω : Ω) : law P g (g ω) ≤ law P f (f ω) := by
  refine sum_le_sum_of_subset_of_nonneg ?_ fun ω _ _ => hP ω
  intro ω' hω'
  simp only [mem_filter, mem_univ, true_and] at hω' ⊢
  exact h ω' ω hω'

theorem law_eq_law [DecidableEq γ] {f : Ω → β} {g : Ω → γ}
    (h : ∀ ω ω', f ω = f ω' ↔ g ω = g ω') (ω : Ω) : law P g (g ω) = law P f (f ω) := by
  unfold law
  congr 1
  ext ω'
  simp only [mem_filter, mem_univ, true_and]
  exact (h ω' ω).symm

theorem sum_law_fst [Fintype β] [DecidableEq γ] (P : Ω → ℝ) (f : Ω → β) (g : Ω → γ) (c : γ) :
    ∑ a, law P (fun ω => (f ω, g ω)) (a, c) = law P g c := by
  unfold law
  rw [← sum_fiberwise (univ.filter fun ω => g ω = c) f P]
  refine sum_congr rfl fun a _ => ?_
  congr 1
  ext ω
  simp only [mem_filter, mem_univ, true_and, Prod.mk.injEq]
  tauto

theorem sum_law_snd [Fintype γ] [DecidableEq γ] (P : Ω → ℝ) (f : Ω → β) (g : Ω → γ) (a : β) :
    ∑ c, law P (fun ω => (f ω, g ω)) (a, c) = law P f a := by
  unfold law
  rw [← sum_fiberwise (univ.filter fun ω => f ω = a) g P]
  refine sum_congr rfl fun c _ => ?_
  congr 1
  ext ω
  simp only [mem_filter, mem_univ, true_and, Prod.mk.injEq]

end Law

section Entropy

variable {P : Ω → ℝ} [Fintype β] [DecidableEq β]

theorem entropyNats_eq_sum (P : Ω → ℝ) (f : Ω → β) :
    entropyNats P f = ∑ ω, P ω * -log (law P f (f ω)) := by
  unfold entropyNats
  rw [← sum_fiberwise univ f (fun ω => P ω * -log (law P f (f ω)))]
  refine sum_congr rfl fun y _ => ?_
  have h : ∀ ω ∈ univ.filter (fun ω => f ω = y),
      P ω * -log (law P f (f ω)) = P ω * -log (law P f y) := by
    intro ω hω
    rw [(mem_filter.mp hω).2]
  rw [sum_congr rfl h, ← sum_mul, negMulLog]
  unfold law
  ring

theorem entropyNats_nonneg (hP : IsLaw P) (f : Ω → β) : 0 ≤ entropyNats P f :=
  sum_nonneg fun y _ => negMulLog_nonneg (law_nonneg hP.1 f y) (law_le_one hP f y)

theorem entropyNats_le_of_determines [Fintype γ] [DecidableEq γ] (hP : ∀ ω, 0 ≤ P ω)
    {f : Ω → β} {g : Ω → γ} (h : ∀ ω ω', g ω = g ω' → f ω = f ω') :
    entropyNats P f ≤ entropyNats P g := by
  rw [entropyNats_eq_sum, entropyNats_eq_sum]
  refine sum_le_sum fun ω _ => ?_
  rcases (hP ω).eq_or_lt with h0 | h0
  · rw [← h0, zero_mul, zero_mul]
  · refine mul_le_mul_of_nonneg_left ?_ h0.le
    exact neg_le_neg (log_le_log (law_pos hP g h0) (law_le_law hP h ω))

theorem entropyNats_congr [Fintype γ] [DecidableEq γ] (P : Ω → ℝ) {f : Ω → β} {g : Ω → γ}
    (h : ∀ ω ω', f ω = f ω' ↔ g ω = g ω') : entropyNats P f = entropyNats P g := by
  rw [entropyNats_eq_sum, entropyNats_eq_sum]
  exact sum_congr rfl fun ω _ => by rw [law_eq_law h ω]

theorem entropyNats_const (hP : IsLaw P) (b : β) : entropyNats P (fun _ : Ω => b) = 0 := by
  rw [entropyNats_eq_sum]
  have h : law P (fun _ : Ω => b) b = 1 := by
    unfold law
    rw [filter_true_of_mem fun _ _ => rfl]
    exact hP.2
  simp [h]

theorem entropyNats_le_gibbs (hP : IsLaw P) (f : Ω → β) (q : β → ℝ) (hq0 : ∀ y, 0 ≤ q y)
    (hq1 : ∑ y, q y ≤ 1) (hpos : ∀ ω, 0 < P ω → 0 < q (f ω)) :
    entropyNats P f ≤ ∑ ω, P ω * -log (q (f ω)) := by
  rw [entropyNats_eq_sum]
  have h1 : ∀ ω, P ω * -log (law P f (f ω)) - P ω * -log (q (f ω)) ≤
      P ω * (q (f ω) / law P f (f ω)) - P ω := by
    intro ω
    rcases (hP.1 ω).eq_or_lt with h0 | h0
    · rw [← h0]
      ring_nf
      rfl
    · have hl := law_pos hP.1 f h0
      have hq := hpos ω h0
      have h2 : log (q (f ω)) - log (law P f (f ω)) ≤ q (f ω) / law P f (f ω) - 1 := by
        rw [← log_div hq.ne' hl.ne']
        exact log_le_sub_one_of_pos (div_pos hq hl)
      nlinarith
  have h3 : ∑ ω, P ω * (q (f ω) / law P f (f ω)) ≤ ∑ y, q y := by
    rw [← sum_fiberwise univ f (fun ω => P ω * (q (f ω) / law P f (f ω)))]
    refine sum_le_sum fun y _ => ?_
    have h4 : ∀ ω ∈ univ.filter (fun ω => f ω = y),
        P ω * (q (f ω) / law P f (f ω)) = P ω * (q y / law P f y) := by
      intro ω hω
      rw [(mem_filter.mp hω).2]
    rw [sum_congr rfl h4, ← sum_mul]
    change law P f y * (q y / law P f y) ≤ q y
    rcases (law_nonneg hP.1 f y).eq_or_lt with h5 | h5
    · rw [← h5, zero_mul]
      exact hq0 y
    · rw [mul_div_cancel₀ _ h5.ne']
  have h6 := sum_le_sum fun ω (_ : ω ∈ univ) => h1 ω
  rw [sum_sub_distrib, sum_sub_distrib, hP.2] at h6
  linarith

theorem entropyNats_le_log_card [Nonempty β] (hP : IsLaw P) (f : Ω → β) :
    entropyNats P f ≤ log (Fintype.card β) := by
  have hc : (0 : ℝ) < Fintype.card β := by exact_mod_cast Fintype.card_pos
  have h := entropyNats_le_gibbs hP f (fun _ => 1 / (Fintype.card β : ℝ))
    (fun _ => by positivity) (by simp [hc.ne']) (fun _ _ => by positivity)
  have h2 : ∑ ω, P ω * -log (1 / (Fintype.card β : ℝ)) = log (Fintype.card β) := by
    rw [← sum_mul, hP.2, one_div, log_inv, neg_neg, one_mul]
  linarith

theorem entropyNats_of_law_eq (hP : IsLaw P) (f : Ω → β) (c : ℝ)
    (h : ∀ ω, 0 < P ω → law P f (f ω) = c) : entropyNats P f = -log c := by
  rw [entropyNats_eq_sum]
  have h2 : ∀ ω, P ω * -log (law P f (f ω)) = P ω * -log c := by
    intro ω
    rcases (hP.1 ω).eq_or_lt with h0 | h0
    · rw [← h0, zero_mul, zero_mul]
    · rw [h ω h0]
  rw [sum_congr rfl fun ω _ => h2 ω, ← sum_mul, hP.2, one_mul]

end Entropy

section Submodular

variable {P : Ω → ℝ} [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]
  [Fintype δ] [DecidableEq δ]

theorem entropyNats_triple_le (hP : IsLaw P) (f : Ω → β) (g : Ω → γ) (h : Ω → δ) :
    entropyNats P (fun ω => (f ω, g ω, h ω)) + entropyNats P h ≤
      entropyNats P (fun ω => (f ω, h ω)) + entropyNats P (fun ω => (g ω, h ω)) := by
  set Lf := law P (fun ω => (f ω, h ω))
  set Lg := law P (fun ω => (g ω, h ω))
  set Lh := law P h
  let q : β × γ × δ → ℝ := fun x => Lf (x.1, x.2.2) * Lg (x.2.1, x.2.2) / Lh x.2.2
  have hq0 : ∀ x, 0 ≤ q x := fun x =>
    div_nonneg (mul_nonneg (law_nonneg hP.1 _ _) (law_nonneg hP.1 _ _)) (law_nonneg hP.1 _ _)
  have hq1 : ∑ x, q x ≤ 1 := by
    have hs : ∑ x, q x = ∑ c, (∑ a, Lf (a, c)) * (∑ b, Lg (b, c)) / Lh c := by
      calc ∑ x, q x = ∑ a, ∑ b, ∑ c, q (a, b, c) := by
            rw [Fintype.sum_prod_type]
            exact sum_congr rfl fun a _ => Fintype.sum_prod_type _
        _ = ∑ a, ∑ c, ∑ b, q (a, b, c) := sum_congr rfl fun a _ => sum_comm
        _ = ∑ c, ∑ a, ∑ b, q (a, b, c) := sum_comm
        _ = _ := by
            refine sum_congr rfl fun c _ => ?_
            rw [sum_mul_sum, sum_div]
            refine sum_congr rfl fun a _ => ?_
            rw [sum_div]
    rw [hs]
    calc ∑ c, (∑ a, Lf (a, c)) * (∑ b, Lg (b, c)) / Lh c = ∑ c, Lh c * Lh c / Lh c := by
          refine sum_congr rfl fun c _ => ?_
          rw [sum_law_fst, sum_law_fst]
      _ ≤ ∑ c, Lh c := sum_le_sum fun c _ => by
          rcases (show 0 ≤ Lh c from law_nonneg hP.1 h c).eq_or_lt with h0 | h0
          · rw [← h0]
            simp
          · rw [mul_div_assoc, div_self h0.ne', mul_one]
      _ = 1 := by rw [sum_law, hP.2]
  have hpos : ∀ ω, 0 < P ω → 0 < q (f ω, g ω, h ω) := fun ω h0 =>
    div_pos (mul_pos (law_pos hP.1 (fun ω => (f ω, h ω)) h0)
      (law_pos hP.1 (fun ω => (g ω, h ω)) h0)) (law_pos hP.1 h h0)
  have hG := entropyNats_le_gibbs hP (fun ω => (f ω, g ω, h ω)) q hq0 hq1 hpos
  have hR : ∑ ω, P ω * -log (q (f ω, g ω, h ω)) =
      entropyNats P (fun ω => (f ω, h ω)) + entropyNats P (fun ω => (g ω, h ω)) -
        entropyNats P h := by
    rw [entropyNats_eq_sum P (fun ω => (f ω, h ω)), entropyNats_eq_sum P (fun ω => (g ω, h ω)),
      entropyNats_eq_sum P h, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun ω _ => ?_
    rcases (hP.1 ω).eq_or_lt with h0 | h0
    · rw [← h0]
      ring
    · have a1 := law_pos hP.1 (fun ω => (f ω, h ω)) h0
      have a2 := law_pos hP.1 (fun ω => (g ω, h ω)) h0
      have a3 := law_pos hP.1 h h0
      change P ω * -log (Lf (f ω, h ω) * Lg (g ω, h ω) / Lh (h ω)) = _
      rw [log_div (mul_pos a1 a2).ne' a3.ne', log_mul a1.ne' a2.ne']
      ring
  linarith

end Submodular

end B0139
