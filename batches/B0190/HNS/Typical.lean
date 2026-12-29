module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Tactic.Linarith

/-!
# Typical cores

For pairwise disjoint finite sets `K c` and a bad set `Bad`, the sets `K c`
meeting `Bad` in more than a `θ` fraction have total size at most `|Bad| / θ`.
-/

@[expose] public section

namespace HNS

open Finset

variable {α ι' : Type*} [DecidableEq α]

/-- Disjoint sets cut a set into pieces of total size at most its own. -/
theorem sum_card_inter_le (s : Finset ι') (K : ι' → Finset α)
    (hdisj : ∀ c ∈ s, ∀ d ∈ s, c ≠ d → Disjoint (K c) (K d)) (Bad : Finset α) :
    ∑ c ∈ s, (K c ∩ Bad).card ≤ Bad.card := by
  have hdisj' : ∀ c ∈ s, ∀ d ∈ s, c ≠ d → Disjoint (K c ∩ Bad) (K d ∩ Bad) :=
    fun c hc d hd hne ↦
      (hdisj c hc d hd hne).mono Finset.inter_subset_left Finset.inter_subset_left
  rw [← Finset.card_biUnion hdisj']
  apply Finset.card_le_card
  intro x hx
  rw [Finset.mem_biUnion] at hx
  obtain ⟨c, -, hxc⟩ := hx
  exact (Finset.mem_inter.mp hxc).2

open Classical in
/-- **Markov's inequality for cores.**  The cores in which the bad set has density
more than `θ` have total size at most `|Bad| / θ`. -/
theorem markov_cores (s : Finset ι') (K : ι' → Finset α)
    (hdisj : ∀ c ∈ s, ∀ d ∈ s, c ≠ d → Disjoint (K c) (K d)) (Bad : Finset α)
    {θ : ℝ} (hθ : 0 ≤ θ) :
    θ * ∑ c ∈ s.filter (fun c ↦ θ * (K c).card < ((K c ∩ Bad).card : ℝ)),
      ((K c).card : ℝ) ≤ Bad.card := by
  have h1 : θ * ∑ c ∈ s.filter (fun c ↦ θ * (K c).card < ((K c ∩ Bad).card : ℝ)),
      ((K c).card : ℝ) ≤
      ∑ c ∈ s.filter (fun c ↦ θ * (K c).card < ((K c ∩ Bad).card : ℝ)),
        ((K c ∩ Bad).card : ℝ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro c hc
    exact (Finset.mem_filter.mp hc).2.le
  have h2 : ∑ c ∈ s.filter (fun c ↦ θ * (K c).card < ((K c ∩ Bad).card : ℝ)),
      ((K c ∩ Bad).card : ℝ) ≤ ∑ c ∈ s, ((K c ∩ Bad).card : ℝ) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    intro c _ _
    positivity
  have h3 : ∑ c ∈ s, ((K c ∩ Bad).card : ℝ) ≤ Bad.card := by
    exact_mod_cast sum_card_inter_le s K hdisj Bad
  linarith

end HNS
