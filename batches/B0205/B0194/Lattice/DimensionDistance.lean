module

public import B0194.Lattice.SupermodularMaximizer

@[expose] public noncomputable section

namespace B0194

open Filter Topology

variable {L K : Type*} [CompleteLattice L] [CompleteLattice K]

def dimDist (μ : L → ℝ) (x y : L) : ℝ :=
  μ x + μ y - 2 * μ (x ⊓ y)

theorem dimDist_comm (μ : L → ℝ) (x y : L) : dimDist μ x y = dimDist μ y x := by
  rw [dimDist, dimDist, inf_comm, add_comm]

theorem dimDist_of_le (μ : L → ℝ) {x y : L} (h : x ≤ y) :
    dimDist μ x y = μ y - μ x := by
  rw [dimDist, inf_eq_left.mpr h]
  ring

theorem dimDist_self (μ : L → ℝ) (x : L) : dimDist μ x x = 0 := by
  rw [dimDist_of_le μ le_rfl, sub_self]

namespace IsDimension

variable {μ : L → ℝ} (h : IsDimension μ)
include h

theorem dimDist_eq (x y : L) : dimDist μ x y = μ (x ⊔ y) - μ (x ⊓ y) := by
  unfold dimDist
  linarith [h.modular x y]

theorem sub_le_dimDist (x y : L) : μ x - μ y ≤ dimDist μ x y := by
  rw [h.dimDist_eq]
  exact sub_le_sub (h.mono le_sup_left) (h.mono inf_le_right)

theorem dimDist_nonneg (x y : L) : 0 ≤ dimDist μ x y := by
  rw [h.dimDist_eq]
  exact sub_nonneg.mpr (h.mono (inf_le_left.trans le_sup_left))

theorem eq_of_dimDist_nonpos {x y : L} (he : dimDist μ x y ≤ 0) : x = y := by
  rw [h.dimDist_eq, sub_nonpos] at he
  have e := h.eq_of_le_of_le (x ⊓ y) (x ⊔ y) (inf_le_left.trans le_sup_left) he
  exact le_antisymm (le_sup_left.trans (e.ge.trans inf_le_right))
    (le_sup_right.trans (e.ge.trans inf_le_left))

theorem dimDist_triangle (x y z : L) : dimDist μ x z ≤ dimDist μ x y + dimDist μ y z := by
  have h1 := h.mono (show (x ⊓ y) ⊔ (y ⊓ z) ≤ y from sup_le inf_le_right inf_le_left)
  have h2 := h.mono (show (x ⊓ y) ⊓ (y ⊓ z) ≤ x ⊓ z from
    inf_le_inf inf_le_left inf_le_right)
  unfold dimDist
  linarith [h.modular (x ⊓ y) (y ⊓ z)]

theorem dimDist_map_le {ν : K → ℝ} (hν : IsDimension ν) (f : L → K) (hf : Monotone f)
    (hd : ∀ a b, a ≤ b → ν (f b) - ν (f a) ≤ μ b - μ a) (x y : L) :
    dimDist ν (f x) (f y) ≤ dimDist μ x y := by
  have h1 := hd (x ⊓ y) x inf_le_left
  have h2 := hd (x ⊓ y) y inf_le_right
  have h3 := hν.mono (show f (x ⊓ y) ≤ f x ⊓ f y from
    le_inf (hf inf_le_left) (hf inf_le_right))
  rw [h.dimDist_eq, dimDist]
  linarith [h.modular x y]

theorem dimDist_inf_le (a x y : L) : dimDist μ (a ⊓ x) (a ⊓ y) ≤ dimDist μ x y :=
  h.dimDist_map_le h (fun z => a ⊓ z) (fun _ _ => inf_le_inf_left a)
    (h.isSelectionProblem_inf a).sub_le x y

theorem dimDist_sup_le (a x y : L) : dimDist μ (a ⊔ x) (a ⊔ y) ≤ dimDist μ x y := by
  refine h.dimDist_map_le h (fun z => a ⊔ z) (fun _ _ => sup_le_sup le_rfl) ?_ x y
  intro b c hbc
  have hh := h.mono (inf_le_inf_left a hbc)
  linarith [h.modular a b, h.modular a c]

theorem exists_greatest (s : Set L) (hne : s.Nonempty)
    (hs : ∀ x ∈ s, ∀ y ∈ s, x ⊔ y ∈ s)
    (hc : ∀ a : ℕ → L, Monotone a → (∀ n, a n ∈ s) → (⨆ n, a n) ∈ s) :
    ∃ x, IsGreatest s x := by
  have hb : BddAbove (μ '' s) := ⟨μ ⊤, by rintro _ ⟨x, _, rfl⟩; exact h.mono le_top⟩
  let r := sSup (μ '' s)
  have hz : ∀ n : ℕ, ∃ z ∈ s, r - 1 / ((n : ℝ) + 1) < μ z := by
    intro n
    obtain ⟨_, ⟨z, hzs, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup (hne.image μ)
      (show r - 1 / ((n : ℝ) + 1) < r from sub_lt_self _ (by positivity))
    exact ⟨z, hzs, hlt⟩
  choose z hzs hzr using hz
  have hp (n) : partialSups z n ∈ s := by
    induction n with
    | zero => rw [partialSups_zero]; exact hzs _
    | succ n ih => rw [partialSups_nat_succ]; exact hs _ ih _ (hzs _)
  let x := ⨆ n, partialSups z n
  have hx : x ∈ s := hc _ (partialSups z).monotone hp
  have hr : r ≤ μ x := by
    have ht : Tendsto (fun n : ℕ => μ x + 1 / ((n : ℝ) + 1)) atTop (𝓝 (μ x)) := by
      simpa using (tendsto_const_nhds (x := μ x)).add tendsto_one_div_add_atTop_nhds_zero_nat
    refine ge_of_tendsto' ht fun n => ?_
    have he := h.mono (show z n ≤ x from
      (le_partialSups z n).trans (le_iSup (fun k => partialSups z k) n))
    linarith [hzr n]
  refine ⟨x, hx, fun y hy => ?_⟩
  have hu : μ (x ⊔ y) ≤ r := le_csSup hb ⟨_, hs _ hx _ hy, rfl⟩
  exact le_sup_right.trans (h.eq_of_le_of_le _ _ le_sup_left (hu.trans hr)).ge

theorem dual : IsDimension (fun x : Lᵒᵈ => -μ (OrderDual.ofDual x)) where
  mono _ _ hle := neg_le_neg (h.mono hle)
  modular a b := by
    change -μ (a.ofDual ⊓ b.ofDual) + -μ (a.ofDual ⊔ b.ofDual) = -μ a.ofDual + -μ b.ofDual
    linarith [h.modular a.ofDual b.ofDual]
  eq_of_le_of_le a b hab he := by
    exact congrArg OrderDual.toDual
      (h.eq_of_le_of_le b.ofDual a.ofDual hab (neg_le_neg_iff.mp he)).symm
  tendsto_iSup a ha :=
    (h.tendsto_iInf (fun n => (a n).ofDual) (fun _ _ hle => ha hle)).neg
  tendsto_iInf a ha :=
    (h.tendsto_iSup (fun n => (a n).ofDual) (fun _ _ hle => ha hle)).neg

end IsDimension

end B0194
