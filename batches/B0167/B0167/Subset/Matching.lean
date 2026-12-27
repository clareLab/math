module

public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Intervals

@[expose] public section

namespace B0167

open Finset

noncomputable section

variable {Ω : Type} [Fintype Ω]

structure NestedBlocks (Ω : Type) where
  rel : ℕ → Ω → Ω → Prop
  dec : ∀ h ω ω', Decidable (rel h ω ω')
  refl : ∀ h ω, rel h ω ω
  symm : ∀ h ω ω', rel h ω ω' → rel h ω' ω
  trans : ∀ h ω ω' ω'', rel h ω ω' → rel h ω' ω'' → rel h ω ω''
  mono : ∀ h ω ω', rel h ω ω' → rel (h + 1) ω ω'

attribute [instance] NestedBlocks.dec

variable (Bk : NestedBlocks Ω)

def blockSum (h : ℕ) (F : Ω → ℝ) (ω : Ω) : ℝ :=
  ∑ ω', if Bk.rel h ω' ω then F ω' else 0

def blockCard (h : ℕ) (ω : Ω) : ℝ :=
  ∑ ω', if Bk.rel h ω' ω then (1 : ℝ) else 0

variable {Bk}

theorem blockSum_congr {h : ℕ} (F : Ω → ℝ) {ω ω₁ : Ω} (hω : Bk.rel h ω ω₁) :
    blockSum Bk h F ω = blockSum Bk h F ω₁ := by
  unfold blockSum
  refine Finset.sum_congr rfl fun ω' _ => ?_
  by_cases h1 : Bk.rel h ω' ω
  · rw [ite_eq_left h1, ite_eq_left (Bk.trans h ω' ω ω₁ h1 hω)]
  · rw [ite_eq_right h1, ite_eq_right fun h2 => h1 (Bk.trans h ω' ω₁ ω h2 (Bk.symm h ω ω₁ hω))]

theorem blockCard_congr {h : ℕ} {ω ω₁ : Ω} (hω : Bk.rel h ω ω₁) :
    blockCard Bk h ω = blockCard Bk h ω₁ :=
  blockSum_congr (fun _ => 1) hω

theorem blockCard_pos (h : ℕ) (ω : Ω) : 0 < blockCard Bk h ω := by
  unfold blockCard
  refine lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) ?_
  have := Finset.single_le_sum (f := fun ω' => if Bk.rel h ω' ω then (1 : ℝ) else 0)
    (fun ω' _ => by split_ifs <;> norm_num) (mem_univ ω)
  simpa [Bk.refl h ω] using this

theorem blockSum_add (h : ℕ) (F G : Ω → ℝ) (ω : Ω) :
    blockSum Bk h (fun x => F x + G x) ω = blockSum Bk h F ω + blockSum Bk h G ω := by
  unfold blockSum
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ω' _ => ?_
  split_ifs <;> ring

theorem blockSum_sub (h : ℕ) (F G : Ω → ℝ) (ω : Ω) :
    blockSum Bk h (fun x => F x - G x) ω = blockSum Bk h F ω - blockSum Bk h G ω := by
  unfold blockSum
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun ω' _ => ?_
  split_ifs <;> ring

theorem blockSum_mul_const {h : ℕ} (F : Ω → ℝ) (g : Ω → ℝ)
    (hg : ∀ ω ω', Bk.rel h ω ω' → g ω = g ω') (ω : Ω) :
    blockSum Bk h (fun x => g x * F x) ω = g ω * blockSum Bk h F ω := by
  unfold blockSum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ω' _ => ?_
  split_ifs with h1
  · show g ω' * F ω' = g ω * F ω'
    rw [hg ω' ω h1]
  · ring

theorem sum_div_blockCard (h : ℕ) (F : Ω → ℝ) :
    ∑ ω, blockSum Bk h F ω / blockCard Bk h ω = ∑ ω, F ω := by
  unfold blockSum
  simp_rw [Finset.sum_div]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω' _ => ?_
  have e : ∀ ω, (if Bk.rel h ω' ω then F ω' else 0) / blockCard Bk h ω =
      F ω' * ((if Bk.rel h ω' ω then (1 : ℝ) else 0) / blockCard Bk h ω') := fun ω => by
    split_ifs with h1
    · rw [blockCard_congr (Bk.symm h ω' ω h1)]
      ring
    · simp
  rw [Finset.sum_congr rfl fun ω _ => e ω, ← Finset.mul_sum, ← Finset.sum_div]
  have hc : ∑ ω, (if Bk.rel h ω' ω then (1 : ℝ) else 0) = blockCard Bk h ω' := by
    unfold blockCard
    refine Finset.sum_congr rfl fun ω _ => ?_
    by_cases h1 : Bk.rel h ω' ω
    · rw [ite_eq_left h1, ite_eq_left (Bk.symm h ω' ω h1)]
    · rw [ite_eq_right h1, ite_eq_right fun h2 => h1 (Bk.symm h ω ω' h2)]
  rw [hc, div_self (blockCard_pos h ω').ne', mul_one]

theorem blockSum_succ_eq (h : ℕ) (F : Ω → ℝ) (ω : Ω) :
    blockSum Bk (h + 1) F ω =
      blockSum Bk (h + 1) (fun x => blockSum Bk h F x / blockCard Bk h x) ω := by
  set G : Ω → ℝ := fun x => if Bk.rel (h + 1) x ω then F x else 0 with hG
  have h1 : blockSum Bk (h + 1) F ω = ∑ x, G x := rfl
  have h2 := sum_div_blockCard (Bk := Bk) h G
  rw [h1, ← h2]
  unfold blockSum
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : Bk.rel (h + 1) x ω
  · rw [ite_eq_left hx]
    congr 1
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hy : Bk.rel h y x
    · rw [ite_eq_left hy, ite_eq_left hy, hG]
      simp only
      rw [ite_eq_left (Bk.trans (h + 1) y x ω (Bk.mono h y x hy) hx)]
    · rw [ite_eq_right hy, ite_eq_right hy]
  · rw [ite_eq_right hx]
    have : ∑ y, (if Bk.rel h y x then G y else 0) = 0 := Finset.sum_eq_zero fun y _ => by
      split_ifs with hy
      · rw [hG]
        simp only
        rw [ite_eq_right fun h' => hx (Bk.trans (h + 1) x y ω
          (Bk.symm (h + 1) y x (Bk.mono h y x hy)) h')]
      · rfl
    rw [this, zero_div]

theorem blockSum_succ_congr {h : ℕ} {F G : Ω → ℝ}
    (hFG : ∀ ω, blockSum Bk h F ω = blockSum Bk h G ω) (ω : Ω) :
    blockSum Bk (h + 1) F ω = blockSum Bk (h + 1) G ω := by
  rw [blockSum_succ_eq, blockSum_succ_eq (F := G)]
  simp only [hFG]

theorem sum_eq_of_blockSum_eq {h : ℕ} {F G : Ω → ℝ}
    (hFG : ∀ ω, blockSum Bk h F ω = blockSum Bk h G ω) : ∑ ω, F ω = ∑ ω, G ω := by
  rw [← sum_div_blockCard (Bk := Bk) h F, ← sum_div_blockCard (Bk := Bk) h G]
  simp only [hFG]

end

end B0167
