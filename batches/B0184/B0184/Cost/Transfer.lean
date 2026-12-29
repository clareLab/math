module

public import B0184.Alphabet.Entropy

@[expose] public section

noncomputable section

namespace B0184

open Finset Real Classical

namespace Perturbation

open Alphabet

variable {Ω α : Type} [Fintype Ω] {μ : Ω → ℝ} {i : Ω} {s : ℝ}

def split (μ : Ω → ℝ) (i : Ω) (s : ℝ) : Ω ⊕ Unit → ℝ :=
  sumWeight (fun j => μ j - if j = i then s else 0) (fun _ => s)

def extend (f : Ω → α) (a : α) := Sum.elim f (fun _ : Unit => a)

theorem isLaw_split (hμ : IsLaw μ) (hs : 0 < s) (hi : s ≤ μ i) : IsLaw (split μ i s) := by
  constructor
  · apply sumWeight_nonneg _ (fun _ => hs.le)
    intro j
    split_ifs with h
    · exact sub_nonneg.mpr (h.symm ▸ hi)
    · simpa using hμ.1 j
  · rw [split, sum_sumWeight]
    simp [sum_sub_distrib, hμ.2]

theorem law_split (μ : Ω → ℝ) (i : Ω) (s : ℝ) (f : Ω → α) (a x : α) :
    law (split μ i s) (extend f a) x =
      law μ f x - (if f i = x then s else 0) + (if a = x then s else 0) := by
  rw [split, law_sumWeight]
  simp [extend, law_def, sum_sub_distrib, sum_ite_eq']
  split <;> simp

theorem law_same (μ : Ω → ℝ) (i : Ω) (s : ℝ) (f : Ω → α) :
    law (split μ i s) (extend f (f i)) = law μ f := by
  funext x
  rw [law_split, sub_add_cancel]

theorem entropy_transfer (μ : Ω → ℝ) (i : Ω) (s : ℝ) (f : Ω → α) {a : α} (ha : f i ≠ a) :
    entropy (split μ i s) (extend f a) - entropy μ f =
      loss s (law μ f (f i) - s) - loss s (law μ f a) := by
  let S := insert a (univ.image f)
  have he : univ.image (extend f a) = S := by
    ext x
    simp [S, mem_image, extend, eq_comm, or_comm]
  have h0 : ∑ x ∈ S, negMulLog (law μ f x) = entropy μ f := by
    by_cases h : a ∈ univ.image f
    · simp [S, h, entropy]
    have hz : law μ f a = 0 := by
      apply sum_eq_zero
      exact fun j hj => absurd (mem_image.mpr ⟨j, mem_univ _, (mem_filter.mp hj).2⟩) h
    simp [S, entropy, h, hz]
  rw [← h0, entropy, he, ← sum_sub_distrib]
  have hf : f i ∈ S := mem_insert_of_mem (mem_image_of_mem _ (mem_univ i))
  have h' : a ∈ S.erase (f i) := mem_erase.mpr ⟨ha.symm, mem_insert_self _ _⟩
  rw [← add_sum_erase _ _ hf, ← add_sum_erase _ _ h']
  rw [sum_eq_zero (s := (S.erase (f i)).erase a) (fun x hx => by
    have hxa := (ne_of_mem_erase hx).symm
    have hxi := (ne_of_mem_erase (mem_of_mem_erase hx)).symm
    simp [law_split, hxa, hxi])]
  simp only [law_split, ha, ha.symm, ite_false, ite_true, loss, sub_zero, add_zero,
    show s + (law μ f (f i) - s) = law μ f (f i) by ring,
    add_comm s (law μ f a)]
  ring

theorem loss_bounds (hs : 0 < s) {x : ℝ} (hx : 0 ≤ x) (h1 : s + x ≤ 2) :
    0 ≤ loss s x ∧ loss s x ≤ s * (2 - log s) := by
  rcases hx.eq_or_lt with h | h
  · rw [← h, show loss s 0 = 0 by simp [loss]]
    exact ⟨le_rfl, mul_nonneg hs.le (by linarith [Real.log_le_sub_one_of_pos hs])⟩
  constructor
  · have hs' := Real.log_le_log hs (show s ≤ s + x by linarith)
    have hx' := Real.log_le_log h (show x ≤ s + x by linarith)
    unfold loss negMulLog
    nlinarith
  · refine (loss_le hs h).trans (mul_le_mul_of_nonneg_left ?_ hs.le)
    linarith [Real.log_le_sub_one_of_pos (show 0 < s + x by positivity)]

end Perturbation

end B0184
