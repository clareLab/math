module

public import B0191.Hyperlinear.ResolventSums
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section

namespace B0191

noncomputable section

open scoped ComplexOrder

variable {d : ℕ} {A f : ComplexMatrix d} {c : ℝ} {L : List (ComplexMatrix d)}

theorem rank_resolvent_sub_le (ha : A.PosSemidef) (hf : f.PosSemidef) (hc : 0 ≤ c) :
    (resolvent A - resolvent (A + c • f)).rank ≤ f.rank := by
  let R := resolvent A
  let D := resolvent (A + c • f)
  have he : R - D = ((c • R) * f) * D := by
    have hu : (1 + (A + c • f)) * D = 1 := mul_resolvent (ha.add (hf.smul hc))
    have hv : R * (1 + A) = 1 := resolvent_mul ha
    rw [smul_mul_assoc, ← mul_smul_comm, show c • f = (1 + (A + c • f)) - (1 + A) by
      rw [← add_assoc, add_sub_cancel_left], mul_sub, hv, sub_mul, mul_assoc, hu, mul_one, one_mul]
  rw [he]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

theorem rank_cut_le {X : ComplexMatrix d} (hx : X.IsHermitian) {s : ℝ} (hs : 0 < s) :
    (cfc ((Set.Ici s).indicator 1) X).rank ≤ X.rank := by
  let g := (Set.Ici s).indicator (1 : ℝ → ℝ)
  let f (t : ℝ) := g t / t
  have he : X * cfc f X = cfc g X := by
    rw [mul_cfc_eq hx]
    congr 1
    funext t
    by_cases h : t = 0
    · simp [h, g, hs.not_ge]
    exact mul_div_cancel₀ _ h
  change (cfc g X).rank ≤ _
  rw [← he]
  exact Matrix.rank_mul_le_left _ _

theorem rank_resolventDifferences (ha : A.PosSemidef) (hc : 0 ≤ c)
    (h : IsProjectionList L) (i : ℕ) (hi : i < L.length) :
    ((resolventDifferences c A L)[i]'(by rwa [length_resolventDifferences])).rank ≤ L[i].rank := by
  induction L generalizing i A with
  | nil => simp at hi
  | cons p l ih =>
    have hp := h p (List.mem_cons_self ..)
    have hb := projection_posSemidef hp.1 hp.2
    cases i with
    | zero => exact rank_resolvent_sub_le ha hb hc
    | succ i =>
      exact ih (ha.add (hb.smul hc)) (fun q hq => h q (List.mem_cons_of_mem _ hq))
        i (by simpa using hi)

theorem sum_normalizedTrace_resolventDifferences (hd : 0 < d) (hc : 0 ≤ c)
    (h : IsProjectionList L) :
    ((resolventDifferences c 0 L).map normalizedTrace).sum ≤ 1 := by
  have ht (l : List (ComplexMatrix d)) :
      (l.map normalizedTrace).sum = normalizedTrace l.sum := by
    induction l with
    | nil => simp [normalizedTrace]
    | cons p l ih => simp only [List.map_cons, List.sum_cons, normalizedTrace_add, ih]
  have h₀ : resolvent (0 : ComplexMatrix d) = 1 := by simp [resolvent]
  rw [ht, sum_resolventDifferences, normalizedTrace_sub, h₀, normalizedTrace_one hd, zero_add]
  exact sub_le_self _ (normalizedTrace_nonneg
    (resolvent_posDef (h.posSemidef.smul hc)).posSemidef)

end

end B0191
