module

public import B0167.Reduction.BernoulliExpectation
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace B0167

open Finset

noncomputable section

variable {n : ℕ}

def retentionWeight (r : Fin n → ℝ) (B : Finset (Fin n)) : ℝ :=
  (∏ x ∈ B, r x) * ∏ x ∈ Bᶜ, (1 - r x)

theorem sum_prod_mul_prod_compl (f g : Fin n → ℝ) :
    ∑ B : Finset (Fin n), (∏ x ∈ B, f x) * ∏ x ∈ Bᶜ, g x = ∏ x, (f x + g x) := by
  rw [Finset.prod_add, Finset.powerset_univ]
  refine Finset.sum_congr rfl fun B _ => ?_
  rw [Finset.compl_eq_univ_sdiff]

theorem sum_retentionWeight (r : Fin n → ℝ) : ∑ B, retentionWeight r B = 1 := by
  unfold retentionWeight
  rw [sum_prod_mul_prod_compl]
  simp

theorem retentionWeight_nonneg {r : Fin n → ℝ} (hr : ∀ x, 0 ≤ r x ∧ r x ≤ 1)
    (B : Finset (Fin n)) : 0 ≤ retentionWeight r B :=
  mul_nonneg (Finset.prod_nonneg fun x _ => (hr x).1)
    (Finset.prod_nonneg fun x _ => sub_nonneg.2 (hr x).2)

theorem sum_retentionWeight_disjoint (r : Fin n → ℝ) (T : Finset (Fin n)) :
    ∑ B, (if Disjoint B T then retentionWeight r B else 0) = ∏ x ∈ T, (1 - r x) := by
  have h := sum_prod_mul_prod_compl (fun x => if x ∈ T then 0 else r x) (fun x => 1 - r x)
  have e1 : ∀ B : Finset (Fin n), (∏ x ∈ B, (if x ∈ T then (0 : ℝ) else r x)) =
      if Disjoint B T then ∏ x ∈ B, r x else 0 := fun B => by
    split_ifs with hd
    · exact Finset.prod_congr rfl fun x hx => ite_eq_right (Finset.disjoint_left.1 hd hx)
    · obtain ⟨x, hxB, hxT⟩ := Finset.not_disjoint_iff.1 hd
      exact Finset.prod_eq_zero hxB (ite_eq_left hxT)
  have e2 : ∀ x, (if x ∈ T then (0 : ℝ) else r x) + (1 - r x) =
      if x ∈ T then 1 - r x else 1 := fun x => by
    split_ifs <;> ring
  simp only [e1, e2, ite_mul, zero_mul] at h
  rw [Finset.prod_ite_mem, Finset.univ_inter] at h
  rw [← h]
  rfl

theorem bernoulliExpectation_eq_sum_powerset (r : Fin n → ℝ) {l : List (Fin n)} (hl : l.Nodup)
    (F : Finset (Fin n) → ℝ) :
    bernoulliExpectation r l F = ∑ T ∈ l.toFinset.powerset,
      (∏ x ∈ T, r x) * (∏ x ∈ l.toFinset \ T, (1 - r x)) * F T := by
  induction l generalizing F with
  | nil => simp [bernoulliExpectation]
  | cons x l ih =>
    rw [List.nodup_cons] at hl
    have hx : x ∉ l.toFinset := by simpa using hl.1
    simp only [bernoulliExpectation]
    rw [ih hl.2, ih hl.2, List.toFinset_cons, Finset.sum_powerset_insert hx,
      Finset.mul_sum, Finset.mul_sum, add_comm]
    have e1 : ∀ T ∈ l.toFinset.powerset, (1 - r x) * ((∏ y ∈ T, r y) *
        (∏ y ∈ l.toFinset \ T, (1 - r y)) * F T) =
        (∏ y ∈ T, r y) * (∏ y ∈ insert x l.toFinset \ T, (1 - r y)) * F T := fun T hT => by
      have hxT : x ∉ T := fun h => hx (Finset.mem_powerset.1 hT h)
      rw [Finset.insert_sdiff_of_notMem _ hxT,
        Finset.prod_insert (fun h => hx (Finset.mem_sdiff.1 h).1)]
      ring
    have e2 : ∀ T ∈ l.toFinset.powerset, r x * ((∏ y ∈ T, r y) *
        (∏ y ∈ l.toFinset \ T, (1 - r y)) * F (insert x T)) =
        (∏ y ∈ insert x T, r y) * (∏ y ∈ insert x l.toFinset \ insert x T, (1 - r y)) *
          F (insert x T) := fun T hT => by
      have hxT : x ∉ T := fun h => hx (Finset.mem_powerset.1 hT h)
      have e : insert x l.toFinset \ insert x T = l.toFinset \ T := by
        ext y
        by_cases hy : y = x
        · subst hy
          simp [hx]
        · simp [hy]
      rw [Finset.prod_insert hxT, e]
      ring
    rw [Finset.sum_congr rfl e1, Finset.sum_congr rfl e2]

theorem bernoulliExpectation_finRange (r : Fin n → ℝ) (F : Finset (Fin n) → ℝ) :
    bernoulliExpectation r (List.finRange n) F = ∑ B, retentionWeight r B * F B := by
  rw [bernoulliExpectation_eq_sum_powerset r (List.nodup_finRange n), List.toFinset_finRange,
    Finset.powerset_univ]
  refine Finset.sum_congr rfl fun B _ => ?_
  rw [retentionWeight, Finset.compl_eq_univ_sdiff]

theorem bernoulliExpectation_le_of_antitone {r r' : Fin n → ℝ}
    (hr : ∀ x, 0 ≤ r' x ∧ r' x ≤ r x ∧ r x ≤ 1) (l : List (Fin n))
    {G : Finset (Fin n) → ℝ} (hG : ∀ B B', B ⊆ B' → G B' ≤ G B) :
    bernoulliExpectation r l G ≤ bernoulliExpectation r' l G := by
  induction l generalizing G with
  | nil => exact le_rfl
  | cons x l ih =>
    simp only [bernoulliExpectation]
    have hG' : ∀ B B', B ⊆ B' → G (insert x B') ≤ G (insert x B) := fun B B' h =>
      hG _ _ (Finset.insert_subset_insert x h)
    have h1 := ih hG'
    have h2 := ih hG
    have hp' : ∀ y, 0 ≤ r' y ∧ r' y ≤ 1 := fun y => ⟨(hr y).1, (hr y).2.1.trans (hr y).2.2⟩
    have h3 : bernoulliExpectation r' l (fun B => G (insert x B)) ≤
        bernoulliExpectation r' l G :=
      bernoulliExpectation_mono hp' l fun B => hG _ _ (Finset.subset_insert x B)
    obtain ⟨a1, a2, a3⟩ := hr x
    have h4 := mul_le_mul_of_nonneg_left h1 (a1.trans a2)
    have h5 := mul_le_mul_of_nonneg_left h2 (sub_nonneg.2 a3)
    have h6 := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 a2) (sub_nonpos.2 h3)
    nlinarith

end

end B0167
