module

public import B0194.Rank.SeparatingCoordinates

@[expose] public noncomputable section

namespace B0194

open Module Submodule
open scoped Classical

variable {ι κ S U K D : Type*} [DivisionRing K] [DivisionRing D]
  [Fintype S] [Fintype U] (f : K →+* D)

def coefficientSum (u : U → D) (v : U → K) : D :=
  ∑ y, f (v y) * u y

theorem coefficientSum_smul (u : U → D) (v : U → K) (a : K) :
    coefficientSum f u (a • v) = f a * coefficientSum f u v := by
  simp only [coefficientSum, Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc, Finset.mul_sum]

variable (u : S → D) (v : U → D)
  (M : Matrix ι κ D) (W : Matrix (ι × S) (κ × U) K)
  (he : ∀ i j x, coefficientSum f v (fun y => W (i, x) (j, y)) = u x * M i j)

omit [Fintype S] in
include he in
theorem coefficientSum_mem_span {w : κ × U → K} (hw : w ∈ span K (Set.range W)) :
    (fun j => coefficientSum f v (fun y => w (j, y))) ∈ span D (Set.range M) := by
  induction hw using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨⟨i, x⟩, rfl⟩ := hw
    have h : (fun j => coefficientSum f v (fun y => W (i, x) (j, y))) = u x • M i :=
      funext fun j => he i j x
    rw [h]
    exact Submodule.smul_mem _ _ (subset_span ⟨i, rfl⟩)
  | zero =>
    simp [coefficientSum]
    exact zero_mem _
  | add w w' _ _ hw hw' =>
    have h := Submodule.add_mem _ hw hw'
    simpa only [coefficientSum, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib,
      Pi.add_def] using h
  | smul a w _ hw =>
    have h : (fun j => coefficientSum f v (fun y => (a • w) (j, y))) =
        f a • (fun j => coefficientSum f v (fun y => w (j, y))) :=
      funext fun j => coefficientSum_smul f v (fun y => w (j, y)) a
    rw [h]
    exact Submodule.smul_mem _ _ hw

include he in
theorem linearIndependent_coefficient_rows
    (hu : ∀ c, coefficientSum f u c = 0 → c = 0)
    {α : Type*} [Fintype α] (a : α → ι) (hi : LinearIndependent D (M ∘ a)) :
    LinearIndependent K (fun p : α × S => W (a p.1, p.2)) := by
  refine Fintype.linearIndependent_iff.mpr fun c hc => ?_
  let d : α → D := fun i => coefficientSum f u (fun x => c (i, x))
  have hz : ∑ i, d i • (M ∘ a) i = 0 := by
    funext j
    have hh : coefficientSum f v (fun y =>
        (∑ p : α × S, c p • W (a p.1, p.2)) (j, y)) = 0 := by
      rw [hc]
      simp [coefficientSum]
    rw [Finset.sum_apply]
    change ∑ i, coefficientSum f u (fun x => c (i, x)) * M (a i) j = 0
    simp only [coefficientSum, Finset.sum_mul, mul_assoc]
    simp only [coefficientSum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      map_sum, map_mul, Finset.sum_mul, mul_assoc] at hh
    rw [Finset.sum_comm, Fintype.sum_prod_type] at hh
    simp only [← Finset.mul_sum] at hh
    change ∑ i, ∑ x, f (c (i, x)) *
      coefficientSum f v (fun y => W (a i, x) (j, y)) = 0 at hh
    simp only [he] at hh
    exact hh
  rintro ⟨i, x⟩
  exact congrFun (hu _ (Fintype.linearIndependent_iff.mp hi d hz i)) x

include he in
theorem coefficient_rank_bounds [Fintype ι] [Fintype κ]
    (hu : ∀ c, coefficientSum f u c = 0 → c = 0)
    (hv : ∀ c, coefficientSum f v c = 0 → c = 0) :
    Fintype.card S * rowRank M ≤ rowRank W ∧ rowRank W ≤ Fintype.card U * rowRank M := by
  constructor
  · obtain ⟨α, a, ha, hs, hi⟩ := exists_linearIndependent' D M
    have : Finite α := Finite.of_injective a ha
    let _ := Fintype.ofFinite α
    have hl := linearIndependent_coefficient_rows f u v M W he hu a hi
    have hle : span K (Set.range fun p : α × S => W (a p.1, p.2)) ≤
        span K (Set.range W) := by
      apply span_mono
      rintro _ ⟨p, rfl⟩
      exact ⟨_, rfl⟩
    unfold rowRank
    rw [← hs, finrank_span_eq_card hi, mul_comm, ← Fintype.card_prod,
      ← finrank_span_eq_card hl]
    exact Submodule.finrank_mono hle
  · obtain ⟨T, ht, ht'⟩ := exists_separating_coordinates (span D (Set.range M))
    rw [mul_comm]
    refine le_trans (finrank_le_of_separating_coordinates _ T ?_) (Nat.mul_le_mul_right _ ht)
    intro w hw hz
    have h := ht' _ (coefficientSum_mem_span f u v M W he hw) (fun j hj => by
      simp [coefficientSum, hz j hj])
    funext ⟨j, y⟩
    exact congrFun (hv _ (congrFun h j)) y

end B0194
