module

public import B0184.Bound.Identity

@[expose] public section

noncomputable section

namespace B0184

open Finset Real Classical

variable {A : Type} [Fintype A] {P : Table A A} (r : Extension P) [Nonempty A]

omit [Nonempty A] in
theorem cellRef_nonneg (hP : IsLaw P) (z : A × A) (c d : ℕ) : 0 ≤ cellRef r z c d := by
  unfold cellRef
  have := recMass_nonneg r r.C z c
  have := recMass_nonneg r r.D z d
  have := hP.1 z
  positivity

theorem refMax_le_sum (hP : IsLaw P) (c d : ℕ) (i₀ : A)
    (hi₀ : ∀ i, vertexRef r i c d ≤ vertexRef r i₀ c d) :
    refMax r c d ≤ vertexRef r i₀ c d + ∑ e ∈ offDiagonal P, cellRef r e c d := by
  have h0 : 0 ≤ ∑ e ∈ offDiagonal P, cellRef r e c d :=
    sum_nonneg fun e _ => cellRef_nonneg r hP e c d
  rcases refMax_cases r c d with ⟨i, hi⟩ | ⟨e, he, hi⟩
  · rw [hi]
    linarith [hi₀ i]
  · rw [hi]
    have := single_le_sum (f := fun e => cellRef r e c d) (fun e _ => cellRef_nonneg r hP e c d) he
    linarith [vertexRef_nonneg r hP i₀ c d]

theorem overlap_bound (hP : IsLaw P) (D : ℕ) (hD : ∀ i, offDiagonalDegree P i ≤ D)
    (c d : ℕ) :
    ∑ e ∈ offDiagonal P, min (vertexRef r e.1 c d) (vertexRef r e.2 c d) ≤
      D * (∑ i, vertexRef r i c d + ∑ e ∈ offDiagonal P, cellRef r e c d - refMax r c d) := by
  obtain ⟨i₀, -, hi₀⟩ := exists_max_image univ (fun i => vertexRef r i c d) univ_nonempty
  have hi₀' : ∀ i, vertexRef r i c d ≤ vertexRef r i₀ c d := fun i => hi₀ i (mem_univ i)
  set v : A × A → A := fun e => if e.1 = i₀ then e.2 else e.1 with hvdef
  have hv : ∀ e ∈ offDiagonal P, min (vertexRef r e.1 c d) (vertexRef r e.2 c d) ≤
      vertexRef r (v e) c d := by
    intro e _
    simp only [hvdef]
    split_ifs
    · exact min_le_right _ _
    · exact min_le_left _ _
  have hvne : ∀ e ∈ offDiagonal P, v e ≠ i₀ := by
    intro e he
    have hne := (mem_offDiagonal.1 he).1
    simp only [hvdef]
    split_ifs with h
    · rw [← h]
      exact Ne.symm hne
    · exact h
  have hcard : ∀ i, ((offDiagonal P).filter fun e => v e = i).card ≤ D := by
    intro i
    refine le_trans (card_le_card fun e he => ?_) (hD i)
    simp only [mem_filter] at he
    obtain ⟨he, rfl⟩ := he
    simp only [mem_filter, hvdef]
    refine ⟨he, ?_⟩
    split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl
  have hcard0 : ((offDiagonal P).filter fun e => v e = i₀).card = 0 := by
    rw [card_eq_zero, filter_eq_empty_iff]
    exact fun e he => hvne e he
  calc ∑ e ∈ offDiagonal P, min (vertexRef r e.1 c d) (vertexRef r e.2 c d)
      ≤ ∑ e ∈ offDiagonal P, vertexRef r (v e) c d := sum_le_sum hv
    _ = ∑ i, ∑ e ∈ (offDiagonal P).filter (fun e => v e = i), vertexRef r (v e) c d :=
        (sum_fiberwise_of_maps_to (fun e _ => mem_univ (v e)) _).symm
    _ = ∑ i, ((offDiagonal P).filter (fun e => v e = i)).card * vertexRef r i c d := by
        refine sum_congr rfl fun i _ => ?_
        rw [sum_congr rfl fun e he => by rw [(mem_filter.1 he).2], sum_const, nsmul_eq_mul]
    _ ≤ ∑ i, (if i = i₀ then 0 else (D : ℝ)) * vertexRef r i c d := by
        refine sum_le_sum fun i _ => ?_
        refine mul_le_mul_of_nonneg_right ?_ (vertexRef_nonneg r hP i c d)
        split_ifs with h
        · subst h
          rw [hcard0]
          simp
        · exact_mod_cast hcard i
    _ = D * (∑ i, vertexRef r i c d - vertexRef r i₀ c d) := by
        rw [mul_sub, mul_sum, ← sum_erase_add _ _ (mem_univ i₀),
          ← sum_erase_add _ _ (mem_univ i₀)]
        simp only [ite_true, zero_mul, add_zero, add_sub_cancel_right]
        refine sum_congr rfl fun i hi => ?_
        simp [ne_of_mem_erase hi]
    _ ≤ _ := by
        have := refMax_le_sum r hP c d i₀ hi₀'
        exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg D)

end B0184
