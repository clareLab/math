module

public import B0201.Tensor
public import B0184.Finite.Chain
public import B0184.Cost.Stabilization

@[expose] public section

noncomputable section

namespace B0201

open B0184 Finset Real Classical

variable {A B : Type} [Fintype A] [Fintype B] {P : Table A B}

def transposeExtension (r : Extension P) (Q : Table B A) (h : ∀ z, Q z = P (z.2, z.1)) :
    Extension Q where
  Ω := r.Ω
  μ := r.μ
  isLaw := r.isLaw
  X := r.Y
  Y := r.X
  C := r.C
  D := r.D
  marginal := by
    funext z
    rw [h, ← congrFun r.marginal (z.2, z.1)]
    exact law_eq_of_iff r.μ fun i => by simp only [Prod.ext_iff]; tauto

omit [Fintype A] [Fintype B] in
theorem transposeExtension_costT (r : Extension P) (Q : Table B A)
    (h : ∀ z, Q z = P (z.2, z.1)) : (transposeExtension r Q h).costT = r.costT := by
  change condMutualInfo r.μ r.Y r.X r.C + condMutualInfo r.μ r.Y r.X r.D + mutualInfo r.μ r.C r.D =
    condMutualInfo r.μ r.X r.Y r.C + condMutualInfo r.μ r.X r.Y r.D + mutualInfo r.μ r.C r.D
  rw [condInfo_comm r.isLaw r.Y r.X r.C, condInfo_comm r.isLaw r.Y r.X r.D]

omit [Fintype A] [Fintype B] in
theorem power_transpose (P : Table A B) (n : ℕ) (z : (Fin n → B) × (Fin n → A)) :
    power (transpose P) n z = power P n (z.2, z.1) := rfl

theorem isLaw_transpose' (hP : IsLaw P) : IsLaw (transpose P) :=
  ⟨fun z => hP.1 _, by
    rw [show (∑ z, transpose P z) = ∑ z, P ((Equiv.prodComm B A) z) from rfl,
      Equiv.sum_comp, hP.2]⟩

theorem row_le_costT (hP : IsLaw P) (n : ℕ) (r : Extension (power P n)) :
    (n : ℝ) * rowCopyBound P ≤ r.costT := by
  rw [← rowCopyBound_power hP n]
  obtain ⟨Q, hQ, h⟩ := exists_copyCoupling_le r
  exact (rowCopyBound_le hQ).trans h

theorem col_le_costT (hP : IsLaw P) (n : ℕ) (r : Extension (power P n)) :
    (n : ℝ) * colCopyBound P ≤ r.costT := by
  rw [← transposeExtension_costT r (power (transpose P) n) (power_transpose P n)]
  exact row_le_costT (isLaw_transpose' hP) n _

theorem max_le_costT (hP : IsLaw P) (n : ℕ) (r : Extension (power P n)) :
    (n : ℝ) * max (rowCopyBound P) (colCopyBound P) ≤ r.costT := by
  rcases le_total (rowCopyBound P) (colCopyBound P) with h | h
  · rw [max_eq_right h]
    exact col_le_costT hP n r
  · rw [max_eq_left h]
    exact row_le_costT hP n r

theorem le_Tinf_of_costT (hP : IsLaw P) {c : ℝ}
    (h : ∀ n : ℕ, 0 < n → ∀ r : Extension (power P n), (n : ℝ) * c ≤ r.costT) :
    c ≤ Tinf P := by
  refine le_Tinf P fun n hn => ?_
  have := nonempty_extension (isLaw_power hP n)
  have hT : (n : ℝ) * c ≤ T (power P n) := le_T fun r => h n hn r
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [rate, le_div_iff₀ hn', mul_comm]
  exact hT

omit [Fintype A] [Fintype B] in
theorem le_sum_of_mem_stabilizedRegion {c : ℝ}
    (h : ∀ n : ℕ, 0 < n → ∀ r : Extension (power P n), (n : ℝ) * c ≤ r.costT) :
    ∀ v ∈ stabilizedRegion P, c ≤ v 0 + v 1 + v 2 := by
  have hc : ∀ t : ℝ, IsClosed {v : Point | t ≤ v 0 + v 1 + v 2} := fun t =>
    isClosed_le continuous_const (by fun_prop)
  have hu : (⋃ n : ℕ, (fun v : Point => ((n : ℝ) + 1)⁻¹ • v) ''
      ingletonRegion (power P (n + 1))) ⊆ {v : Point | c ≤ v 0 + v 1 + v 2} := by
    refine Set.iUnion_subset fun n => ?_
    rintro _ ⟨w, hw, rfl⟩
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hw' : w ∈ {v : Point | ((n : ℝ) + 1) * c ≤ v 0 + v 1 + v 2} := by
      refine closure_minimal ?_ (hc _) hw
      rintro _ ⟨r, rfl⟩
      have := h (n + 1) n.succ_pos r
      push_cast at this
      simpa [Extension.costT] using this
    simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul] at hw' ⊢
    rw [← mul_add, ← mul_add, inv_mul_eq_div, le_div_iff₀ hn, mul_comm]
    exact hw'
  exact fun v hv => closure_minimal hu (hc c) hv

theorem stabilized_copy_bound :
  ∀ {A B : Type} [Fintype A] [Fintype B] (P : Table A B), IsLaw P →
    (∀ n : ℕ, 0 < n → ∀ r : Extension (power P n),
      (n : ℝ) * max (rowCopyBound P) (colCopyBound P) ≤ r.costT) ∧
    max (rowCopyBound P) (colCopyBound P) ≤ Tinf P ∧ Tinf P ≤ T P ∧
    ∀ v ∈ stabilizedRegion P, max (rowCopyBound P) (colCopyBound P) ≤ v 0 + v 1 + v 2 := by
  intro A B _ _ P hP
  have h := fun n (_ : 0 < n) r => max_le_costT (P := P) hP n r
  exact ⟨h, le_Tinf_of_costT hP h, Tinf_le_T P, le_sum_of_mem_stabilizedRegion h⟩

end B0201
