module

public import B0155.Chain.Rates

@[expose] public section

namespace B0155

open Matrix Finset

noncomputable section

variable {S S' : Type} [Fintype S] [DecidableEq S] [Fintype S'] [DecidableEq S']

theorem pow_apply_equiv {A : Matrix S S ℝ} {B : Matrix S' S' ℝ} (e : S ≃ S')
    (h : ∀ x y, B (e x) (e y) = A x y) (m : ℕ) (x y : S) :
    (B ^ m) (e x) (e y) = (A ^ m) x y := by
  induction m generalizing y with
  | zero => simp [Matrix.one_apply]
  | succ m ih =>
    rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply, ← e.sum_comp]
    exact Finset.sum_congr rfl fun z _ => by rw [ih, h]

theorem exp_apply_equiv {A : Matrix S S ℝ} {B : Matrix S' S' ℝ} (e : S ≃ S')
    (h : ∀ x y, B (e x) (e y) = A x y) (x y : S) :
    NormedSpace.exp B (e x) (e y) = NormedSpace.exp A x y :=
  (exp_hasSum_apply B (e x) (e y)).unique ((exp_hasSum_apply A x y).congr_fun fun m => by
    rw [Matrix.smul_apply, Matrix.smul_apply, pow_apply_equiv e h])

theorem generator_apply_equiv {q : S → S → ℝ} {q' : S' → S' → ℝ} (e : S ≃ S')
    (h : ∀ x y, q' (e x) (e y) = q x y) (x y : S) :
    generator q' (e x) (e y) = generator q x y := by
  have hs : ∑ r ∈ univ.erase (e x), q' (e x) r = ∑ r ∈ univ.erase x, q x r := by
    rw [Finset.sum_erase_eq_sub (mem_univ _), Finset.sum_erase_eq_sub (mem_univ _), ← e.sum_comp]
    simp only [h]
  simp only [generator, e.injective.eq_iff, hs, h]

theorem transitionMatrix_apply_equiv {q : S → S → ℝ} {q' : S' → S' → ℝ} (e : S ≃ S')
    (h : ∀ x y, q' (e x) (e y) = q x y) (t : ℝ) (x y : S) :
    transitionMatrix (generator q') t (e x) (e y) = transitionMatrix (generator q) t x y := by
  unfold transitionMatrix
  refine exp_apply_equiv e (fun x y => ?_) x y
  rw [Matrix.smul_apply, Matrix.smul_apply, generator_apply_equiv e h]

theorem totalVariation_row_equiv {q : S → S → ℝ} {q' : S' → S' → ℝ} (e : S ≃ S')
    (h : ∀ x y, q' (e x) (e y) = q x y) (t : ℝ) (x : S) :
    totalVariation (transitionMatrix (generator q') t (e x))
        (fun _ => 1 / (Fintype.card S' : ℝ)) =
      totalVariation (transitionMatrix (generator q) t x) (fun _ => 1 / (Fintype.card S : ℝ)) := by
  unfold totalVariation
  rw [← e.sum_comp, Fintype.card_congr e]
  simp only [transitionMatrix_apply_equiv e h]

theorem worstCaseDistance_equiv {q : S → S → ℝ} {q' : S' → S' → ℝ} (e : S ≃ S')
    (h : ∀ x y, q' (e x) (e y) = q x y) (t : ℝ) :
    worstCaseDistance (generator q') t = worstCaseDistance (generator q) t := by
  unfold worstCaseDistance
  rw [← e.iSup_comp]
  simp only [totalVariation_row_equiv e h]

theorem mixingTime_equiv {q : S → S → ℝ} {q' : S' → S' → ℝ} (e : S ≃ S')
    (h : ∀ x y, q' (e x) (e y) = q x y) (ε : ℝ) :
    mixingTime (generator q') ε = mixingTime (generator q) ε := by
  unfold mixingTime
  simp only [worstCaseDistance_equiv e h]

theorem worstCaseDistance_eq_of_transitive {q : S → S → ℝ} (x₀ : S)
    (htrans : ∀ x, ∃ e : S ≃ S, e x₀ = x ∧ ∀ y z, q (e y) (e z) = q y z) (t : ℝ) :
    worstCaseDistance (generator q) t =
      totalVariation (transitionMatrix (generator q) t x₀) (fun _ => 1 / (Fintype.card S : ℝ)) := by
  refine worstCaseDistance_eq_of_forall x₀ fun x => ?_
  obtain ⟨e, rfl, he⟩ := htrans x
  exact totalVariation_row_equiv e he t x₀

end

end B0155
