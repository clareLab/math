module

public import B0074.Solutions

@[expose] public section

namespace B0074

open Statements

theorem not_exists_solution_of_not_dvd {n k m : ℕ} (t h : Fin k → Fin n) (b : Fin n → ℤ)
    (hb : ¬ (m : ℤ) ∣ ∑ v, b v) :
    ¬ ∃ x : Fin k → ZMod m, ∀ v, ∑ e, (incidence t h v e : ZMod m) * x e = b v := by
  rintro ⟨x, hx⟩
  apply hb
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sum]
  calc ∑ v, ((b v : ℤ) : ZMod m) = ∑ v, ∑ e, (incidence t h v e : ZMod m) * x e :=
        Finset.sum_congr rfl fun v _ => (hx v).symm
    _ = ∑ e, (∑ v, (incidence t h v e : ZMod m)) * x e := by
        rw [Finset.sum_comm]
        simp only [Finset.sum_mul]
    _ = 0 := by simp [← Int.cast_sum, sum_incidence]

theorem petersen_isSimple : IsSimple petersenTail petersenHead := by
  unfold IsSimple
  decide

theorem petersen_triangleFree : TriangleFree petersenTail petersenHead := by
  unfold TriangleFree Adjacent
  decide

theorem petersen_three_le_degree : ∀ v, 3 ≤ degree petersenTail petersenHead v := by
  decide

theorem petersen_prism_operator_solutions : PetersenPrismOperatorSolutions := by
  intro σ m hm b
  refine ⟨fun hb => ?_, prism_operator_solutions 10 15 petersenTail petersenHead
    petersen_isSimple petersen_triangleFree petersen_three_le_degree σ m hm b⟩
  unfold prismIncidence
  exact not_exists_solution_of_not_dvd _ _ b hb

end B0074
