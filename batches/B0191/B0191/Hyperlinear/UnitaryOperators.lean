module

public import B0191.Hyperlinear.CovarianceTransfer

@[expose] public section

namespace B0191

noncomputable section

open scoped ComplexOrder

open Filter Topology

variable {d : ℕ}

theorem leftMatrix_unitary (u : UnitaryMatrix d) :
    leftMatrix u.val ∈ Matrix.unitaryGroup (Fin (d * d)) ℂ := by
  constructor
  · apply eq_of_applyToFamily_eq
    intro X
    rw [← leftMatrix_star, applyToFamily_comp, applyToFamily_leftMatrix, applyToFamily_leftMatrix,
      applyToFamily_one]
    funext i
    rw [← mul_assoc, u.property.1, one_mul]
  · apply eq_of_applyToFamily_eq
    intro X
    rw [← leftMatrix_star, applyToFamily_comp, applyToFamily_leftMatrix, applyToFamily_leftMatrix,
      applyToFamily_one]
    funext i
    rw [← mul_assoc, u.property.2, one_mul]

namespace MaximizingFamily

variable {G : Type} [Group G] {U : UnitaryModel G} {H : Subgroup G}
  (M : MaximizingFamily U H)

def leftAction (u : UnitarySequence U.size) : UnitarySequence (operatorSize U) :=
  fun n => ⟨leftMatrix (u n).val, leftMatrix_unitary (u n)⟩

theorem commutes_of_invariant (u : UnitarySequence (operatorSize U))
    (hc : ∀ n, IsContractiveFamily (applyToFamily (u n).val (M.X n)))
    (hi : U.PreservesFamily H (fun n => applyToFamily (u n).val (M.X n))) :
    M.Commutes u := by
  let L (n) (_ : Unit) := (u n).val
  have hq (n) : (1 - ∑ j, star (L n j) * L n j).PosSemidef := by
    rw [Fintype.sum_unique, show star (L n ()) * L n () = 1 from (u n).property.1, sub_self]
    exact Matrix.PosSemidef.zero
  have hp (n) : (1 - ∑ j, L n j * star (L n j)).PosSemidef := by
    rw [Fintype.sum_unique, show L n () * star (L n ()) = 1 from (u n).property.2, sub_self]
    exact Matrix.PosSemidef.zero
  have he (n) : familyCovariance (applyToFamily (u n).val (M.X n)) =
      ∑ j, L n j * familyCovariance (M.X n) * star (L n j) := by
    rw [familyCovariance_applyToFamily, Fintype.sum_unique]
  have hm : Tendsto (fun n => ‖familyVector (applyToFamily (u n).val (M.X n))‖ ^ 2)
      (hyperfilter ℕ) (𝓝 1) := by
    simp only [applyToFamily_unitary]
    exact M.mass
  have ht := M.energy_tendsto L hq hp he hc hi hm
  simp only [Fintype.sum_unique] at ht
  have hn n : 0 ≤ M.c n * U.size n := mul_nonneg (M.positive n).le (Nat.cast_nonneg _)
  exact squeeze_zero (fun n => div_nonneg (Spectral.hilbertSchmidtSq_nonneg _) (hn n))
    (fun _ => le_add_of_nonneg_right (sq_nonneg _)) ht

theorem commutes_conjugation {t : G} (ht : ∀ a ∈ H, t * a * t⁻¹ ∈ H) :
    M.Commutes (conjugation U t) := by
  have he (n : ℕ) : (((conjugation U t)⁻¹) n).val = conjugationMatrix (U.unitary n t)⁻¹ :=
    conjugationMatrix_star (U.unitary n t)
  have hh : M.Commutes (conjugation U t)⁻¹ := by
    apply M.commutes_of_invariant
    · intro n
      rw [he, applyToFamily_conjugationMatrix]
      exact M.conjugate_contractive t n
    · simp only [he, applyToFamily_conjugationMatrix]
      exact U.preservesFamily_inv_conjugate M.contractive M.invariant ht
  simpa only [inv_inv] using hh.inv

end MaximizingFamily

end

end B0191
