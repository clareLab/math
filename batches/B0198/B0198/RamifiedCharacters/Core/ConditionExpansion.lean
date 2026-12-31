module

public import B0198.RamifiedCharacters.Core.CharacterExpansion

public section

namespace B0198.Moment

open scoped Classical in
theorem card_conditions_mul_prod {ι α : Type} (P : Finset ι) (A : Finset α) {V : ι → Type}
    [∀ i, AddCommGroup (V i)] [∀ i, Module (ZMod 2) (V i)] [∀ i, Fintype (V i →+ ZMod 2)]
    (H : ∀ i, AddSubgroup (V i)) (f : ∀ i, α → V i) :
    ((A.filter fun m => ∀ i ∈ P, f i m ∈ H i).card : ℝ) *
        ∏ i ∈ P, ((Finset.univ.filter fun l : V i →+ ZMod 2 => ∀ h ∈ H i, l h = 0).card : ℝ) =
      ∑ m ∈ A, ∏ i ∈ P, ∑ l ∈ Finset.univ.filter (fun l : V i →+ ZMod 2 => ∀ h ∈ H i, l h = 0),
        (if l (f i m) = 0 then (1 : ℝ) else -1) := by
  have h₁ : ∀ m, (∏ i ∈ P, ∑ l ∈ Finset.univ.filter
      (fun l : V i →+ ZMod 2 => ∀ h ∈ H i, l h = 0), (if l (f i m) = 0 then (1 : ℝ) else -1)) =
      if ∀ i ∈ P, f i m ∈ H i then
        ∏ i ∈ P, ((Finset.univ.filter fun l : V i →+ ZMod 2 => ∀ h ∈ H i, l h = 0).card : ℝ)
      else 0 := fun m => by
    rw [Finset.prod_congr rfl fun i _ => sum_sign_annihilator (H i) (f i m)]
    exact Finset.prod_ite_zero
  rw [Finset.sum_congr rfl fun m _ => h₁ m, Finset.sum_ite, Finset.sum_const_zero, add_zero,
    Finset.sum_const, nsmul_eq_mul]

end B0198.Moment
