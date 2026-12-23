module

public import B0057.AffineInvariant.Extension
public import B0057.BinomialValuation

@[expose] public section

namespace B0057

open Finset Function Statements
open scoped BigOperators

section Product

variable {V A : Type*} [AddCommGroup V] [CommRing A]

theorem isNonclassicalPoly_mul : ∀ (n d₁ d₂ : ℕ), d₁ + d₂ = n → ∀ {f g : V → A},
    IsNonclassicalPoly d₁ f → IsNonclassicalPoly d₂ g →
      IsNonclassicalPoly (d₁ + d₂) (fun x => f x * g x) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro d₁ d₂ hn f g hf hg
  rcases Nat.eq_zero_or_pos d₁ with h1 | h1
  · subst h1
    have hc : ∀ x, f x = f 0 := fun x => eq_of_isNonclassicalPoly_zero hf x 0
    have := hg.comp_hom (AddMonoidHom.mulLeft (f 0))
    simpa [hc] using this
  rcases Nat.eq_zero_or_pos d₂ with h2 | h2
  · subst h2
    have hc : ∀ x, g x = g 0 := fun x => eq_of_isNonclassicalPoly_zero hg x 0
    have := hf.comp_hom (AddMonoidHom.mulRight (g 0))
    simpa [hc] using this
  obtain ⟨e₁, rfl⟩ : ∃ e, d₁ = e + 1 := ⟨d₁ - 1, by omega⟩
  obtain ⟨e₂, rfl⟩ : ∃ e, d₂ = e + 1 := ⟨d₂ - 1, by omega⟩
  rw [show e₁ + 1 + (e₂ + 1) = (e₁ + e₂ + 1) + 1 by ring, isNonclassicalPoly_succ_iff]
  intro v
  have hf' := (isNonclassicalPoly_succ_iff f).1 hf v
  have hg' := (isNonclassicalPoly_succ_iff g).1 hg v
  have hgv : IsNonclassicalPoly (e₂ + 1) (fun x => g (x + v)) := by
    simpa using hg.comp_add (AddMonoidHom.id V) v
  have h1 := ih (e₁ + (e₂ + 1)) (by omega) e₁ (e₂ + 1) rfl hf' hgv
  have h2 := ih ((e₁ + 1) + e₂) (by omega) (e₁ + 1) e₂ rfl hf hg'
  have e : fwdDiff v (fun x => f x * g x) =
      fun x => fwdDiff v f x * g (x + v) + f x * fwdDiff v g x := by
    funext x
    simp only [fwdDiff]
    ring
  rw [e]
  rw [show e₁ + (e₂ + 1) = e₁ + e₂ + 1 by ring] at h1
  rw [show e₁ + 1 + e₂ = e₁ + e₂ + 1 by ring] at h2
  exact h1.add h2

theorem isNonclassicalPoly_prod_hom {j : ℕ} (L : Fin j → V →+ A) :
    IsNonclassicalPoly j (fun x => ∏ i, L i x) := by
  induction j with
  | zero => simpa using isNonclassicalPoly_const 0 (1 : A)
  | succ j ih =>
    have h := isNonclassicalPoly_mul _ 1 j rfl (isNonclassicalPoly_hom (L 0))
      (ih (fun i => L i.succ))
    rw [add_comm] at h
    simpa [Fin.prod_univ_succ] using h

theorem cubeDiff_prod_unit {q j : ℕ} (f : Fin j → ZMod q → A) :
    cubeDiff (fun u : Fin j → ZMod q => ∏ i, f i (u i)) (fun i => Pi.single i 1) 0 =
      ∏ i, (f i 1 - f i 0) := by
  have hpt : ∀ S : Finset (Fin j), (0 + ∑ i ∈ S, Pi.single i (1 : ZMod q) : Fin j → ZMod q) =
      fun i => if i ∈ S then 1 else 0 := by
    intro S
    funext i
    rw [zero_add, sum_single_one_apply]
  simp only [cubeDiff, hpt]
  rw [show (∏ i, (f i 1 - f i 0)) = ∏ i, (f i 1 + -f i 0) by simp [sub_eq_add_neg],
    prod_add, ← powerset_univ]
  refine sum_congr rfl fun S _ => ?_
  rw [zsmul_eq_mul, prod_neg]
  have h1 : ∏ i, f i (if i ∈ S then 1 else 0) =
      (∏ i ∈ S, f i 1) * ∏ i ∈ univ \ S, f i 0 := by
    rw [← prod_mul_prod_compl S]
    congr 1
    · exact prod_congr rfl fun i hi => by rw [ite_eq_left hi]
    · rw [compl_eq_univ_sdiff]
      exact prod_congr rfl fun i hi => by rw [ite_eq_right (mem_sdiff.1 hi).2]
  rw [h1, card_sdiff_of_subset (subset_univ S), card_univ, Fintype.card_fin]
  push_cast
  ring

end Product

end B0057
