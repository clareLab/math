module

public import B0191.Statements.Groups
public import Mathlib.GroupTheory.Subgroup.Centralizer

@[expose] public section

namespace B0191

open Statements

variable {P : Type*} [Group P] {H : Subgroup P}

theorem inv_conj_mem_centralizer {t z : P}
    (ht : ∀ h ∈ H, t * h * t⁻¹ ∈ H) (hz : z ∈ Subgroup.centralizer (H : Set P)) :
    t⁻¹ * z * t ∈ Subgroup.centralizer (H : Set P) := by
  apply Subgroup.mem_centralizer_iff.mpr
  intro h hh
  have he := Subgroup.mem_centralizer_iff.mp hz (t * h * t⁻¹) (ht h hh)
  have he' := congrArg (fun x => t⁻¹ * x * t) he
  simpa only [mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one] using he'

theorem normal_centralizer_of_conj (hH : IsInfranormal H)
    (h : ∀ t : P, (∀ a ∈ H, t * a * t⁻¹ ∈ H) →
      ∀ z ∈ Subgroup.centralizer (H : Set P), t * z * t⁻¹ ∈ Subgroup.centralizer (H : Set P)) :
    (Subgroup.centralizer (H : Set P)).Normal := by
  let C := Subgroup.centralizer (H : Set P)
  have ht : (⊤ : Subgroup P) ≤ Subgroup.normalizer C := by
    rw [← hH]
    rw [Subgroup.closure_le]
    intro t ht
    apply Subgroup.mem_normalizer_iff.mpr
    intro x
    refine ⟨h t ht x, fun hx => ?_⟩
    have hh := inv_conj_mem_centralizer (H := H) ht hx
    simpa [mul_assoc] using hh
  constructor
  intro z hz t
  exact (Subgroup.mem_normalizer_iff.mp (ht (Subgroup.mem_top t)) z).mp hz

theorem exists_noncommuting_conjugate (hH : IsInfranormal H)
    (h : ¬ (Subgroup.centralizer (H : Set P)).Normal) :
    ∃ (t z a : P), (∀ x ∈ H, t * x * t⁻¹ ∈ H) ∧ z ∈ Subgroup.centralizer (H : Set P) ∧
      a ∈ H ∧ a * (t * z * t⁻¹) ≠ t * z * t⁻¹ * a := by
  by_contra ht
  apply h
  apply normal_centralizer_of_conj hH
  intro t he z hz
  apply Subgroup.mem_centralizer_iff.mpr
  intro a ha
  exact Classical.byContradiction fun hn => ht ⟨t, z, a, he, hz, ha, hn⟩

theorem normal_centralizer_of_finite (hH : IsInfranormal H)
    [Finite (Subgroup.centralizer (H : Set P))] :
    (Subgroup.centralizer (H : Set P)).Normal := by
  apply normal_centralizer_of_conj hH
  intro t ht z hz
  let C := Subgroup.centralizer (H : Set P)
  let f : C → C := fun x => ⟨t⁻¹ * x.val * t, inv_conj_mem_centralizer ht x.property⟩
  have hf : Function.Injective f := by
    intro x y he
    exact Subtype.ext (mul_left_cancel (mul_right_cancel (congrArg Subtype.val he)))
  obtain ⟨y, hy⟩ := Finite.surjective_of_injective hf ⟨z, hz⟩
  have he : t⁻¹ * y.val * t = z := congrArg Subtype.val hy
  rw [← he]
  simp [mul_assoc]

end B0191
