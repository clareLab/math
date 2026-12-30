module

public import B0191.Hyperlinear.FiniteRepresentations
public import B0191.Thompson.Obstruction

public section

namespace B0191

open Statements

universe u v w

variable {P : Type u} [Group P] {H : Subgroup P}

theorem exists_trivial_image (hH : IsInfranormal H)
    (h : ¬ (Subgroup.centralizer (H : Set P)).Normal) :
    ∃ b : P, b ≠ 1 ∧ ∀ (k : Type v) [Field k] (R : Type w) [Ring R]
      [Algebra k R] [FiniteDimensional k R] (f : P →* Rˣ), f b = 1 := by
  obtain ⟨t, z, a, ht, hz, ha, he⟩ := exists_noncommuting_conjugate hH h
  refine ⟨a * (t * z * t⁻¹) * (t * z * t⁻¹ * a)⁻¹,
    fun hb => he (mul_inv_eq_one.mp hb), ?_⟩
  intro k _ R _ _ _ f
  rw [map_mul, map_inv, mul_inv_eq_one]
  exact map_conjugate_commutes k f ht hz ha

theorem normal_centralizer_of_representations (hH : IsInfranormal H)
    (h : ∀ b : P, b ≠ 1 → ∃ (k : Type v) (_ : Field k) (n : ℕ)
      (f : P →* GL (Fin n) k), f b ≠ 1) : (Subgroup.centralizer (H : Set P)).Normal := by
  by_contra hn
  obtain ⟨b, hb, he⟩ := exists_trivial_image.{u,v,v} hH hn
  obtain ⟨k, _, n, f, hf⟩ := h b hb
  exact hf (he k _ f)

theorem thompson_trivial_image (K : Type) [CommRing K] [Nontrivial K] :
    ∃ b : B0062.Statements.EL 3 (MonoidAlgebra K thompsonV), b ≠ 1 ∧
      ∀ (k : Type v) [Field k] (n : ℕ)
        (f : B0062.Statements.EL 3 (MonoidAlgebra K thompsonV) →* GL (Fin n) k), f b = 1 := by
  obtain ⟨b, hb, he⟩ := exists_trivial_image.{0,v,v} (isInfranormal_half K)
    (centralizer_not_normal K)
  exact ⟨b, hb, fun k _ n f => he k _ f⟩

end B0191
