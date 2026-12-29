module

public import B0183.ProP.CosetMatrix

@[expose] public section

open B0176

noncomputable section

namespace B0183

open MonoidAlgebra

universe u v w z t

variable {G : Type v} [Group G] {H : Type w} [Group H] [Finite H]
  {R : Type u} [CommRing R] {q : ℕ} (f : H →* G) (r : Fin q → G)

def cosetProjection (i j : Fin q) : MonoidAlgebra R G →+ MonoidAlgebra R H where
  toFun := cosetEntry f r i j
  map_zero' := by
    apply coeff_injective
    ext x
    rfl
  map_add' _ _ := by
    apply coeff_injective
    ext x
    rfl

theorem cosetProjection_single (he : Function.Bijective (cosetMap f r))
    (i j l : Fin q) (h : H) (s : R) :
    cosetProjection f r i j (single (r l * f h * (r j)⁻¹) s) =
      if l = i then single h s else 0 := by
  classical
  apply coeff_injective
  ext x
  have hh : r l * f h * (r j)⁻¹ = r i * f x * (r j)⁻¹ ↔ l = i ∧ h = x := by
    rw [mul_right_cancel_iff]
    exact (he.injective.eq_iff (a := (l, h)) (b := (i, x))).trans (by simp)
  change (cosetEntry f r i j _).coeff x = _
  rw [coeff_cosetEntry, coeff_single, Finsupp.single_apply, hh]
  by_cases hi : l = i <;> simp [hi, Finsupp.single_apply]

variable {G' : Type z} [Group G'] {H' : Type t} [Group H'] [Finite H']
  (f' : H' →* G') (r' : Fin q → G') (π : G →* G') (τ : H →* H')

theorem cosetProjection_map (he : Function.Bijective (cosetMap f r))
    (he' : Function.Bijective (cosetMap f' r')) (hf : ∀ h, π (f h) = f' (τ h))
    (hr : ∀ i, π (r i) = r' i) (i j : Fin q) (x : MonoidAlgebra R G) :
    mapDomainAlgHom R R τ (cosetProjection f r i j x) =
      cosetProjection f' r' i j (mapDomainAlgHom R R π x) := by
  classical
  rw [← sum_coeff_single x, Finsupp.sum, map_sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  obtain ⟨⟨l, h⟩, h1⟩ := he.surjective (g * r j)
  have heq : g = r l * f h * (r j)⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq]
    exact h1.symm
  rw [heq]
  simp only [cosetProjection_single f r he, mapDomainAlgHom_apply, mapDomain_single,
    map_mul, map_inv, hr, hf, cosetProjection_single f' r' he']
  split <;> simp

end B0183
