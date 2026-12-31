module

public import B0198.Arithmetic.SUnitRank
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.RingTheory.Norm.Transitivity

@[expose] public section

namespace B0198.Arithmetic

open NumberField Finset
open scoped Classical

variable {K L : Type*} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
variable [IsGalois K L]

theorem exists_conjugation (h : Module.finrank K L = 2) :
    ∃ σ : Gal(L/K), σ ≠ 1 ∧ ∀ τ : Gal(L/K), τ = 1 ∨ τ = σ := by
  obtain ⟨σ, hσ, hu⟩ := (Nat.card_eq_two_iff' (1 : Gal(L/K))).mp
    ((IsGalois.card_aut_eq_finrank K L).trans h)
  exact ⟨σ, hσ, fun τ => or_iff_not_imp_left.mpr (hu τ)⟩

variable {σ : Gal(L/K)} (hσ : σ ≠ 1) (hu : ∀ τ : Gal(L/K), τ = 1 ∨ τ = σ)

include hu in
theorem fixed_iff (x : L) : σ x = x ↔ ∃ t : K, algebraMap K L t = x := by
  change _ ↔ x ∈ Set.range (algebraMap K L)
  rw [IsGalois.mem_range_algebraMap_iff_fixed]
  exact ⟨fun h τ => by rcases hu τ with rfl | rfl <;> first | rfl | exact h, fun h => h σ⟩

omit [FiniteDimensional K L] [IsGalois K L] in
include hσ hu in
theorem conjugation_sq (x : L) : σ (σ x) = x := by
  have he : σ * σ = 1 := (hu _).resolve_right (fun e => hσ (mul_left_cancel
    (e.trans (mul_one σ).symm)))
  change (σ * σ) x = x
  rw [he]
  rfl

include hσ hu in
theorem norm_conjugate (x : L) : algebraMap K L (Algebra.norm K x) = x * σ x := by
  have he : (univ : Finset Gal(L/K)) = {1, σ} := by
    ext τ
    simp only [mem_univ, mem_insert, mem_singleton, true_iff]
    exact hu τ
  rw [Algebra.norm_eq_prod_automorphisms, he, prod_insert
    (show (1 : Gal(L/K)) ∉ ({σ} : Finset _) by simpa using hσ.symm), prod_singleton]
  rfl

include hu in
theorem conjugation_root {a : K} (ha : ¬ IsSquare a) {z : L}
    (hz : algebraMap K L a = z * z) : σ z = -z := by
  have he : σ z ^ 2 = z ^ 2 := by rw [← map_pow, sq, ← hz, σ.commutes]
  refine (sq_eq_sq_iff_eq_or_eq_neg.mp he).resolve_left fun h => ?_
  obtain ⟨x, rfl⟩ := (fixed_iff hu z).mp h
  exact ha ⟨x, (algebraMap K L).injective (hz.trans (map_mul _ _ _).symm)⟩

include hσ hu in
theorem exists_conjugate_quotient {a : Kˣ} (ha : ¬ IsSquare a.val)
    (hs : IsSquare (algebraMap K L a.val)) (x : Lˣ) (hx : Algebra.norm K x.val = 1) :
    ∃ y : Lˣ, x.val * σ y.val = y.val := by
  by_cases h : 1 + x.val = 0
  · obtain ⟨z, hz⟩ := hs
    have hz0 : z ≠ 0 := by
      intro he
      simp [he, a.ne_zero] at hz
    refine ⟨Units.mk0 z hz0, ?_⟩
    rw [Units.val_mk0, conjugation_root hu ha hz, show x.val = -1 from by linear_combination h]
    ring
  refine ⟨Units.mk0 (1 + x.val) h, ?_⟩
  rw [Units.val_mk0, map_add, map_one, mul_add, mul_one, ← norm_conjugate hσ hu,
    hx, map_one, add_comm]

end B0198.Arithmetic
