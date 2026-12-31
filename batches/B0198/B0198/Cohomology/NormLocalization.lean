module

public import B0198.Cohomology.BinaryNormForm
public import B0198.Cohomology.FactorLocalization
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

public section

namespace B0198.Cohomology

open IntermediateField

variable {K L : Type} [Field K] [Field L] [Algebra K L] [Normal K L]
  {J : Subgroup Gal(L/K)} {u : L}

omit [Normal K L] in
theorem split_norm (h2 : (2 : L) ≠ 0) (hu : u ≠ 0) (he : u ∈ fixedField J)
    {b : L} (hb : b ∈ fixedField J) : NormForm J (u ^ 2) b := by
  refine ⟨(b + 1) / 2, (b - 1) / (2 * u), ?_, ?_, ?_⟩
  · exact div_mem (add_mem hb (one_mem _)) (by norm_num)
  · exact div_mem (sub_mem hb (one_mem _)) (mul_mem (by norm_num) he)
  · field_simp
    ring

theorem norm_of_factor_boundary (h2 : (2 : L) ≠ 0) (ho : IsOpen (J : Set Gal(L/K)))
    (hu : IsQuadraticGenerator J ⊤ u) {x : (unitsModule K L).A}
    (hx : (unitsModule K L).Invariants ⊤ x)
    (hb : IsBoundary ((unitsModule K L).factorSet J x))
    (hi : ∀ τ, τ ∉ J → J.index = 2) :
    NormForm (⊤ : Subgroup Gal(L/K)) (u ^ 2) (unitValue (K := K) (L := L) x) := by
  by_cases h : ∀ τ, τ ∈ J
  · exact split_norm h2 hu.1 ((mem_fixedField_iff _ _).mpr
      (fun g _ => hu.2.1 g (h g))) (unit_fixed hx)
  obtain ⟨τ, ht⟩ := not_forall.mp h
  have ht' := hi τ ht
  obtain ⟨y, hy, e⟩ := ((quadraticNorm K L J ho ht' τ ht x hx).2.mp hb)
  have he : J.relIndex ⊤ = 2 := by rw [Subgroup.relIndex_top_right, ht']
  apply (binaryNormForm K L h2 J ⊤ le_top he u hu τ trivial ht _ x.toMul.ne_zero).mp
  refine ⟨_, unit_fixed hy, ?_⟩
  exact congrArg (unitValue (K := K) (L := L)) e

variable {k l : Type} [Field k] [Field l] [Algebra k l] [Normal k l]
  (r : Localization (unitsModule K L) (unitsModule k l)) (f : L →+* l)

theorem local_generator {H : Subgroup Gal(L/K)} (hr : ∀ g, r.res g ∈ H)
    (hf : ∀ x, unitValue (K := k) (L := l) (r.incl x) =
      f (unitValue (K := K) (L := L) x)) (hu : IsQuadraticGenerator J H u) :
    IsQuadraticGenerator (J.comap r.res) ⊤ (f u) := by
  let x : (unitsModule K L).A := Additive.ofMul (Units.mk0 u hu.1)
  let ρ : Gal(l/k) → Gal(L/K) := fun g => r.res g
  have e (g : Gal(l/k)) : g (f u) = f (ρ g u) := by
    change g (f (unitValue (K := K) (L := L) x)) = _
    rw [← hf]
    have a := congrArg (unitValue (K := k) (L := l)) (r.equivariant g x).symm
    rw [hf] at a
    exact a
  refine ⟨(map_ne_zero_iff f f.injective).mpr hu.1, fun g hg => ?_, fun g _ hg => ?_⟩
  · rw [e, hu.2.1 (ρ g) hg]
  · rw [e, hu.2.2 (ρ g) (hr g) hg, map_neg]

end B0198.Cohomology
