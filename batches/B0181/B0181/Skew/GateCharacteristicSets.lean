module

public import B0181.Representation.GateTriples
public import B0181.Skew.CharacteristicSets

@[expose] public section

noncomputable section

open B0178

namespace B0181

open Polynomial

theorem linearIndependent_mapEquiv_iff {α β D : Type} [DivisionRing D] (M : Matroid α)
    (e : α ≃ β) {m : ℕ} (w : α → Fin m → D)
    (hw : ∀ I : Set α, M.Indep I ↔ LinearIndependent D (fun i : I => w i)) (I : Set β) :
    (M.mapEquiv e).Indep I ↔ LinearIndependent D (fun i : I => (w ∘ e.symm) i) := by
  rw [Matroid.mapEquiv_indep_iff, hw]
  exact ⟨fun h => LinearIndepOn.comp_of_image h e.symm.injective.injOn,
    fun h => LinearIndepOn.image_of_comp e.symm w h⟩

variable {k : Type} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p]

theorem infinite_additivePolynomialFractionRing {Ω : Type} [Field Ω] [Algebra k Ω] [CharP Ω p]
    [Infinite Ω] : Infinite (additivePolynomialFractionRing k p Ω) := by
  refine Infinite.of_injective (fun n : ℕ => additivePolynomialFractionMap k p Ω
    (additivePolynomialHom k p Ω (monomial n 1))) fun m n h => ?_
  have h1 := additivePolynomialHom_injective (additivePolynomialFractionMap_injective h)
  exact (monomial_left_inj one_ne_zero).1 h1

instance : Infinite (FractionRing (MvPolynomial ℕ k)) := infinite_fractionRing_mvPolynomial k

omit [Fact p.Prime] in
instance : CharP (FractionRing (MvPolynomial ℕ k)) p := charP_fractionRing_mvPolynomial k p

theorem mem_characteristicSets_of_isGateValuation {Λ A M : Type} [Finite Λ] [Finite A]
    [Finite M] [DecidableEq A] [DecidableEq M] {S : GateSystem Λ A M} (hS : S.IsAdmissible)
    {val : Λ → additivePolynomialFractionRing k p (FractionRing (MvPolynomial ℕ k))}
    (hval : IsGateValuation S val) {n : ℕ} (e : GatePoint Λ A M ≃ Fin n) {N : Matroid (Fin n)}
    (hN : N = (matroidOfLines S.lines (GateSystem.isPartialLinearSpace_lines hS)).mapEquiv e) :
    p ∈ algebraicCharacteristicSet N ∧ p ∈ algebraicCharacteristicSet N✶ ∧
      p ∈ flockCharacteristicSet N := by
  have : Infinite (additivePolynomialFractionRing k p (FractionRing (MvPolynomial ℕ k))) :=
    infinite_additivePolynomialFractionRing
  obtain ⟨w, hw⟩ := exists_rows_gateSystem hS hval
  subst hN
  have hE : ((matroidOfLines S.lines (GateSystem.isPartialLinearSpace_lines hS)).mapEquiv e).E =
      Set.univ := by
    rw [Matroid.mapEquiv_ground_eq, matroidOfLines_ground, Set.image_univ, Equiv.range_eq_univ]
  exact mem_characteristicSets_of_linearIndependent _ hE (w ∘ e.symm)
    (linearIndependent_mapEquiv_iff _ e w hw)
    (exists_algebraicIndependent_fractionRing_mvPolynomial k)

end B0181
