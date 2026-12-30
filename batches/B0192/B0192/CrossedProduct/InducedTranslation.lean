module

public import B0192.CrossedProduct.GroupAlgebra
public import B0192.CrossedProduct.InducedModule

@[expose] public section

namespace B0192

universe u

variable {G k : Type u} [Group G] [Field k] (H : Subgroup G)
  {Q I ι V : Type*} [Group Q] [AddCommGroup V] [Module k V]

noncomputable def rightRepresentative (x : G ⧸ H) : G := x.out⁻¹

noncomputable def rightTranslate (g : G) (x : G ⧸ H) : G ⧸ H :=
  ↑((rightRepresentative H x * g)⁻¹)

noncomputable def schreierGenerator (g : G) (x : G ⧸ H) : H :=
  ⟨rightRepresentative H x * g * (rightRepresentative H (rightTranslate H g x))⁻¹, by
    have h := QuotientGroup.eq.mp (QuotientGroup.out_eq' (rightTranslate H g x)).symm
    change (rightRepresentative H x * g)⁻¹⁻¹ * (rightTranslate H g x).out ∈ H at h
    simpa only [rightRepresentative, inv_inv] using h⟩

theorem schreierGenerator_mul (g : G) (x : G ⧸ H) :
    (schreierGenerator H g x : G) * rightRepresentative H (rightTranslate H g x) =
      rightRepresentative H x * g :=
  inv_mul_cancel_right _ _

theorem rightRepresentative_injective (x y : G ⧸ H)
    (h : rightRepresentative H x * (rightRepresentative H y)⁻¹ ∈ H) : x = y := by
  unfold rightRepresentative at h
  rw [inv_inv] at h
  exact (QuotientGroup.out_eq' x).symm.trans
    ((QuotientGroup.eq.mpr h).trans (QuotientGroup.out_eq' y))

noncomputable def inducedTranslation
    (E : DivRep ((groupAlgebra k H).sub ⊤)) (ρ : H →* Module.End k V)
    (v : Module.Basis ι k V) (g : G) (a : k) (i : (G ⧸ H) × ι) :
    ((G ⧸ H) × ι) →₀ E.D :=
  let X := groupAlgebra k H
  let f := (X.totalMap E).comp X.coeff
  let d := schreierGenerator H g i.1
  let y := a • ρ d⁻¹ (v i.2)
  X.totalMap E (X.unit d) • ((v.repr y).embDomain
    (fiberInclusion (rightTranslate H g i.1))).mapRange f (map_zero f)

theorem injective_sum_inducedTranslation
    {E : DivRep ((groupAlgebra k H).sub ⊤)} (he : (groupAlgebra k H).IsHughesFree ⊤ E)
    (ρ : H →* Module.End k V) (v : Module.Basis ι k V)
    (π : G →* Q) (hq : IsLocallyIndicable Q) (S : Finset I) (hs : S.Nonempty)
    (g : I → G) (hg : Set.InjOn (π ∘ g) S) (a : I → k) (ha : ∀ i ∈ S, a i ≠ 0) :
    Function.Injective (Finsupp.linearCombination E.D fun j =>
      ∑ i ∈ S, inducedTranslation H E ρ v (g i) (a i) j) := by
  let t (i : I) (x : G ⧸ H) : V →ₗ[k] V := a i • ρ (schreierGenerator H (g i) x)⁻¹
  have ht (i) (hi : i ∈ S) (x) : Function.Injective (t i x) := by
    intro y z h
    let d := schreierGenerator H (g i) x
    have hh : ρ d⁻¹ y = ρ d⁻¹ z := smul_right_injective V (ha i hi) h
    have heq : (ρ d * ρ d⁻¹) y = (ρ d * ρ d⁻¹) z := congrArg (ρ d) hh
    rw [← map_mul, mul_inv_cancel, map_one] at heq
    exact heq
  exact linearIndependent_induced_action H (groupAlgebra k H) he π hq S hs g hg
    (rightRepresentative H) (rightRepresentative_injective H)
    (fun i => rightTranslate H (g i)) (fun i => schreierGenerator H (g i))
    (fun i _ => schreierGenerator_mul H (g i)) v t ht

end B0192
