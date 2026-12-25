module

public import B0060.BI.Classify
public import B0060.BI.SolutionEndo

@[expose] public section

namespace B0060.BI

open Statements Statements.BI
open scoped ComplexOrder

universe u

variable {I : ConstraintSystem}

theorem exists_nonclassical_of_solvable (k : ModelClass) (hI : SolvableIn k.model.{u} I)
    (e : Const I ≃ Fin (Nat.card (Const I))) :
    ∃ (𝒜 : Type u) (_ : CStarAlgebra 𝒜), k.model 𝒜 ∧
      ∃ p : (B I e).Dom → (B I e).Dom → 𝒜, IsQHom true (B I e) (B I e) p ∧ ¬ IsClassical p := by
  obtain ⟨𝒜, _, h𝒜, p, hp⟩ := hI
  obtain ⟨𝒞, _, ι, μ, h𝒞, -⟩ := exists_commCopies k 𝒜 M₂ h𝒜 k.m₂
  have := k.nontrivial h𝒞
  exact ⟨𝒞, inferInstance, h𝒞, solEndo p ι μ, solEndo_isQHom hp e, solEndo_not_classical⟩

theorem not_hasGadget_of_solvable (k : ModelClass) (hI : SolvableIn k.model.{u} I)
    (e : Const I ≃ Fin (Nat.card (Const I))) (orac : Bool) :
    ¬ HasGadget k.model.{u} orac (B I e) := by
  classical
  rintro ⟨G, x, y, hG⟩
  obtain ⟨𝒜, _, h𝒜, p, hp⟩ := hI
  obtain ⟨ℬ, _, hℬ, π, hπ, hπx, hπy⟩ := hG.1 (.base (.var .u)) (.base (.var .v))
  obtain ⟨𝒞, _, ν, ι, μ, h𝒞, hνι, hνμ, -⟩ := exists_commCopies_three k ℬ 𝒜 hℬ h𝒜
  have := k.nontrivial h𝒞
  have hΦ := IsQHom.comp (hπ.map ν) ((solEndo_isQHom (ι := ι) (μ := μ) hp e).of_orac orac)
    fun g b b' a => solEndo_commute ν hνι hνμ (π g b) b' a
  have hcomm := hG.2 𝒞 h𝒞 _ hΦ (.base (.const (.val .u false))) (.base (.const (.val .v false)))
  have hsum : ∀ g, ∑ c, ν (π g c) = 1 := fun g => by rw [← map_sum, hπ.sum_eq_one, map_one]
  have hx := sum_mul_of_eq_one (fun c => (hπ.proj x c).map ν) (hsum x)
    (a₀ := .base (.var .u)) (by rw [hπx, map_one])
    fun c => solEndo p ι μ c (.base (.const (.val .u false)))
  have hy := sum_mul_of_eq_one (fun c => (hπ.proj y c).map ν) (hsum y)
    (a₀ := .base (.var .v)) (by rw [hπy, map_one])
    fun c => solEndo p ι μ c (.base (.const (.val .v false)))
  have hcomm' : Commute (solEndo p ι μ (.base (.var .u)) (.base (.const (.val .u false))))
      (solEndo p ι μ (.base (.var .v)) (.base (.const (.val .v false)))) := by
    rw [← hx, ← hy]
    exact hcomm
  exact solEndo_u_v hcomm'

theorem gadgetCharFor (k : ModelClass) (I : ConstraintSystem)
    (e : Const I ≃ Fin (Nat.card (Const I))) : GadgetCharFor k.model.{u} I e := by
  classical
  refine ⟨⟨fun hs => exists_nonclassical_of_solvable k hs e, fun h => ?_⟩,
    ⟨fun hs => not_hasGadget_of_solvable k hs e true, fun hng => ?_⟩,
    ⟨fun hs => not_hasGadget_of_solvable k hs e false, fun hng => ?_⟩,
    fun hI J _ _ 𝒜 _ h𝒜 p hp => classify k hI e J h𝒜 p hp⟩
  · by_contra hI
    obtain ⟨𝒜, _, h𝒜, p, hp, hnc⟩ := h
    apply hnc
    have ht := IsQHom.transport (X := (B I e).pow Unit) (X' := B I e)
      (Equiv.funUnique Unit (Elt I))
      (fun R t => ⟨fun h => h (), fun h _ => h⟩) hp
    have hcl := classify k hI e Unit h𝒜 _
      ⟨ht.1, ht.2.1, ht.2.2.1, fun h => absurd h Bool.false_ne_true⟩
    intro x a y b
    exact hcl (fun _ => x) a (fun _ => y) b
  · by_contra hI
    exact hng (hasGadget_of_not_solvable k hI e true)
  · by_contra hI
    exact hng (hasGadget_of_not_solvable k hI e false)

theorem gadgetCharStatement : GadgetCharStatement.{u} := fun I e =>
  ⟨gadgetCharFor .finDim I e, gadgetCharFor .faithfulTrace I e, gadgetCharFor .cstar I e⟩

end B0060.BI
