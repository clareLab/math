module

public import B0198.Arithmetic.SUnitNormIndex
public import B0198.Arithmetic.QuadraticPrimeFibers
public import B0198.Arithmetic.InfiniteQuadraticSplitting

public section

namespace B0198.Arithmetic

open NumberField Finset
open scoped Classical

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
variable [FiniteDimensional K L] [IsGalois K L]
variable {S : Finset (PrimeIdeal K)} {T : Finset (PrimeIdeal L)}
variable (hd : Module.finrank K L = 2)
variable (a : Kˣ) (ha : ¬ IsSquare a.val) (hs : IsSquare (algebraMap K L a.val))

include hd ha hs in
theorem finiteNonsplit_card (hT : ↑T = placesAbove L S) :
    T.card + (S.filter fun p => nonsplit a (.inl p)).card = 2 * S.card := by
  have he (q : PrimeIdeal L) : q ∈ T ↔ primeBelow K q ∈ S :=
    above_mem_iff hT ((primeBelow_eq_iff _ _).mp rfl)
  have hc : T.card = ∑ p ∈ S, (primesAbove L p).card := by
    rw [card_eq_sum_card_fiberwise (f := primeBelow K) (t := S) (s := T)
      (fun q hq => (he q).mp hq)]
    apply sum_congr rfl
    intro p hp
    congr 1
    ext q
    rw [mem_filter, mem_primesAbove, he]
    exact and_iff_right_of_imp fun e => e.symm ▸ hp
  have h := sum_congr (s₁ := S) (s₂ := S) rfl
    (fun p _ => quadraticPrimeFiber ha hs p hd)
  rw [sum_add_distrib, sum_boole, sum_const, smul_eq_mul, mul_comm, ← hc] at h
  exact h

include hd ha hs in
theorem infiniteNonsplit_card :
    Fintype.card (InfinitePlace L) +
      (univ.filter fun v => nonsplit a (.inr v)).card = 2 * Fintype.card (InfinitePlace K) := by
  let U := univ.filter fun v : InfinitePlace K => v.IsUnramifiedIn L
  have he : (univ.filter fun v => nonsplit a (.inr v)) = Uᶜ := by
    ext v
    simp [U, nonsplit, infiniteSquare_iff hd a ha hs]
  have hr := InfinitePlace.card_eq_card_isUnramifiedIn (k := K) (K := L)
  rw [hd] at hr
  change _ = U.card * 2 + Uᶜ.card * (2 / 2) at hr
  have h := card_add_card_compl U
  rw [he]
  omega

include hd ha hs in
theorem quadraticNormIndex (hS : ∀ p : PrimeIdeal K,
    (2 : 𝓞 K) ∈ p.asIdeal ∨ ¬ Even (ord p a) → p ∈ S)
    (hT : ↑T = placesAbove L S) (hc : outsidePrincipal S) :
    let m := ((allPlaces S).filter (nonsplit a)).card
    0 < m ∧ ((sUnits T).map (Units.map (Algebra.norm K : L →* K))).relIndex
      (sUnits S) = 2 ^ (m - 1) := by
  obtain ⟨σ, hσ, hu⟩ := exists_conjugation hd
  apply sUnitNormIndex hσ hu hT a ha hs hS hc
  have he : (allPlaces S).filter (nonsplit a) =
      (S.filter fun p => nonsplit a (.inl p)).disjSum
        (univ.filter fun v => nonsplit a (.inr v)) := by
    ext v
    cases v <;> simp [allPlaces]
  rw [he, card_disjSum]
  have hf := finiteNonsplit_card hd a ha hs hT
  have hi := infiniteNonsplit_card hd a ha hs
  omega

theorem normIndex : Statements.NormIndex := by
  intro K L _ _ _ _ _ _ hd a ha hs S T hS hT hc _
  let : Algebra.IsQuadraticExtension K L := ⟨hd⟩
  exact quadraticNormIndex hd a ha hs hS hT hc

end B0198.Arithmetic
