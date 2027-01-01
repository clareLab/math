module

public import B0198.RamifiedCharacters.Core.RegularSupportImage
public import B0198.RamifiedCharacters.Core.FirstPairSwap
public import B0198.RamifiedCharacters.Core.SupportRealisation
public import B0198.RamifiedCharacters.Core.SupportSums

@[expose] public section

noncomputable section

namespace B0198.Moment

open B0198.Arithmetic B0198.Twists NumberField

theorem injOn_pairSwapMap {β : Type} [DecidableEq β] (U : Finset β) {p q p₀ q₀ : β}
    (hp₀ : p₀ ∉ U) (hq₀ : q₀ ∉ U) (hpq₀ : p₀ ≠ q₀) :
    Set.InjOn (pairSwapMap p q p₀ q₀) ↑(insert p (insert q U)) := by
  intro x hx y hy e
  rw [← pairSwapMap_left_inv U hp₀ hq₀ hpq₀ hx, ← pairSwapMap_left_inv U hp₀ hq₀ hpq₀ hy, e]

theorem image_pairSwapMap {β : Type} [DecidableEq β] (U : Finset β) {p q p₀ q₀ : β}
    (hp : p ∉ U) (hq : q ∉ U) (hpq : p ≠ q) :
    pairSwapMap p q p₀ q₀ '' ↑(insert p (insert q U)) = ↑(insert p₀ (insert q₀ U)) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact pairSwapMap_mem U hx
  · intro hy
    exact ⟨pairSwapMap p₀ q₀ p q y, pairSwapMap_mem U hy, pairSwapMap_left_inv U hp hq hpq hy⟩

def cellIndex {F : Type} [Field F] [NumberField F] (X : ℕ) (p : PrimeIdeal F) : ℤ :=
  ⌊Real.log (primeNorm p / Real.exp (bOf X ^ 8)) / Real.log (1 + Real.exp (-bOf X))⌋

variable {D : Datum}

theorem realisable_iff (hS : IsEnlargedSet D (enlargedSet D)) (U : Finset (PrimeIdeal D.F)) :
    (∃ a : SquareClass D.F, oddSupport (enlargedSet D) a = ↑U) ↔ ∀ x ∈ U, x ∉ enlargedSet D := by
  constructor
  · rintro ⟨a, ha⟩ x hx
    exact ((Set.ext_iff.1 ha x).2 hx).1
  · exact exists_oddSupport_eq hS U

open scoped Classical in
theorem mem_regularSupports_insertPair_congr (hS : IsEnlargedSet D (enlargedSet D)) (X : ℕ)
    (U : Finset (PrimeIdeal D.F)) {p q p₀ q₀ : PrimeIdeal D.F} (hp : p ∉ U) (hq : q ∉ U)
    (hpq : p ≠ q) (hp₀ : p₀ ∉ U) (hq₀ : q₀ ∉ U) (hpq₀ : p₀ ≠ q₀) (hpS : p₀ ∉ enlargedSet D)
    (hqS : q₀ ∉ enlargedSet D) (hpZ : Real.exp (bOf X ^ 8) < primeNorm p)
    (hqZ : Real.exp (bOf X ^ 8) < primeNorm q) (hp₀Z : Real.exp (bOf X ^ 8) < primeNorm p₀)
    (hq₀Z : Real.exp (bOf X ^ 8) < primeNorm q₀) (hcp : cellIndex X p₀ = cellIndex X p)
    (hcq : cellIndex X q₀ = cellIndex X q)
    (hsplit : ∀ K ∈ referenceFields' D, (IsSplitIn K p₀ ↔ IsSplitIn K p) ∧
      (IsSplitIn K q₀ ↔ IsSplitIn K q))
    (h : insert p (insert q U) ∈ regularSupports D X) :
    insert p₀ (insert q₀ U) ∈ regularSupports D X := by
  obtain ⟨hreal, ξ, hreg⟩ := h
  refine ⟨(realisable_iff hS _).2 fun x hx => ?_, ξ, ?_⟩
  · rcases Finset.mem_insert.1 hx with rfl | hx'
    · exact hpS
    · rcases Finset.mem_insert.1 hx' with rfl | hx''
      · exact hqS
      · exact (realisable_iff hS _).1 hreal x (mem_insert_insert_of_mem hx'')
  · rw [← image_pairSwapMap U hp hq hpq]
    refine regularSupport_image (pairSwapMap p q p₀ q₀) (injOn_pairSwapMap U hp₀ hq₀ hpq₀)
      (fun x hx => ?_) hreg
    · rcases pairSwapMap_cases U hp hq hpq hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨-, h2⟩
      · right
        rw [h2, h1]
        exact ⟨hpZ, hp₀Z, hcp, fun K hK => (hsplit K hK).1⟩
      · right
        rw [h2, h1]
        exact ⟨hqZ, hq₀Z, hcq, fun K hK => (hsplit K hK).2⟩
      · left
        exact h2

end B0198.Moment
