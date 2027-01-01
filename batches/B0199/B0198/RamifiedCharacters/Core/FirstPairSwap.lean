module

public import B0198.RamifiedCharacters.Core.PairSwap

@[expose] public section

noncomputable section

namespace B0198.Moment

open B0198.Arithmetic B0198.Twists NumberField B0198.RamifiedCharacters

theorem pairSwapMap_cases {β : Type} [DecidableEq β] (U : Finset β) {p q p₀ q₀ x : β}
    (hp : p ∉ U) (hq : q ∉ U) (hpq : p ≠ q) (hx : x ∈ insert p (insert q U)) :
    (x = p ∧ pairSwapMap p q p₀ q₀ x = p₀) ∨ (x = q ∧ pairSwapMap p q p₀ q₀ x = q₀) ∨
      (x ∈ U ∧ pairSwapMap p q p₀ q₀ x = x) := by
  by_cases h1 : x = p
  · subst h1
    exact Or.inl ⟨rfl, pairSwapMap_left⟩
  · by_cases h2 : x = q
    · subst h2
      exact Or.inr (Or.inl ⟨rfl, pairSwapMap_right hpq⟩)
    · have hxU := mem_of_mem_insert_insert hx h1 h2
      exact Or.inr (Or.inr ⟨hxU, pairSwapMap_of_mem U hp hq hxU⟩)

theorem pairSwapMap_congr {β γ : Type} [DecidableEq β] (U : Finset β) {p q p₀ q₀ x : β}
    (hp : p ∉ U) (hq : q ∉ U) (hpq : p ≠ q) (hx : x ∈ insert p (insert q U)) (f : β → γ)
    (hfp : f p₀ = f p) (hfq : f q₀ = f q) : f (pairSwapMap p q p₀ q₀ x) = f x := by
  rcases pairSwapMap_cases U hp hq hpq hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨-, h2⟩
  · rw [h2, h1, hfp]
  · rw [h2, h1, hfq]
  · rw [h2]

variable {D : Datum}

open scoped Classical in
theorem isFirstPair_insertPair_congr (d : LowDatum D) (X : ℕ) (U : Finset (PrimeIdeal D.F))
    {p q p₀ q₀ : PrimeIdeal D.F} (hp : p ∉ U) (hq : q ∉ U) (hpq : p ≠ q) (hp₀ : p₀ ∉ U)
    (hq₀ : q₀ ∉ U) (hpq₀ : p₀ ≠ q₀) (R : PrimeIdeal D.F → Prop) (hRp : R p₀ ↔ R p)
    (hRq : R q₀ ↔ R q) (hkp : cellLogLog X p₀ = cellLogLog X p)
    (hkq : cellLogLog X q₀ = cellLogLog X q) (Dstar : ℝ)
    (t : (↥U → Residue D d.lattice 1 × ZMod 2) × (Residue D d.lattice 1 × ZMod 2) ×
      (Residue D d.lattice 1 × ZMod 2))
    (t' : (↥U → (Residue D d.lattice 1 →+ ZMod 2)) × (Residue D d.lattice 1 →+ ZMod 2) ×
      (Residue D d.lattice 1 →+ ZMod 2)) :
    IsFirstPair (cellLogLog X) (OffendingOn d X (insert p (insert q U))
        {x | x ∈ insert p (insert q U) ∧ R x} Dstar ((insertPairEquiv U hp hq hpq).symm t)
        ((insertPairEquiv U hp hq hpq).symm t')) p q ↔
      IsFirstPair (cellLogLog X) (OffendingOn d X (insert p₀ (insert q₀ U))
        {x | x ∈ insert p₀ (insert q₀ U) ∧ R x} Dstar ((insertPairEquiv U hp₀ hq₀ hpq₀).symm t)
        ((insertPairEquiv U hp₀ hq₀ hpq₀).symm t')) p₀ q₀ := by
  set φ := pairSwap U hp hq hpq hp₀ hq₀ hpq₀
  have hR : ∀ x : ↥(insert p (insert q U)), R (φ x).1 ↔ R x.1 := fun x =>
    Iff.of_eq (pairSwapMap_congr U hp hq hpq x.2 (fun y => R y) (propext hRp) (propext hRq))
  have hQ : ∀ x : ↥(insert p (insert q U)), x.1 ∈ {x | x ∈ insert p (insert q U) ∧ R x} ↔
      (φ x).1 ∈ {x | x ∈ insert p₀ (insert q₀ U) ∧ R x} := fun x =>
    ⟨fun h => ⟨(φ x).2, (hR x).2 h.2⟩, fun h => ⟨x.2, (hR x).1 h.2⟩⟩
  have hkey : ∀ x : ↥(insert p (insert q U)), cellLogLog X (φ x).1 = cellLogLog X x.1 :=
    fun x => pairSwapMap_congr U hp hq hpq x.2 (cellLogLog X) hkp hkq
  have h := isFirstPair_offendingOn_congr (Dstar := Dstar) φ hQ hkey
    (insertPairEquiv_symm_pairSwap U hp hq hpq hp₀ hq₀ hpq₀ t)
    (insertPairEquiv_symm_pairSwap U hp hq hpq hp₀ hq₀ hpq₀ t')
    ⟨p, Finset.mem_insert_self p _⟩ ⟨q, Finset.mem_insert_of_mem (Finset.mem_insert_self q U)⟩
  have e1 : (φ ⟨p, Finset.mem_insert_self p _⟩).1 = p₀ := pairSwapMap_left
  have e2 : (φ ⟨q, Finset.mem_insert_of_mem (Finset.mem_insert_self q U)⟩).1 = q₀ :=
    pairSwapMap_right hpq
  rw [e1, e2] at h
  exact h

end B0198.Moment
