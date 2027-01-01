module

public import B0198.RamifiedCharacters.Core.SupportRegularity
public import Mathlib.Data.Set.Card
public import Mathlib.Algebra.BigOperators.Finprod

@[expose] public section

noncomputable section

namespace B0198.Moment

open B0198.Arithmetic B0198.Twists NumberField

theorem sep_image_eq {β : Type} {s : Set β} (e : β → β) (P : β → Prop)
    (hP : ∀ x ∈ s, P (e x) ↔ P x) : {y ∈ e '' s | P y} = e '' {x ∈ s | P x} := by
  ext y
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, hy⟩
    exact ⟨x, ⟨hx, (hP x hx).1 hy⟩, rfl⟩
  · rintro ⟨x, ⟨hx, hPx⟩, rfl⟩
    exact ⟨⟨x, hx, rfl⟩, (hP x hx).2 hPx⟩

theorem ncard_sep_image {β : Type} {s : Set β} {e : β → β} (he : Set.InjOn e s) (P : β → Prop)
    (hP : ∀ x ∈ s, P (e x) ↔ P x) : {y ∈ e '' s | P y}.ncard = {x ∈ s | P x}.ncard := by
  rw [sep_image_eq e P hP]
  exact (he.mono (Set.sep_subset _ _)).ncard_image

variable {F L : Type} [Field F] [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L]

theorem regularSupport_image {S : Finset (PrimeIdeal F)} {Ks : List (IntermediateField F L)}
    {Is : List (ℝ → ℝ × ℝ)} {C₀ w : ℝ} {X : ℕ} {ξ : LocalClasses S} {s : Set (PrimeIdeal F)}
    (e : PrimeIdeal F → PrimeIdeal F) (he : Set.InjOn e s)
    (h : ∀ x ∈ s, e x = x ∨ (Real.exp (Real.log (Real.log X) ^ 8) < primeNorm x ∧
      Real.exp (Real.log (Real.log X) ^ 8) < primeNorm (e x) ∧
      ⌊Real.log (primeNorm (e x) / Real.exp (Real.log (Real.log X) ^ 8)) /
          Real.log (1 + Real.exp (-Real.log (Real.log X)))⌋ =
        ⌊Real.log (primeNorm x / Real.exp (Real.log (Real.log X) ^ 8)) /
          Real.log (1 + Real.exp (-Real.log (Real.log X)))⌋ ∧
      ∀ K ∈ Ks, ((∀ g ∈ decomposition L (.inl (e x)), g ∈ K.fixingSubgroup) ↔
        ∀ g ∈ decomposition L (.inl x), g ∈ K.fixingSubgroup)))
    (hreg : RegularSupport S Ks Is C₀ w X ξ s) : RegularSupport S Ks Is C₀ w X ξ (e '' s) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hreg
  have hlarge : ∀ x ∈ s, Real.exp (Real.log (Real.log X) ^ 8) < primeNorm (e x) ↔
      Real.exp (Real.log (Real.log X) ^ 8) < primeNorm x := by
    intro x hx
    rcases h x hx with h' | ⟨ha, hb, -⟩
    · rw [h']
    · exact ⟨fun _ => ha, fun _ => hb⟩
  have hsmall : ∀ x ∈ s, primeNorm (e x) ≤ Real.exp (Real.log (Real.log X) ^ 8) ↔
      primeNorm x ≤ Real.exp (Real.log (Real.log X) ^ 8) := fun x hx => by
    rw [← not_lt, ← not_lt, hlarge x hx]
  have hcell : ∀ x ∈ s, Real.exp (Real.log (Real.log X) ^ 8) < primeNorm x →
      ⌊Real.log (primeNorm (e x) / Real.exp (Real.log (Real.log X) ^ 8)) /
          Real.log (1 + Real.exp (-Real.log (Real.log X)))⌋ =
        ⌊Real.log (primeNorm x / Real.exp (Real.log (Real.log X) ^ 8)) /
          Real.log (1 + Real.exp (-Real.log (Real.log X)))⌋ := by
    intro x hx _
    rcases h x hx with h' | ⟨-, -, hc, -⟩
    · rw [h']
    · exact hc
  have hll : ∀ x ∈ s,
      (if primeNorm (e x) ≤ Real.exp (Real.log (Real.log X) ^ 8) then
        Real.log (Real.log (primeNorm (e x))) else
        Real.log (Real.log (Real.exp (Real.log (Real.log X) ^ 8) *
          (1 + Real.exp (-Real.log (Real.log X))) ^
            ⌊Real.log (primeNorm (e x) / Real.exp (Real.log (Real.log X) ^ 8)) /
              Real.log (1 + Real.exp (-Real.log (Real.log X)))⌋))) =
      (if primeNorm x ≤ Real.exp (Real.log (Real.log X) ^ 8) then
        Real.log (Real.log (primeNorm x)) else
        Real.log (Real.log (Real.exp (Real.log (Real.log X) ^ 8) *
          (1 + Real.exp (-Real.log (Real.log X))) ^
            ⌊Real.log (primeNorm x / Real.exp (Real.log (Real.log X) ^ 8)) /
              Real.log (1 + Real.exp (-Real.log (Real.log X)))⌋))) := by
    intro x hx
    rcases h x hx with h' | ⟨ha, hb, hc, -⟩
    · rw [h']
    · rw [ite_eq_right (not_le.2 ha), ite_eq_right (not_le.2 hb), hc]
  have hsplit : ∀ x ∈ s, Real.exp (Real.log (Real.log X) ^ 8) < primeNorm x → ∀ K ∈ Ks,
      ((∀ g ∈ decomposition L (.inl (e x)), g ∈ K.fixingSubgroup) ↔
        ∀ g ∈ decomposition L (.inl x), g ∈ K.fixingSubgroup) := by
    intro x hx _ K hK
    rcases h x hx with h' | ⟨-, -, -, hs⟩
    · rw [h']
    · exact hs K hK
  have hL : {p ∈ e '' s | Real.exp (Real.log (Real.log X) ^ 8) < primeNorm p} =
      e '' {p ∈ s | Real.exp (Real.log (Real.log X) ^ 8) < primeNorm p} :=
    sep_image_eq e _ hlarge
  have hS : {p ∈ e '' s | primeNorm p ≤ Real.exp (Real.log (Real.log X) ^ 8)} =
      e '' {p ∈ s | primeNorm p ≤ Real.exp (Real.log (Real.log X) ^ 8)} :=
    sep_image_eq e _ hsmall
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine le_of_eq_of_le ?_ h1
    congr 1
    exact he.ncard_image
  · refine le_of_eq_of_le ?_ h2
    congr 1
    exact ncard_sep_image he _ hsmall
  · intro t
    refine le_of_eq_of_le ?_ (h3 t)
    congr 1
    exact ncard_sep_image he _ fun x hx => by simp only [hll x hx]
  · rintro _ ⟨⟨x, hx, rfl⟩, hxl⟩ _ ⟨⟨y, hy, rfl⟩, hyl⟩ hne
    have hxl' := (hlarge x hx).1 hxl
    have hyl' := (hlarge y hy).1 hyl
    have h' := h4 x ⟨hx, hxl'⟩ y ⟨hy, hyl'⟩ fun e' => hne (congrArg e e')
    simp only [hcell x hx hxl', hcell y hy hyl']
    exact h'
  · rw [hL, hS, finprod_mem_image (he.mono (Set.sep_subset _ _)),
      finprod_mem_image (he.mono (Set.sep_subset _ _))]
    refine le_of_eq_of_le ?_ h5
    congr 2
    · exact finprod_mem_congr rfl fun x hx => by simp only [hcell x hx.1 hx.2]
    · refine finprod_mem_congr rfl fun x hx => ?_
      rcases h x hx.1 with h' | ⟨ha, -⟩
      · rw [h']
      · exact absurd hx.2 (not_le.2 ha)
  · intro K hK I hI
    refine le_of_le_of_eq (h6 K hK I hI) ?_
    congr 1
    rw [hL]
    exact (ncard_sep_image (he.mono (Set.sep_subset _ _)) _ fun x hx => by
      simp only [hll x hx.1, hsplit x hx.1 hx.2 K hK]).symm

end B0198.Moment
