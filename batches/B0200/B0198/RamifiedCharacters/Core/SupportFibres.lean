module

public import B0198.Moment.Defs
public import B0198.Arithmetic.PowerClasses

public section

noncomputable section

namespace B0198.Moment

open B0198.Arithmetic NumberField

theorem ord_div {F : Type*} [Field F] [NumberField F] (p : PrimeIdeal F) (x y : Fˣ) :
    ord p (x / y) = ord p x - ord p y := by
  simp only [ord, map_div, toAdd_div]
  ring

theorem exists_card_oddSupport_fibre_le {F : Type} [Field F] [NumberField F]
    (S : Finset (PrimeIdeal F)) :
    ∃ C : ℕ, ∀ U : Set (PrimeIdeal F),
      {a : SquareClass F | oddSupport S a = U}.Finite ∧
        {a : SquareClass F | oddSupport S a = U}.ncard ≤ C := by
  set K := {a : Fˣ ⧸ (powMonoidHom 2 : Fˣ →* Fˣ).range | ∃ x : Fˣ,
      QuotientGroup.mk x = a ∧ ∀ p : PrimeIdeal F, p ∉ S → ((2 : ℕ) : ℤ) ∣ ord p x} with hK
  have hKf : K.Finite := finitePowerClasses F 2 (by norm_num) S
  refine ⟨K.ncard, fun U => ?_⟩
  rcases Set.eq_empty_or_nonempty {a : SquareClass F | oddSupport S a = U} with he | ⟨a₀, ha₀⟩
  · rw [he]
    exact ⟨Set.finite_empty, by simp⟩
  have hsub : {a : SquareClass F | oddSupport S a = U} ⊆ (fun k => a₀ * k) '' K := by
    intro a ha
    refine ⟨a₀⁻¹ * a, ⟨Quotient.out a / Quotient.out a₀, ?_, fun p hp => ?_⟩,
      mul_inv_cancel_left a₀ a⟩
    · rw [QuotientGroup.mk_div, QuotientGroup.out_eq', QuotientGroup.out_eq', div_eq_mul_inv]
      exact mul_comm a a₀⁻¹
    · have h1 : p ∈ oddSupport S a ↔ p ∈ oddSupport S a₀ := by
        rw [show oddSupport S a = U from ha, show oddSupport S a₀ = U from ha₀]
      have h2 : Even (ord p (Quotient.out a)) ↔ Even (ord p (Quotient.out a₀)) := by
        have h3 : (p ∉ S ∧ ¬ Even (ord p (Quotient.out a))) ↔
            (p ∉ S ∧ ¬ Even (ord p (Quotient.out a₀))) := h1
        constructor
        · intro he
          by_contra hn
          exact (h3.2 ⟨hp, hn⟩).2 he
        · intro he
          by_contra hn
          exact (h3.1 ⟨hp, hn⟩).2 he
      rw [ord_div, Nat.cast_ofNat, ← even_iff_two_dvd]
      exact Int.even_sub.mpr h2
  exact ⟨(hKf.image _).subset hsub,
    (Set.ncard_le_ncard hsub (hKf.image _)).trans (Set.ncard_image_le hKf)⟩

end B0198.Moment
