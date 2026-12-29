module

public import B0186.Transfer

public section

namespace B0186

open Statements

universe u

theorem word_estimate : WordEstimate.{u} :=
  fun _ _ _ _ _ ρ A B h => word_le A B ρ h

theorem bounded_lifts : BoundedLifts := by
  intro S T R U hs hU i p h a b ha hb
  let := Fintype.ofFinite S
  exact liftBounds_of_lifts hU (p := p) (i := i) h ha hb

theorem retract_transfer : RetractTransfer.{u} := by
  intro S T R U
  constructor
  · intro hs hU i p h
    let := Fintype.ofFinite S
    obtain ⟨a, ha⟩ := lift_presentation p
    obtain ⟨b, hb⟩ := lift_presentation i
    obtain ⟨K, L, ht⟩ := liftBounds_of_lifts hU (p := p) (i := i) h ha hb
    exact ⟨a, b, K, L, ht, ha, hb⟩
  · intro a b K L h k _
    exact ⟨fun flex _ _ he hd => transfer_admissible h flex he hd,
      fun _ hn _ _ _ _ hd hc hp ht => transfer_far h hn hd hc hp ht⟩

theorem stable_retract {S T : Type} {R : Set (FreeGroup S)} {U : Set (FreeGroup T)}
    {a : FreeGroup T →* FreeGroup S} {b : FreeGroup S →* FreeGroup T} {K L : ℕ}
    (h : liftBounds R U a b K L) {F : Type*} [Field F] {flex : Bool} (hs : stable F U flex) :
    stable F R flex := by
  intro ε he
  have hl := loss_pos flex h.2.1
  obtain ⟨δ, hd, ha⟩ := hs (ε / (2 * loss flex L)) (by positivity)
  exact ⟨_, div_pos (lt_min (half_pos he) hd) (Nat.cast_pos.mpr h.1),
    transfer_admissible h flex he hd ha⟩

theorem presentation_independence : PresentationIndependence.{u} := by
  rintro F _ S T _ _ R U hR hU ⟨e⟩ flex
  obtain ⟨_, _, _, _, _, h, g⟩ := substitutions hR hU e
  exact ⟨stable_retract g, stable_retract h⟩

end B0186
