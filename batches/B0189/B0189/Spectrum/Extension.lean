module

public import B0189.Spectrum.Cancellation

@[expose] public section

noncomputable section

namespace B0189

open Statements Matrix
open scoped ComplexOrder Kronecker

namespace SemiringOrder

variable {S : Type} [CommSemiring S] {R : S → S → Prop}

def adjoin (R : S → S → Prop) (a b x y : S) : Prop :=
  ∃ z, R (x + b * z) (y + a * z)

theorem le_adjoin (a b : S) : R ≤ adjoin R a b := fun _ _ h => ⟨0, by simpa using h⟩

theorem Cancellative.adjoin_self (hr : Cancellative R) (a b : S) : adjoin R a b a b :=
  ⟨1, rel_eq (hr.refl (a + b)) (by ring) (by ring)⟩

theorem Cancellative.extension (hr : Cancellative R) (a b : S)
    (h : ¬ adjoin R a b 1 0) : Cancellative (adjoin R a b) where
  refl x := le_adjoin a b _ _ (hr.refl x)
  trans := by
    rintro x y z ⟨u, hu⟩ ⟨v, hv⟩
    refine ⟨u + v, ?_⟩
    have hu' := hr.add (b * v) hu
    have hv' := hr.add (a * u) hv
    exact rel_eq (hr.trans hu' (rel_eq hv' (by ring) rfl)) (by ring) (by ring)
  add := by
    rintro x y z ⟨u, hu⟩
    exact ⟨u, rel_eq (hr.add z hu) (by ring) (by ring)⟩
  mul := by
    rintro x y z ⟨u, hu⟩
    exact ⟨u * z, rel_eq (hr.mul z hu) (by ring) (by ring)⟩
  zero x := le_adjoin a b _ _ (hr.zero x)
  lower x hx := le_adjoin a b _ _ (hr.lower x hx)
  upper x := by
    obtain ⟨n, hn⟩ := hr.upper x
    exact ⟨n, le_adjoin a b _ _ hn⟩
  cancel := by
    rintro x y z ⟨u, hu⟩
    exact ⟨u, hr.cancel z (rel_eq hu (by ring) (by ring))⟩
  proper := h

theorem Cancellative.consistent (hr : Cancellative R) (a b : S) :
    ¬ adjoin R a b 1 0 ∨ ¬ adjoin R b a 1 0 := by
  by_contra! h
  obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := h
  have hn : u ≠ 0 := by
    rintro rfl
    exact hr.proper (by simpa using hu)
  have he := hr.sum (hr.mul v hu) (hr.mul u hv)
  have hc : R (u + v) 0 :=
    hr.cancel (a * u * v + b * v * u) (rel_eq he (by ring) (by ring))
  exact hr.proper (hr.trans (hr.lower u hn) (hr.trans (hr.le_add u v) hc))

theorem exists_total (hr : Cancellative R) :
    ∃ T, Cancellative T ∧ R ≤ T ∧ ∀ x y, T x y ∨ T y x := by
  let P := fun T : S → S → Prop => Cancellative T ∧ R ≤ T
  have hchain (c : Set (S → S → Prop)) (hs : c ⊆ {T | P T}) (hc : IsChain (· ≤ ·) c)
      (T) (ht : T ∈ c) : ∃ U ∈ {T | P T}, ∀ V ∈ c, V ≤ U := by
    let U := fun x y => ∃ V ∈ c, V x y
    have hlu (V) (hv : V ∈ c) : V ≤ U := fun _ _ h => ⟨V, hv, h⟩
    have hp : ∀ V ∈ c, Cancellative V := fun V hv => (hs hv).1
    have hu : R ≤ U := (hs ht).2.trans (hlu T ht)
    refine ⟨U, ⟨?_, hu⟩, hlu⟩
    refine { refl := fun x => hu _ _ (hr.refl x)
             trans := ?_
             add := ?_
             mul := ?_
             zero := fun x => hu _ _ (hr.zero x)
             lower := fun x hx => hu _ _ (hr.lower x hx)
             upper := ?_
             cancel := ?_
             proper := ?_ }
    · rintro x y z ⟨V, hv, hxy⟩ ⟨W, hw, hyz⟩
      rcases hc.total hv hw with h | h
      · exact hlu W hw _ _ ((hp W hw).trans (h _ _ hxy) hyz)
      · exact hlu V hv _ _ ((hp V hv).trans hxy (h _ _ hyz))
    · rintro x y z ⟨V, hv, h⟩
      exact hlu V hv _ _ ((hp V hv).add z h)
    · rintro x y z ⟨V, hv, h⟩
      exact hlu V hv _ _ ((hp V hv).mul z h)
    · intro x
      obtain ⟨n, hn⟩ := hr.upper x
      exact ⟨n, hu _ _ hn⟩
    · rintro x y z ⟨V, hv, h⟩
      exact hlu V hv _ _ ((hp V hv).cancel z h)
    · rintro ⟨V, hv, h⟩
      exact (hp V hv).proper h
  obtain ⟨T, _, ht⟩ := zorn_le_nonempty₀ {T | P T} hchain R ⟨hr, le_rfl⟩
  obtain ⟨hT, hle⟩ := ht.prop
  have key (a b) (hn : ¬ adjoin T a b 1 0) : T a b :=
    ht.2 ⟨hT.extension a b hn, hle.trans (le_adjoin a b)⟩ (le_adjoin a b)
      _ _ (hT.adjoin_self a b)
  exact ⟨T, hT, hle, fun x y => (hT.consistent x y).imp (key x y) (key y x)⟩

end SemiringOrder

end B0189

end
