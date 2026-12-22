module

public import B0013.TapeRate
public import B0013.TapeUpper

@[expose] public section

namespace B0013
open Statements Finset

theorem sharp_width : SharpWidth := by
  intro d k wide large
  have e : 1 + (d - 1) * (d - 2) = exponent d := Nat.add_comm _ _
  obtain ⟨up, low⟩ := Wide.sharp d k wide large
  rw [e]
  exact ⟨up, fun s small suff => absurd (low s suff) (Nat.not_le_of_lt small)⟩

theorem wide_or : WideOr := by
  intro h m one
  have pos : 0 < h := one
  have deg : 1 + h * (h + 1) = Wide.degree h := by
    rw [Wide.degree]
    ring
  refine ⟨Wide.matrix (Wide.disjunction h m), Wide.Y h m _, Wide.X h m _, Wide.later h m _,
    (Wide.within (Wide.emit_size pos _)).1, Wide.ordered h m _, Wide.closed pos _, ?_, ?_,
    fun a => ?_⟩
  · rw [deg]
    exact Wide.region_card (fun _ _ e => Sum.inl.inj (Sum.inl.inj e))
  · rw [← card_union_of_disjoint ((Wide.ordered h m _).2.1.mono_right subset_union_right),
      Wide.card_existVars, Wide.existCount_eq]
    ring
  rw [Wide.disjunction_spec]
  simp

theorem count_eq (w : Word) : decodedCount w = Raw.existCount (Register.load w).2 := by
  unfold decodedCount
  rcases h : (Bits.decode w : Option Instance) with _ | p
  · have no : ¬ ∃ p, instanceWord p = w := by
      rintro ⟨p, rfl⟩
      rw [← Raw.encode_eq, Bits.decode_encode] at h
      cases h
    rw [dite_eq_right no]
    simp [Register.load, Bits.unpack, h, Raw.existCount, Raw.headPair, Raw.tailPair, Raw.mark,
      tagged]
  have e : instanceWord p = w := by
    rw [← Raw.encode_eq]
    exact Bits.decode_eq_some.mp h
  have ex : ∃ p, instanceWord p = w := ⟨p, e⟩
  have same : ex.choose = p := Bits.encode_injective (by
    rw [Raw.encode_eq, Raw.encode_eq, ex.choose_spec, e])
  rw [dite_eq_left ex, same]
  simp only [Register.load, Bits.unpack, h]
  rfl

theorem tape_solver : TapeSolver := by
  intro d wide
  obtain ⟨m, c, P, correct, run⟩ := SingleTape.upper d wide
  have e : 1 + (d - 1) * (d - 2) = exponent d := Nat.add_comm _ _
  refine ⟨m, c, P, fun w => ⟨Register.solve d w, ?_, ?_⟩⟩
  · rw [count_eq, e]
    exact run w
  rw [correct, Raw.language_iff]

theorem tape_reduction : TapeReduction := by
  intro d wide
  refine ⟨?reduce, fun c g mono => SingleTape.transfer mono ?reduce⟩
  obtain ⟨h, rfl⟩ : ∃ h, d = h + 2 := ⟨d - 2, by omega⟩
  have pos : 0 < h := by omega
  obtain ⟨make, poly, eq⟩ := Wide.Uniform.implementation h
  obtain ⟨m, P, run⟩ := SingleTape.transducer poly
  let B : Polynomial ℕ := Polynomial.C (Wide.scale h) * Polynomial.X
  refine ⟨m, P, Polynomial.C 3 * B + 1 + (1 + B * (Polynomial.C 2 +
    Polynomial.C (h + 2) * (Polynomial.C 2 * B + Polynomial.C 3))), fun n M f hM => ?_⟩
  have : NeZero M := ⟨hM.ne'⟩
  refine ⟨Wide.toInstance (Wide.negate h f), ?_, Raw.legal_iff.mp (Wide.valid pos _), ?_, ?_, ?_⟩
  · obtain ⟨k, le, c, path, stop, tape, _⟩ := run (sourceWord f)
    rw [eq n M f, Raw.encode_eq] at tape
    exact ⟨k, le, c, path, stop, tape⟩
  · change Four (Wide.matrix (Wide.negate h f)) (Raw.headPair (Wide.labels h _ n))
      (Raw.tailPair (Wide.labels h _ n)) (fun _ => false) ↔ _
    rw [Wide.heads, Wide.tails, Wide.four, Wide.negation]
  · have key := Wide.existCount_pow_le h f
    rw [Wide.degree_eq] at key
    have e : 1 + (h + 2 - 1) * (h + 2 - 2) = Wide.degree h := by
      rw [show h + 2 - 1 = h + 1 by omega, show h + 2 - 2 = h by omega, Wide.degree]
      ring
    rw [e, show h + 2 - 2 = h by omega]
    exact key
  rw [← Raw.encode_eq]
  refine (Wide.width_toInstance_le pos f).trans (le_of_eq ?_)
  simp [B, Wide.bitBound]

end B0013
