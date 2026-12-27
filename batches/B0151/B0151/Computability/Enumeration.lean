module

public import Mathlib.Computability.Halting

@[expose] public section

namespace B0151

theorem rePred_congr {α : Type} [Primcodable α] {p q : α → Prop} (h : ∀ a, p a ↔ q a)
    (hp : REPred p) : REPred q := by
  have e : p = q := funext fun a => propext (h a)
  exact e ▸ hp

theorem rePred_of_exists_computable {α : Type} [Primcodable α] {p : α → Prop}
    {f : α → ℕ → Bool} (hf : Computable₂ f) (h : ∀ a, p a ↔ ∃ n, f a n = true) : REPred p := by
  have hg : Partrec fun a => (Nat.rfind fun n => (Part.some (f a n) : Part Bool)).map
      fun _ => () :=
    (Partrec.rfind hf.partrec₂).map (Computable.const ()).to₂
  have e : (fun a => Part.assert (p a) fun _ => Part.some ()) =
      fun a => (Nat.rfind fun n => (Part.some (f a n) : Part Bool)).map fun _ => () := by
    funext a
    refine Part.ext' ?_ fun _ _ => rfl
    show (∃ _ : p a, True) ↔ (Nat.rfind fun n => (Part.some (f a n) : Part Bool)).Dom
    rw [h a]
    constructor
    · rintro ⟨⟨n, hn⟩, -⟩
      exact Nat.rfind_dom'.mpr ⟨n, Part.mem_some_iff.mpr hn.symm, fun _ => trivial⟩
    · intro hd
      obtain ⟨n, hn, -⟩ := Nat.rfind_dom'.mp hd
      exact ⟨⟨n, (Part.mem_some_iff.mp hn).symm⟩, trivial⟩
  show Partrec fun a => Part.assert (p a) fun _ => Part.some ()
  rw [e]
  exact hg

theorem rePred_of_exists_primcodable {α β : Type} [Primcodable α] [Primcodable β] {p : α → Prop}
    {f : α → β → Bool} (hf : Computable₂ f) (h : ∀ a, p a ↔ ∃ b, f a b = true) : REPred p := by
  refine rePred_of_exists_computable
    (f := fun a n => Option.casesOn (motive := fun _ => Bool) (Encodable.decode (α := β) n) false
      (f a)) ?_ fun a => ?_
  · exact Computable.option_casesOn (Computable.decode.comp Computable.snd) (Computable.const false)
      (hf.comp (Computable.fst.comp Computable.fst) Computable.snd)
  · rw [h a]
    constructor
    · rintro ⟨b, hb⟩
      refine ⟨Encodable.encode b, ?_⟩
      rw [Encodable.encodek]
      exact hb
    · rintro ⟨n, hn⟩
      cases hd : Encodable.decode (α := β) n with
      | none =>
        rw [hd] at hn
        exact absurd hn Bool.false_ne_true
      | some b =>
        rw [hd] at hn
        exact ⟨b, hn⟩

end B0151
