module

public import B0198.RamifiedCharacters.Defs
import Mathlib.Data.Fintype.Prod

public section

namespace B0198.RamifiedCharacters

theorem separating_evaluations : Statements.SeparatingEvaluations := by
  classical
  intro I W _ H hH
  suffices ∀ n : ℕ, ∀ K : AddSubgroup (I → W), Finite K → Nat.card K ≤ n →
      ∃ E : Finset I, 2 ^ E.card ≤ Nat.card K ∧
        ∀ z ∈ K, (∀ g ∈ E, z g = 0) → z = 0 from this _ H hH le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro K hK hn
    by_cases hz : ∀ z ∈ K, z = 0
    · exact ⟨∅, by simpa using Nat.succ_le_of_lt (Nat.card_pos (α := K)), fun z h _ => hz z h⟩
    push Not at hz
    obtain ⟨z, hz, hne⟩ := hz
    obtain ⟨i, hi⟩ : ∃ i, z i ≠ 0 := by
      by_contra! h
      exact hne (funext h)
    let L : AddSubgroup (I → W) :=
      { carrier := {x | x ∈ K ∧ x i = 0}
        zero_mem' := ⟨K.zero_mem, rfl⟩
        add_mem' := by
          rintro a b ⟨ha, ea⟩ ⟨hb, eb⟩
          exact ⟨K.add_mem ha hb, by simp [ea, eb]⟩
        neg_mem' := by
          rintro a ⟨ha, ea⟩
          exact ⟨K.neg_mem ha, by simp [ea]⟩ }
    have sub : L ≤ K := fun _ h => h.1
    have : Finite L := Finite.of_injective (fun a : L => (⟨a.val, sub a.property⟩ : K))
      (fun a b e => Subtype.ext (congrArg (fun x : K => x.val) e))
    let f : L × Bool → K := fun p =>
      ⟨p.1.val + (if p.2 then z else 0), K.add_mem (sub p.1.property)
        (by split <;> first | exact hz | exact K.zero_mem)⟩
    have sep (a b : L) (e : a.val = b.val + z) : False := by
      have ha : a.val i = 0 := a.property.2
      have hb : b.val i = 0 := b.property.2
      exact hi (by simpa [e, hb] using ha)
    have inj : Function.Injective f := by
      rintro ⟨a, k⟩ ⟨b, l⟩ e
      have he := congrArg Subtype.val e
      cases k <;> cases l <;> simp [f] at he ⊢
      · exact he
      · exact (sep a b he).elim
      · exact (sep b a he.symm).elim
      · exact he
    have hcard : Nat.card L * 2 ≤ Nat.card K := by
      simpa [Nat.card_prod] using Nat.card_le_card_of_injective f inj
    have hpos := Nat.card_pos (α := L)
    obtain ⟨E, hE, hsep⟩ := ih (Nat.card L) (by omega) L inferInstance le_rfl
    refine ⟨insert i E, ?_, ?_⟩
    · by_cases he : i ∈ E
      · rw [Finset.insert_eq_of_mem he]
        omega
      rw [Finset.card_insert_of_notMem he, pow_succ]
      exact (Nat.mul_le_mul_right _ hE).trans hcard
    · intro a ha ea
      exact hsep a ⟨ha, ea i (Finset.mem_insert_self _ _)⟩
        (fun g hg => ea g (Finset.mem_insert_of_mem hg))

end B0198.RamifiedCharacters
