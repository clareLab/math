module

public import B0192.Coproduct.NormalForm
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Union

@[expose] public section

namespace B0192.ReducedWord

universe u

variable {B C : Type u}

def length : {b : Bool} → ReducedWord B C b → ℕ
  | _, .nil _ => 0
  | _, .consLeft _ s => length s + 1
  | _, .consRight _ s => length s + 1

def wordLength (w : ReducedWord B C false × Option B) : ℕ :=
  length w.1 + (if w.2.isSome then 1 else 0)

theorem wordLength_right (w : ReducedWord B C true × Option C) :
    wordLength (rightIndex.symm w) = length w.1 + (if w.2.isSome then 1 else 0) := by
  rcases w with ⟨s, _ | c⟩
  · cases s <;> rfl
  · rfl

variable {κ : Type*} [Fintype κ] {E : Type*} [Zero E]

theorem exists_maximal_word (X : κ → ReducedWord B C false × Option B →₀ E)
    (hx : ∃ j, X j ≠ 0) :
    (∃ s : ReducedWord B C false, s ≠ .nil false ∧ (∃ j, X j (s, none) ≠ 0) ∧
      ∀ j t, X j (s, some t) = 0) ∨
    (∃ s : ReducedWord B C true, (∃ j, X j (rightIndex.symm (s, none)) ≠ 0) ∧
      ∀ j t, X j (rightIndex.symm (s, some t)) = 0) := by
  classical
  let F := Finset.univ.biUnion fun j => (X j).support
  have hf : F.Nonempty := by
    obtain ⟨j, hj⟩ := hx
    obtain ⟨w, hw⟩ := Finsupp.support_nonempty_iff.mpr hj
    exact ⟨w, Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hw⟩⟩
  obtain ⟨w, hw, hmax⟩ := Finset.exists_max_image F wordLength hf
  obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hw
  have hne := Finsupp.mem_support_iff.mp hj
  have hz (v) (hv : wordLength w < wordLength v) (k) : X k v = 0 := by
    by_contra hn
    exact (not_le.mpr hv) (hmax v (Finset.mem_biUnion.mpr
      ⟨k, Finset.mem_univ _, Finsupp.mem_support_iff.mpr hn⟩))
  by_cases he : ∃ s : ReducedWord B C true, w = rightIndex.symm (s, none)
  · obtain ⟨s, hs⟩ := he
    right
    refine ⟨s, ⟨j, hs ▸ hne⟩, fun k t => hz _ ?_ k⟩
    rw [hs, wordLength_right, wordLength_right]
    simp
  left
  obtain ⟨s, _ | t⟩ := w
  · refine ⟨s, ?_, ⟨j, hne⟩, fun k t => hz _ (by simp [wordLength]) k⟩
    rintro rfl
    exact he ⟨.nil true, rfl⟩
  · exact (he ⟨.consLeft t s, rfl⟩).elim

end B0192.ReducedWord
