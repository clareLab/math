module

public import B0127.Complexity.Primrec

@[expose] public section

namespace B0127

open B0060.Statements Primrec

section Lists

variable {α : Type}

def allLists (S : List α) (L : ℕ) : List (List α) :=
  (fun acc => S.flatMap fun a => acc.map (List.cons a))^[L] [[]]

theorem allLists_succ (S : List α) (L : ℕ) :
    allLists S (L + 1) = S.flatMap fun a => (allLists S L).map (List.cons a) := by
  rw [allLists, Function.iterate_succ_apply']
  rfl

theorem mem_allLists {S : List α} {L : ℕ} {l : List α} :
    l ∈ allLists S L ↔ l.length = L ∧ ∀ e ∈ l, e ∈ S := by
  induction L generalizing l with
  | zero =>
    simp only [allLists, Function.iterate_zero, id, List.mem_singleton]
    constructor
    · rintro rfl
      simp
    · rintro ⟨h, -⟩
      exact List.eq_nil_of_length_eq_zero h
  | succ L ih =>
    rw [allLists_succ, List.mem_flatMap]
    constructor
    · rintro ⟨a, ha, hl⟩
      obtain ⟨l', hl', rfl⟩ := List.mem_map.mp hl
      obtain ⟨h1, h2⟩ := ih.mp hl'
      refine ⟨by simp [h1], fun e he => ?_⟩
      rcases List.mem_cons.mp he with rfl | he
      · exact ha
      · exact h2 e he
    · rintro ⟨h1, h2⟩
      cases l with
      | nil => exact absurd h1 (by simp)
      | cons a l' =>
        refine ⟨a, h2 a List.mem_cons_self, List.mem_map.mpr ⟨l', ih.mpr ⟨?_, fun e he =>
          h2 e (List.mem_cons_of_mem _ he)⟩, rfl⟩⟩
        simpa using h1

variable [Primcodable α]

theorem primrec_allLists : Primrec₂ (allLists : List α → ℕ → List (List α)) :=
  (nat_iterate snd (const [[]]) (list_flatMap (fst.comp fst)
    (list_map (snd.comp fst) (list_cons.comp (snd.comp fst) snd).to₂).to₂).to₂).of_eq
    fun _ => rfl

end Lists

namespace Statements.StructCode

variable (c : StructCode)

def eltCodes : List (List ℕ) := allLists (List.range c.size) (c.size * c.size)

def genCodes : List Gen := c.eltCodes.flatMap fun l => (List.range c.size).map fun a => (l, a)

theorem mem_eltCodes {l : List ℕ} : l ∈ c.eltCodes ↔ c.IsEltCode l := by
  simp [eltCodes, mem_allLists, IsEltCode]

theorem mem_genCodes {g : Gen} : g ∈ c.genCodes ↔ c.IsGenCode g := by
  obtain ⟨l, a⟩ := g
  simp only [genCodes, List.mem_flatMap, List.mem_map, List.mem_range, Prod.mk.injEq,
    mem_eltCodes, IsGenCode]
  constructor
  · rintro ⟨l', hl', a', ha', rfl, rfl⟩
    exact ⟨hl', ha'⟩
  · rintro ⟨hl, ha⟩
    exact ⟨l, hl, a, ha, rfl, rfl⟩

theorem primrec_eltCodes : Primrec eltCodes :=
  (primrec_allLists.comp (list_range.comp primrec_size)
    (nat_mul.comp primrec_size primrec_size)).of_eq fun _ => rfl

theorem primrec_genCodes : Primrec genCodes :=
  (list_flatMap primrec_eltCodes (list_map (list_range.comp (primrec_size.comp fst))
    (Primrec.pair (snd.comp fst) snd).to₂).to₂).of_eq fun _ => rfl

end Statements.StructCode

end B0127
