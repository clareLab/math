module

public import B0013.RegisterCover
public import B0013.UniformNested

@[expose] public section

namespace B0013.Register
open Statements Finset

open B0013.Bits Wide.Uniform

def branch (v : Word) : List Word := [false::v, true::v]

def level (s : Nat) : List Word := (List.flatMap branch)^[s] [[]]

@[simp] theorem next (s : Nat) : level (s+1) = (level s).flatMap branch :=
  Function.iterate_succ_apply' ..

theorem level_mem {v : Word} {s : Nat} : v ∈ level s ↔ v.length = s := by
  induction s generalizing v with
  | zero => simp [level]
  | succ s ih =>
    rw [next, List.mem_flatMap]
    constructor
    · rintro ⟨w, mem, hit⟩
      simp only [branch, List.mem_cons, List.not_mem_nil, or_false] at hit
      rcases hit with rfl|rfl <;> simp [ih.mp mem]
    rintro eq
    cases v with
    | nil => simp at eq
    | cons b v => exact ⟨v, ih.mpr (by simpa using eq), by cases b <;> simp [branch]⟩

theorem level_length (s : Nat) : (level s).length = 2^s := by
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [next, pow_succ, ← ih]
    suffices ∀ xs : List Word, (xs.flatMap branch).length = xs.length*2 from this _
    intro xs
    induction xs with
    | nil => simp
    | cons x xs h => simp [branch] at h ⊢; omega

theorem level_width (s : Nat) : width (level s) = (2*s+2)*2^s + 1 := by
  have cap (xs : List Word) (flat : ∀ v ∈ xs, v.length = s) :
      width xs = (2*s+2)*xs.length + 1 := by
    induction xs with
    | nil => simp
    | cons v xs ih =>
      rw [width_cons, width_word, flat v (by simp), ih (fun u m => flat u (by simp [m])),
        List.length_cons, Nat.mul_succ]
      omega
  rw [cap _ (fun _ m => level_mem.mp m), level_length]

abbrev Seed := Word × Word
def stream (z : Seed) : Assignment := read z.1 z.2
def pairs (xs : List Word) := xs.flatMap fun x => xs.map fun y => (x, y)

theorem pairs_poly : Poly pairs := by
  have zip := duplicate (A := List Word)
  have body : Poly (fun q : List Word × Word => q.1.map (fun x => (q.2, x))) :=
    duplicate.comp (Poly.snd.pair Poly.fst)
  refine (body.flatMap.comp (zip.comp (Poly.ident.pair Poly.ident))).congr ?_
  intro xs
  simp [pairs, List.flatMap_map]

open scoped Classical in
noncomputable def family (s : Nat) := (pairs (level s)).toFinset.image stream

theorem rows {s N R : Nat} (pos : 0 < s) (big : 2^R*N < 2^s) :
    UniversalOn (family s) N R := by
  classical
  intro I idx few a
  obtain ⟨c, v, lc, lv, matchI⟩ := realize pos big I idx few a
  refine ⟨stream (c, v), mem_image_of_mem stream (List.mem_toFinset.mpr ?_), matchI⟩
  exact List.mem_flatMap.mpr ⟨c, level_mem.mpr lc, List.mem_map.mpr ⟨v, level_mem.mpr lv, rfl⟩⟩

end B0013.Register
