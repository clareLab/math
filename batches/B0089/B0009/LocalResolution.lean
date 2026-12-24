module

public import B0009.SemanticBatch

@[expose] public section

open B0009.Statements

namespace B0009.Resolution
open Finset

def nodes : Nat → Nat
  | 0 => 1
  | n+1 => nodes n + nodes n + 1

theorem nodes_pos (n : Nat) : 0 < nodes n := by cases n <;> simp [nodes]

variable {Q : BlockCNF} {D H : Family} {k s l d n : Nat} {C : Clause}

theorem Built.line (prev : Built Q 1 s H l Syntax)
    (hspace : (insert (asDNF C) H).card ≤ s)
    (why : asDNF C ∈ Q.image asDNF ∨ Syntax H (asDNF C)) :
    Built Q 1 s (insert (asDNF C) H) (l+1) Syntax := by
  obtain ⟨a, b, path, hcard⟩ := prev
  have good : Within 1 s (insert (asDNF C) H) := by
    refine ⟨hspace, ?_⟩
    intro X hx t ht
    rcases mem_insert.mp hx with rfl | old
    · obtain ⟨i, _, rfl⟩ := mem_image.mp ht
      exact (card_singleton _).le
    · exact path.last.2 X old t ht
  rcases why with load | infer
  · exact ⟨_, _, path.next (.load load) good, Nat.succ_le_succ hcard⟩
  · exact ⟨_, _, path.next (.infer infer) good, Nat.succ_le_succ hcard⟩

theorem binary_cut (i : Nat)
    (pos : asDNF (insert (i, true) C) ∈ H)
    (neg : asDNF (insert (i, false) C) ∈ H) : Syntax H (asDNF C) := by
  have left : insert ({(i, true)} : Term) (asDNF C) ∈ H := by simpa [asDNF] using pos
  have right : asDNF (({(i, true)} : Term).image opposite) ∪ asDNF C ∈ H := by
    simpa [asDNF, opposite] using neg
  simpa only [union_idempotent] using Syntax.cut left right

def Scoped (D : Family) (V : Finset Nat) : Prop :=
  ∀ X ∈ D, ∃ U, X = asDNF U ∧ Uses V U

theorem Scoped.mono {V W} (h : Scoped D V) (sub : V ⊆ W) : Scoped D W := by
  intro X hx
  obtain ⟨U, eq, use⟩ := h X hx
  exact ⟨U, eq, fun l hl => sub (use l hl)⟩

theorem base_case (entails : Semantic D (asDNF C)) (clean : ProperClause C)
    (scope : Scoped D (C.image Prod.fst)) (sub : D ⊆ H) : Syntax H (asDNF C) := by
  obtain ⟨a, off⟩ := (proper_iff _).mp clean
  have miss : ¬ Models D a := by
    intro ok
    obtain ⟨x, hx, on⟩ := (clause_iff C a).mp (entails a ok)
    exact off x hx on
  unfold Models at miss
  push Not at miss
  obtain ⟨X, hx, fail⟩ := miss
  obtain ⟨U, rfl, use⟩ := scope X hx
  apply Syntax.weaken (sub hx)
  apply image_mono
  intro x mem
  obtain ⟨y, hy, eq⟩ := mem_image.mp (use x mem)
  have no : a x.1 ≠ x.2 := fun on => fail ((clause_iff U a).mpr ⟨x, mem, on⟩)
  have same : x = y := by
    apply Prod.ext eq.symm
    have := off y hy
    rw [eq] at this
    exact Bool.eq_iff_iff.mpr (by cases h : a x.1 <;> simp_all)
  exact same ▸ hy

theorem resolve_local_with {P : Family → Nat → Prop} (allow : Nat → Prop)
    (line : ∀ {H l C}, P H l → (insert (asDNF C) H).card ≤ s → Syntax H (asDNF C) →
      (∀ x ∈ C, allow x.1) → P (insert (asDNF C) H) (l+1))
    (trim : ∀ {H G l}, P H l → G ⊆ H → P G l)
    (relax : ∀ {H l l'}, P H l → l ≤ l' → P H l')
    (n : Nat) (V : Finset Nat) (size : V.card ≤ n)
    (entails : Semantic D (asDNF C)) (clean : ProperClause C)
    (scope : Scoped D (V ∪ C.image Prod.fst)) (sub : D ⊆ H)
    (safe : ∀ i ∈ V, allow i) (goal : ∀ x ∈ C, allow x.1)
    (prev : P H l) (hspace : H.card + 2*n + 1 ≤ s) :
    P (insert (asDNF C) H) (l + nodes n) := by
  induction n generalizing V C H l with
  | zero =>
    have hv := card_eq_zero.mp (Nat.eq_zero_of_le_zero size)
    rw [hv, empty_union] at scope
    exact line prev ((card_insert_le ..).trans (by omega)) (base_case entails clean scope sub) goal
  | succ n ih =>
    by_cases empty : V = ∅
    · rw [empty, empty_union] at scope
      have h := line (C := C) prev ((card_insert_le ..).trans (by omega))
        (base_case entails clean scope sub) goal
      exact relax h (by have := nodes_pos (n+1); omega)
    obtain ⟨i, hi⟩ := nonempty_iff_ne_empty.mpr empty
    have fewer : (V.erase i).card ≤ n := by rw [card_erase_of_mem hi]; omega
    have rest : ∀ x ∈ V.erase i, allow x := fun x hx => safe _ (mem_erase.mp hx).2
    by_cases used : i ∈ C.image Prod.fst
    · have h := ih _ fewer entails clean (scope.mono (by grind)) sub rest goal prev (by omega)
      exact relax h (by rw [nodes]; omega)
    have branch (b : Bool) {G : Family} {t : Nat} (inc : D ⊆ G)
        (hp : P G t) (le : G.card + 2*n + 1 ≤ s) :
        P (insert (asDNF (insert (i, b) C)) G) (t + nodes n) := by
      refine ih _ fewer ?_ ?_ (scope.mono ?_) inc rest ?_ hp le
      · intro a ha
        obtain ⟨u, hu, fit⟩ := entails a ha
        exact ⟨u, image_mono _ (subset_insert _ _) hu, fit⟩
      · intro x hx ho
        rcases mem_insert.mp hx with rfl | old
        · rcases mem_insert.mp ho with eq | hc
          · simp [opposite] at eq
          · exact used (mem_image_of_mem Prod.fst hc)
        · rcases mem_insert.mp ho with eq | other
          · have e := congrArg Prod.fst eq
            exact used (mem_image.mpr ⟨x, old, e⟩)
          · exact clean x old other
      · rw [image_insert]
        simp only
        grind
      · intro x hx
        rcases mem_insert.mp hx with rfl | old
        · exact safe _ hi
        · exact goal _ old
    have yes := branch true sub prev (by omega)
    have sz := card_insert_le (asDNF (insert (i, true) C)) H
    have no := branch false (sub.trans (subset_insert ..)) yes (by omega)
    have sz' := card_insert_le (asDNF (insert (i, false) C)) (insert (asDNF (insert (i, true) C)) H)
    have last := line (C := C) no ((card_insert_le ..).trans (by omega))
      (binary_cut i (mem_insert_of_mem (mem_insert_self ..)) (mem_insert_self ..)) goal
    have keep := trim (G := insert (asDNF C) H) last (by grind)
    exact relax keep (by rw [nodes]; omega)

theorem resolve_local (n : Nat) (V : Finset Nat) (size : V.card ≤ n)
    (entails : Semantic D (asDNF C)) (clean : ProperClause C)
    (scope : Scoped D (V ∪ C.image Prod.fst)) (sub : D ⊆ H)
    (prev : Built Q 1 s H l Syntax) (hspace : H.card + 2*n + 1 ≤ s) :
    Built Q 1 s (insert (asDNF C) H) (l + nodes n) Syntax := by
  exact resolve_local_with (P := fun H l => Built Q 1 s H l Syntax) (fun _ => True)
    (fun h le why _ => h.line le (.inr why)) (fun h sub => h.erase sub)
    (fun h le => h.mono le) n V size entails clean scope sub (by simp) (by simp) prev hspace

theorem raise_bounds {s' k' : Nat} (hs : s ≤ s') (hk : k ≤ k')
    (h : Refutes Q k s Syntax d l) : Refutes Q k' s' Syntax d l := by
  obtain ⟨D, path, last⟩ := h
  have relax {E : Family} (ok : Within k s E) : Within k' s' E :=
    ⟨ok.1.trans hs, fun C hc T ht => (ok.2 C hc T ht).trans hk⟩
  refine ⟨D, ?_, last⟩
  clear last
  induction path with
  | idle ok => exact .idle (relax ok)
  | next _ step ok ih => exact ih.next step (relax ok)

end B0009.Resolution
