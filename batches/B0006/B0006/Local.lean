module

public import B0006.Derivable
public import B0006.Step
public import B0006.Statements.Gap

@[expose] public section

namespace B0006
open Finset Statements

def nodes : Nat → Nat
  | 0 => 1
  | n+1 => nodes n + nodes n + 1

theorem nodes_pos (n : Nat) : 0 < nodes n := by cases n <;> simp [nodes]

variable {Q : BlockCNF} {D H : Family} {k w s l d n : Nat} {C : Clause}

theorem Derivable.line (prev : Derivable Q 1 s H l Syntactic)
    (hspace : (insert (asDNF C) H).card ≤ s)
    (why : asDNF C ∈ Q.image asDNF ∨ Syntactic H (asDNF C)) :
    Derivable Q 1 s (insert (asDNF C) H) (l+1) Syntactic := by
  obtain ⟨a, b, path, hlen⟩ := prev
  have good : Within 1 s (insert (asDNF C) H) := by
    refine ⟨hspace, ?_⟩
    intro X hx t ht
    rcases mem_insert.mp hx with rfl | old
    · obtain ⟨i, _, rfl⟩ := mem_image.mp ht
      exact (card_singleton _).le
    · exact path.last.2 X old t ht
  rcases why with download | infer
  · exact ⟨_, _, path.tail (.download download) good, Nat.succ_le_succ hlen⟩
  · exact ⟨_, _, path.tail (.infer infer) good, Nat.succ_le_succ hlen⟩

theorem binary_cut (i : Nat)
    (pos : asDNF (insert (i, true) C) ∈ H)
    (neg : asDNF (insert (i, false) C) ∈ H) : Syntactic H (asDNF C) := by
  have left : insert ({(i, true)} : Term) (asDNF C) ∈ H := by simpa [asDNF] using pos
  have right : asDNF (({(i, true)} : Term).image opposite) ∪ asDNF C ∈ H := by
    simpa [asDNF, opposite] using neg
  simpa only [union_idempotent] using Syntactic.cut left right

def Scoped (D : Family) (V : Finset Nat) : Prop :=
  ∀ X ∈ D, ∃ U, X = asDNF U ∧ Uses V U

theorem Scoped.mono {V W} (h : Scoped D V) (sub : V ⊆ W) : Scoped D W := by
  intro X hx
  obtain ⟨U, eq, use⟩ := h X hx
  exact ⟨U, eq, fun l hl => sub (use l hl)⟩

theorem base_case (entails : Semantic D (asDNF C)) (clean : ProperClause C)
    (scope : Scoped D (C.image Prod.fst)) (sub : D ⊆ H) : Syntactic H (asDNF C) := by
  obtain ⟨a, off⟩ := (proper_iff _).mp clean
  have miss : ¬ Models D a := by
    intro ok
    obtain ⟨x, hx, on⟩ := (clause_iff C a).mp (entails a ok)
    exact off x hx on
  unfold Models at miss
  push Not at miss
  obtain ⟨X, hx, fail⟩ := miss
  obtain ⟨U, rfl, use⟩ := scope X hx
  apply Syntactic.weaken (sub hx)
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

theorem resolve_local (n : Nat) (V : Finset Nat) (size : V.card ≤ n)
    (entails : Semantic D (asDNF C)) (clean : ProperClause C)
    (scope : Scoped D (V ∪ C.image Prod.fst)) (sub : D ⊆ H)
    (prev : Derivable Q 1 s H l Syntactic) (hspace : H.card + 2*n + 1 ≤ s) :
    Derivable Q 1 s (insert (asDNF C) H) (l + nodes n) Syntactic := by
  induction n generalizing V C H l with
  | zero =>
    have hv := card_eq_zero.mp (Nat.eq_zero_of_le_zero size)
    rw [hv, empty_union] at scope
    exact prev.line ((card_insert_le ..).trans (by omega))
      (.inr (base_case entails clean scope sub))
  | succ n ih =>
    by_cases empty : V = ∅
    · rw [empty, empty_union] at scope
      have h := prev.line (C := C) ((card_insert_le ..).trans (by omega))
        (.inr (base_case entails clean scope sub))
      exact h.mono (by have := nodes_pos (n+1); omega)
    obtain ⟨i, hi⟩ := nonempty_iff_ne_empty.mpr empty
    have fewer : (V.erase i).card ≤ n := by rw [card_erase_of_mem hi]; omega
    by_cases used : i ∈ C.image Prod.fst
    · have h := ih _ fewer entails clean (scope.mono (by grind)) sub prev (by omega)
      exact h.mono (by rw [nodes]; omega)
    have branch (b : Bool) {G : Family} {t : Nat} (inc : D ⊆ G)
        (hp : Derivable Q 1 s G t Syntactic) (le : G.card + 2*n + 1 ≤ s) :
        Derivable Q 1 s (insert (asDNF (insert (i, b) C)) G) (t + nodes n) Syntactic := by
      refine ih _ fewer ?_ ?_ (scope.mono ?_) inc hp le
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
    have yes := branch true sub prev (by omega)
    have sz := card_insert_le (asDNF (insert (i, true) C)) H
    have no := branch false (sub.trans (subset_insert ..)) yes (by omega)
    have sz' := card_insert_le (asDNF (insert (i, false) C)) (insert (asDNF (insert (i, true) C)) H)
    have last := no.line (C := C) ((card_insert_le ..).trans (by omega))
      (.inr (binary_cut i (mem_insert_of_mem (mem_insert_self ..)) (mem_insert_self ..)))
    have keep := last.erase (E := insert (asDNF C) H) (by grind)
    exact keep.mono (by rw [nodes]; omega)

theorem small_scope (cap : D.card ≤ s) (h : ∀ X ∈ D, Short w X) :
    ∃ V : Finset Nat, V.card ≤ s*w ∧ Scoped D V := by
  classical
  choose clauses ok using fun x : D => h _ x.property
  let fields (x : D) := (clauses x).image Prod.fst
  refine ⟨univ.biUnion fields, ?_, ?_⟩
  · have le := card_biUnion_le_card_mul univ fields w
      (fun x _ => card_image_le.trans (ok x).2.1)
    rw [card_univ, Fintype.card_coe] at le
    exact le.trans (Nat.mul_le_mul_right _ cap)
  · intro X hx
    refine ⟨_, (ok ⟨X, hx⟩).2.2, fun l hl => ?_⟩
    exact mem_biUnion.mpr ⟨⟨X, hx⟩, mem_univ _, mem_image_of_mem _ hl⟩

def syntaxSpace (s w : Nat) := s + 2*(s*w) + 1

theorem compile_clausal (width : ∀ A ∈ Q, ProperClause A ∧ A.card ≤ w)
    (path : DNFDerivation Q k s (Clausal w) ∅ D d l) :
    (∀ X ∈ D, Short w X) ∧ Derivable Q 1 (syntaxSpace s w) D (l * nodes (s*w)) Syntactic := by
  induction path with
  | refl => exact ⟨by simp, by rw [Nat.zero_mul]; exact Derivable.empty⟩
  | tail prev step valid ih =>
    obtain ⟨hold, built⟩ := ih
    cases step with
    | download src =>
      obtain ⟨A, ha, rfl⟩ := mem_image.mp src
      refine ⟨?_, ?_⟩
      · intro X hx
        rcases mem_insert.mp hx with rfl | old
        · exact ⟨A, (width A ha).1, (width A ha).2, rfl⟩
        · exact hold X old
      · have result := built.line (C := A)
          (valid.1.trans (by unfold syntaxSpace; omega)) (.inl (mem_image_of_mem _ ha))
        exact result.mono (by rw [Nat.add_mul, Nat.one_mul]; have := nodes_pos (s*w); omega)
    | infer reason =>
      obtain ⟨sem, info⟩ := reason
      refine ⟨?_, ?_⟩
      · intro X hx
        rcases mem_insert.mp hx with rfl | old
        · exact info
        · exact hold X old
      · obtain ⟨C, clean, _, rfl⟩ := info
        obtain ⟨V, cap, scope⟩ := small_scope prev.last.1 hold
        rw [Nat.add_mul, Nat.one_mul]
        exact resolve_local _ _ cap sem clean (scope.mono subset_union_left) (Subset.refl _)
          built (by have := prev.last.1; unfold syntaxSpace; omega)
    | forget _ =>
      exact ⟨fun _ h => hold _ (mem_erase.mp h).2, built.erase (erase_subset ..)⟩

theorem syntactic_of_clausal (width : ∀ A ∈ Q, ProperClause A ∧ A.card ≤ w)
    (source : Refutes Q k s (Clausal w) d l) :
    ∃ a b, Refutes Q 1 (syntaxSpace s w) Syntactic a b ∧ b ≤ l * nodes (s*w) := by
  obtain ⟨D, path, done⟩ := source
  exact (compile_clausal width path).2.refute done

theorem raise_bounds {s' k' : Nat} (hs : s ≤ s') (hk : k ≤ k')
    (h : Refutes Q k s Syntactic d l) : Refutes Q k' s' Syntactic d l := by
  obtain ⟨D, path, last⟩ := h
  have relax {E : Family} (ok : Within k s E) : Within k' s' E :=
    ⟨ok.1.trans hs, fun C hc T ht => (ok.2 C hc T ht).trans hk⟩
  refine ⟨D, ?_, last⟩
  clear last
  induction path with
  | refl ok => exact .refl (relax ok)
  | tail _ step ok ih => exact ih.tail step (relax ok)

end B0006
