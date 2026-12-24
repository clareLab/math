module

public import B0015.Pruning.Recovery
public import B0015.Statements.Main

@[expose] public section

namespace B0015.Search

open B0015.Statements

def restrictLit (N : ℕ) (l : Lit) : Option (Literal (Fin N)) :=
  if h : l.1 < N then some (⟨l.1, h⟩, l.2) else none

def formulaAt (N : ℕ) (G : CNF) : Formula (Fin N) := G.map (List.filterMap (restrictLit N))

def formula (G : CNF) : Formula (Fin (varCount G)) := formulaAt (varCount G) G

def Bounded (N : ℕ) (G : CNF) : Prop := ∀ c ∈ G, ∀ l ∈ c, l.1 < N

private theorem start_le (L : List ℕ) (a : ℕ) : a ≤ L.foldl max a := by
  induction L generalizing a with
  | nil => exact le_refl a
  | cons b L ih => exact (le_max_left a b).trans (ih _)

private theorem mem_le {L : List ℕ} {x : ℕ} (a : ℕ) (h : x ∈ L) : x ≤ L.foldl max a := by
  induction L generalizing a with
  | nil => cases h
  | cons b L ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact (le_max_right a x).trans (start_le L _)
    · exact ih _ h

private theorem foldl_le {L : List ℕ} {a m : ℕ} (ha : a ≤ m) (h : ∀ x ∈ L, x ≤ m) :
    L.foldl max a ≤ m := by
  induction L generalizing a with
  | nil => exact ha
  | cons b L ih =>
    exact ih (max_le ha (h b (by simp))) fun x hx => h x (by simp [hx])

theorem mem_vars {G : CNF} {i : ℕ} : i ∈ vars G ↔ ∃ c ∈ G, ∃ l ∈ c, l.1 = i := by
  unfold vars
  rw [List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨l, hl, rfl⟩
    obtain ⟨c, hc, hl⟩ := List.mem_flatten.mp hl
    exact ⟨c, hc, l, hl, rfl⟩
  · rintro ⟨c, hc, l, hl, rfl⟩
    exact ⟨l, List.mem_flatten.mpr ⟨c, hc, hl⟩, rfl⟩

theorem bounded_varCount (G : CNF) : Bounded (varCount G) G := by
  intro c hc l hl
  unfold varCount
  exact mem_le 0 (List.mem_flatMap.mpr ⟨c, hc, List.mem_map_of_mem hl⟩)

theorem varCount_eq {G : CNF} {N : ℕ} (h : vars G = Finset.range N) : varCount G = N := by
  unfold varCount
  apply le_antisymm
  · apply foldl_le (Nat.zero_le N)
    intro x hx
    obtain ⟨c, hc, hx⟩ := List.mem_flatMap.mp hx
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hx
    have mem : l.1 ∈ vars G := mem_vars.mpr ⟨c, hc, l, hl, rfl⟩
    rw [h, Finset.mem_range] at mem
    exact mem
  · rcases N with _ | N
    · exact Nat.zero_le _
    · have mem : N ∈ vars G := by
        rw [h]
        exact Finset.mem_range.mpr (Nat.lt_succ_self N)
      obtain ⟨c, hc, l, hl, rfl⟩ := mem_vars.mp mem
      exact mem_le 0 (List.mem_flatMap.mpr ⟨c, hc, List.mem_map_of_mem hl⟩)

private theorem clause_back {N : ℕ} {c : Clause} (h : ∀ l ∈ c, l.1 < N) :
    (c.filterMap (restrictLit N)).map (fun l => (l.1.val, l.2)) = c := by
  induction c with
  | nil => rfl
  | cons l c ih =>
    have hl : l.1 < N := h l (by simp)
    have rest := ih fun m hm => h m (by simp [hm])
    simp [restrictLit, hl, rest]

theorem round_trip {N : ℕ} {G : CNF} (h : Bounded N G) :
    number (Equiv.refl (Fin N)) (formulaAt N G) = G := by
  induction G with
  | nil => rfl
  | cons c G ih =>
    exact congrArg₂ List.cons (clause_back (h c (by simp)))
      (ih fun c' hc' => h c' (by simp [hc']))

theorem formulaAt_exact {N : ℕ} {G : CNF} (h : Bounded N G)
    (shape : ∀ c ∈ G, c.length = 3 ∧ (c.map Prod.fst).Nodup) : Exact (formulaAt N G) := by
  intro c' hc'
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
  have back := clause_back (h c hc)
  obtain ⟨len, nd⟩ := shape c hc
  constructor
  · have size := congrArg List.length back
    rw [List.length_map] at size
    rw [size, len]
  · refine List.Nodup.of_map Fin.val ?_
    have eq : ((c.filterMap (restrictLit N)).map Prod.fst).map Fin.val =
        ((c.filterMap (restrictLit N)).map fun l => (l.1.val, l.2)).map Prod.fst := by
      simp [Function.comp_def]
    rw [eq, back]
    exact nd

theorem holds_formulaAt {N : ℕ} {G : CNF} (h : Bounded N G) (a : Assignment) :
    holds a G = accepts (formulaAt N G) (fun i => a i.val) := by
  change eval G a = _
  conv_lhs => rw [← round_trip h]
  exact eval_number (Equiv.refl (Fin N)) _ a

theorem wordBit_ofFn {N : ℕ} (x : Vec N) (i : ℕ) : wordBit (List.ofFn x) i = ext x i := by
  simp only [wordBit, ext, List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  by_cases h : i < N <;> simp [h]

theorem holds_ext {N : ℕ} {G : CNF} (h : Bounded N G) (x : Vec N) :
    holds (ext x) G = accepts (formulaAt N G) x := by
  rw [holds_formulaAt h]
  congr 1
  funext i
  simp [ext]

theorem holds_wordBit {N : ℕ} {G : CNF} (h : Bounded N G) (x : Vec N) :
    holds (wordBit (List.ofFn x)) G = accepts (formulaAt N G) x := by
  rw [← holds_ext h]
  congr 1
  funext i
  exact wordBit_ofFn x i

theorem sat_iff {N : ℕ} {G : CNF} (h : Bounded N G) :
    Sat G ↔ ∃ x : Vec N, accepts (formulaAt N G) x = true := by
  constructor
  · rintro ⟨a, ok⟩
    exact ⟨fun i => a i.val, (holds_formulaAt h a).symm.trans ok⟩
  · rintro ⟨x, ok⟩
    exact ⟨ext x, (holds_ext h x).trans ok⟩

theorem formula_exact {n : ℕ} {G : CNF} (h : Exact3 n G) : Exact (formula G) :=
  formulaAt_exact (bounded_varCount G) fun c hc => ⟨(h c hc).1, (h c hc).2.1⟩

theorem formula_sat_iff (G : CNF) : Sat G ↔ ∃ x, accepts (formula G) x = true :=
  sat_iff (bounded_varCount G)

theorem formula_wordBit (G : CNF) (x : Vec (varCount G)) :
    holds (wordBit (List.ofFn x)) G = accepts (formula G) x :=
  holds_wordBit (bounded_varCount G) x

end B0015.Search
