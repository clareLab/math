module

public import B0013.WideSize
public import B0013.Radii

@[expose] public section

namespace B0013.Wide
open Statements Finset

open Numbered

variable {A J : Type} [Numbered A] {h m n : Nat}

def tag (i : A) := (key i).val

theorem injective (A : Type) [Numbered A] : Function.Injective (tag (A := A)) :=
  fun _ _ e => key.injective (Fin.ext e)

def encode (R : Rows A) : CNF := R.map fun c => c.map fun l => (tag l.1, l.2)

theorem encoded (R : Rows A) (a : Assignment) : eval (encode R) a = true ↔ Sat (a ∘ tag) R := by
  simp [encode, eval, Sat, List.all_eq_true, List.any_eq_true]

theorem within {R : Rows A} {d b : Nat} (ok : SizeBound d R b) :
    Width (encode R) d ∧ (encode R).length ≤ b ∧ Indexed (encode R) (size A) := by
  refine ⟨?_, by simpa only [encode, List.length_map] using ok.count, ?_⟩
  · intro l hl
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hl
    simpa using ok.width _ hc
  intro l hl t ht
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hl
  obtain ⟨v, _, rfl⟩ := List.mem_map.mp ht
  exact (key v.1).isLt

def region [Numbered J] (f : J → A) := ((entries J).map (tag ∘ f)).toFinset

@[simp] theorem region_mem [Numbered J] (f : J → A) (w : A) :
    tag w ∈ region f ↔ ∃ j, f j = w := by simp [region, (injective A).eq_iff]

theorem region_card [Numbered J] {f : J → A} (inj : Function.Injective f) :
    (region f).card = size J := by
  have no : (entries J).Nodup := (List.nodup_finRange _).map key.symm.injective
  rw [region, List.toFinset_card_of_nodup (no.map ((injective A).comp inj)),
    List.length_map, length_entries]

def Y (h m n : Nat) := region (outside (h := h) (m := m) (n := n))
def X (h m n : Nat) := region (ask (h := h) (m := m) (n := n))
def later (h m n : Nat) : Block :=
  (region (cell (h := h) (m := m) (n := n)), region (answer (h := h) (m := m) (n := n)))
def initial (h m n : Nat) : Block := (Y h m n, X h m n)

def matrix (F : ThreeDNF h m n) := encode (emit F)

theorem scope_eq (h m n : Nat) :
    scope [initial h m n, later h m n] = range (size (Var h m n)) := by
  ext i
  rw [mem_range]
  constructor
  · intro hi
    simp only [initial, Y, X, later, scope, union_empty, mem_union, region, List.mem_toFinset,
      List.mem_map, listed, true_and, Function.comp_apply] at hi
    rcases hi with ⟨x, rfl⟩ | ⟨x, rfl⟩ | ⟨x, rfl⟩ | ⟨x, rfl⟩ <;> exact (key _).isLt
  intro lt
  let w : Var h m n := key.symm ⟨i, lt⟩
  have eq : tag w = i := by simp [tag, w]
  rw [← eq]
  simp only [initial, Y, X, later, scope, union_empty, mem_union, region_mem]
  rcases w with (x|x)|(x|x)
  · exact Or.inl ⟨x, rfl⟩
  · exact Or.inr (Or.inl ⟨x, rfl⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨x, rfl⟩))
  exact Or.inr (Or.inr (Or.inr ⟨x, rfl⟩))

theorem closed (pos : 0 < h) (F : ThreeDNF h m n) :
    vars (matrix F).toFinset ⊆ scope [initial h m n, later h m n] := by
  rw [scope_eq]
  intro i hi
  obtain ⟨c, hc, m⟩ := mem_biUnion.mp hi
  obtain ⟨l, hl, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp m)
  exact mem_range.mpr ((within (emit_size pos F)).2.2 _ (List.mem_toFinset.mp hc) _ hl)

theorem ordered (h m n : Nat) : Ordered (Y h m n) (X h m n) (later h m n) := by
  simp only [Ordered, remaining, scope, union_empty, Y, X, later]
  refine ⟨disjoint_left.mpr ?_, disjoint_left.mpr ?_, disjoint_left.mpr ?_⟩ <;>
    intro i hi <;>
    obtain ⟨w, _, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hi) <;>
    simp [Function.comp_apply, region_mem, outside, cell, ask, answer]

end B0013.Wide
