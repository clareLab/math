module

public import B0012.AddressMatrix
public import Mathlib.Data.Fintype.EquivFin

@[expose] public section

namespace B0012.Address
open Statements Finset

variable {m : ℕ}

noncomputable def tag (w : Var m) : ℕ := (Fintype.equivFin (Var m) w).val

theorem injective (m : ℕ) : Function.Injective (tag (m := m)) :=
  fun _ _ e => (Fintype.equivFin _).injective (Fin.ext e)

noncomputable def outerBits (m : ℕ) := univ.image (tag ∘ input (m := m))
noncomputable def selectors (m : ℕ) := univ.image (tag ∘ first (m := m))
noncomputable def query (m : ℕ) : Block :=
  (univ.image (tag ∘ table (m := m)), univ.image (tag ∘ last (m := m)))

theorem inputs (m : ℕ) : (outerBits m).card = m^3 := by
  have inj : Function.Injective (tag ∘ input (m := m)) := by
    intro x y e
    exact Sum.inl.inj (Sum.inl.inj (injective m e))
  rw [outerBits, card_image_of_injective _ inj, card_univ]
  simp [Addr, pow_succ, mul_assoc]

theorem existCount_le (m : ℕ) : (selectors m).card + (query m).2.card ≤ 11*m+7 := by
  unfold selectors query
  refine (Nat.add_le_add card_image_le card_image_le).trans ?_
  simp only [card_univ, XVar, SelectorVar, VVar, Fintype.card_prod, Fintype.card_sum,
    Fintype.card_fin, Fintype.card_bool]
  omega

theorem separate (m : ℕ) :
    Disjoint (outerBits m) (remaining (selectors m) (query m)) := by
  apply disjoint_left.mpr
  intro i hi
  obtain ⟨z, _, rfl⟩ := mem_image.mp hi
  simp [remaining, selectors, query, scope, Function.comp_def, (injective m).eq_iff,
    first, table, last, input]

theorem lift {J : Type} (ix : J → Var m) (inj : Function.Injective ix)
    (b : J → Bool) : ∃ z : Assignment, z ∘ tag ∘ ix = b := by
  classical
  let g := tag ∘ ix
  have unique : Function.Injective g := (injective m).comp inj
  let z (i : ℕ) := if h : ∃ j, g j = i then b h.choose else false
  refine ⟨z, ?_⟩
  funext j
  change z (g j) = b j
  have h : ∃ s, g s = g j := ⟨j, rfl⟩
  simp only [z, dite_eq_left h, unique h.choose_spec]

theorem read_matrix (m : ℕ) :
    ∃ f : CNF, Width f 3 ∧ vars f.toFinset ⊆ outerBits m ∪ remaining (selectors m) (query m) ∧
      ∀ a x u v, eval f (step (put a (selectors m) x) (query m) u v) = true ↔
        check (m := m) (a ∘ tag ∘ input) (x ∘ tag ∘ first) (u ∘ tag ∘ table) (v ∘ tag ∘ last) := by
  classical
  obtain ⟨f, w, inside, h⟩ := encoded m tag
  refine ⟨f, w, ?_, ?_⟩
  · intro j hj
    obtain ⟨c, hc, hit⟩ := mem_biUnion.mp hj
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hit)
    obtain ⟨z, hz⟩ := inside c (List.mem_toFinset.mp hc) l hl
    rw [← hz]
    rcases z with (z|z)|(z|z)
    · exact mem_union_left _ (mem_image_of_mem (tag ∘ input) (mem_univ z))
    · exact mem_union_right _ (mem_union_left _
        (mem_image_of_mem (tag ∘ first) (mem_univ z)))
    · exact mem_union_right _ (mem_union_right _ (mem_union_left _
        (mem_image_of_mem (tag ∘ table) (mem_univ z))))
    exact mem_union_right _ (mem_union_right _ (mem_union_right _ (mem_union_left _
      (mem_image_of_mem (tag ∘ last) (mem_univ z)))))
  intro a x u v
  rw [h]
  dsimp only
  apply iff_of_eq
  congr 1 <;> funext z <;>
    simp [step, put, selectors, query, Function.comp_def, (injective m).eq_iff,
      first, table, last, input, -Prod.exists, -Sum.exists]

end B0012.Address
