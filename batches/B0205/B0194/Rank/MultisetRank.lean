module

public import Mathlib.Data.Multiset.DershowitzManna
public import Mathlib.Logic.Small.List
public import Mathlib.SetTheory.Ordinal.Family
public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.Data.Finset.Dedup

@[expose] public noncomputable section

namespace B0194

open Multiset

abbrev Weight := Multiset Ordinal.{0}

namespace Weight

variable {a b c d : Weight} {i j : Ordinal.{0}}

theorem add_right (h : IsDershowitzMannaLT a b) (c : Weight) :
    IsDershowitzMannaLT (a + c) (b + c) := by
  obtain ⟨x, y, z, hz, rfl, rfl, h⟩ := h
  exact ⟨x + c, y, z, hz, add_right_comm .., add_right_comm .., h⟩

theorem add_left (a : Weight) (h : IsDershowitzMannaLT b c) :
    IsDershowitzMannaLT (a + b) (a + c) := by
  rw [add_comm a, add_comm a]
  exact add_right h a

theorem lt_singleton (h : ∀ j ∈ a, j < i) : IsDershowitzMannaLT a {i} :=
  ⟨0, a, {i}, by simp, (zero_add a).symm, (zero_add _).symm,
    fun j hj => ⟨i, by simp, h j hj⟩⟩

theorem mem_lt_of_lt_singleton (h : IsDershowitzMannaLT a {i}) (hj : j ∈ a) : j < i := by
  obtain ⟨x, y, z, hz, rfl, he, h⟩ := h
  have hc := congrArg Multiset.card he
  rw [card_singleton, card_add] at hc
  have hp := card_pos.mpr hz
  have hx : x = 0 := card_eq_zero.mp (by omega)
  subst x
  rw [zero_add] at he hj
  obtain ⟨k, hk, hl⟩ := h _ hj
  rw [← he, mem_singleton] at hk
  exact hk ▸ hl

theorem lt_add (a : Weight) (hb : b ≠ 0) : IsDershowitzMannaLT a (a + b) :=
  ⟨a, 0, b, hb, (add_zero _).symm, rfl, by simp⟩

theorem small_predecessors (a : Weight) :
    Small.{0} {b : Weight // IsDershowitzMannaLT b a} := by
  classical
  obtain ⟨o, ho⟩ := a.toFinset.finite_toSet.bddAbove
  have hb (i : Ordinal.{0}) (hi : i ∈ a) : i ≤ o := ho (by simpa using hi)
  have he (b : {b : Weight // IsDershowitzMannaLT b a}) :
      ∀ i ∈ b.val.toList, i ≤ o := by
    rcases b with ⟨b, x, y, z, _, rfl, rfl, h⟩
    intro i hi
    rcases mem_add.mp (mem_toList.mp hi) with hi | hi
    · exact hb _ (mem_add.mpr (.inl hi))
    obtain ⟨j, hj, hij⟩ := h _ hi
    exact hij.le.trans (hb _ (mem_add.mpr (.inr hj)))
  apply small_of_injective (f := fun b =>
    b.val.toList.attach.map fun i => (⟨i.val, he b _ i.property⟩ : Set.Iic o))
  intro b c h
  have hh := congrArg (List.map (Subtype.val : Set.Iic o → Ordinal)) h
  simp only [List.map_map, Function.comp_def] at hh
  exact Subtype.ext (by simpa using congrArg (fun l : List Ordinal => (l : Weight)) hh)

def height (a : Weight) : Ordinal.{0} :=
  wellFounded_isDershowitzMannaLT.fix
    (C := fun _ : Weight => Ordinal.{0})
    (fun b f => ⨆ c : {c // IsDershowitzMannaLT c b}, Order.succ (f _ c.2)) a

theorem height_lt (h : IsDershowitzMannaLT a b) : height a < height b := by
  let _ := small_predecessors b
  have he : height b =
      ⨆ c : {c // IsDershowitzMannaLT c b}, Order.succ (height c) := by
    unfold height
    rw [WellFounded.fix_eq]
  rw [he]
  exact (Order.lt_succ _).trans_le (Ordinal.le_iSup
    (fun c : {c // IsDershowitzMannaLT c b} => Order.succ (height c)) ⟨a, h⟩)

def degree (a : Weight) : Ordinal.{0} := Order.succ (height a)

theorem degree_lt (h : IsDershowitzMannaLT a b) : degree a < degree b :=
  Order.succ_lt_succ (height_lt h)

theorem lt_degree_of_mem (hi : i ∈ a) : i < degree a := by
  have hm : StrictMono (fun j : Ordinal.{0} => height {j}) := by
    intro j k hj
    exact height_lt (lt_singleton (by simpa using hj))
  have hl := hm.id_le i
  obtain ⟨s, rfl⟩ := exists_cons_of_mem hi
  rw [← singleton_add]
  apply Order.lt_succ_of_le
  rcases eq_or_ne s 0 with rfl | hs
  · simpa using hl
  exact hl.trans (height_lt (lt_add _ hs)).le

theorem lt_degree_singleton (i : Ordinal.{0}) : i < degree {i} :=
  lt_degree_of_mem (by simp)

theorem lt_degree_add (a : Weight) (hb : b ≠ 0) : degree a < degree (a + b) :=
  degree_lt (lt_add a hb)

end Weight

end B0194
