module

public import B0005.HittingSet
public import B0005.Kernel
public import B0005.PrefixCover
import Mathlib.Data.Fintype.BigOperators

@[expose] public section

namespace B0005

open Statements
open Finset

variable {ι : Type} [Fintype ι] {F H : ι → Finset Term}

def extensions (D : Finset Term) (p : Term) : Term :=
  D.biUnion fun t => if p ⊆ t ∧ (t \ p).card ≤ 1 then t \ p else ∅

theorem mem_extensions {D : Finset Term} {p : Term} {l : Literal} :
    l ∈ extensions D p ↔ l ∉ p ∧ insert l p ∈ D := by
  constructor
  · intro hl
    obtain ⟨t, ht, have_l⟩ := mem_biUnion.mp hl
    split at have_l
    · rename_i ok
      have eq : insert l p = t := by
        apply Subset.antisymm (insert_subset (mem_sdiff.mp have_l).1 ok.1)
        intro q hq
        by_cases hp : q ∈ p
        · exact mem_insert_of_mem hp
        · have e := card_le_one.mp ok.2 q (mem_sdiff.mpr ⟨hq,hp⟩) l have_l
          exact mem_insert.mpr (.inl e)
      exact ⟨(mem_sdiff.mp have_l).2, eq.symm ▸ ht⟩
    · simp at have_l
  · rintro ⟨fresh, present⟩
    refine mem_biUnion.mpr ⟨_, present, ?_⟩
    simp [fresh]

theorem Minimal.card_vars_sdiff_le (h : Minimal F)
    (cover : ∀ i, ∀ t ∈ F i, ∃ p ∈ H i, p ⊆ t ∧ (t \ p).card ≤ 1) :
    (vars F \ vars H).card ≤ ∑ i, (H i).card := by
  classical
  by_contra! lt
  let β := Σ i : ι, ↥(H i)
  let B (b : β) := extensions (F b.1) b.2.val
  have dim : Fintype.card β = ∑ i, (H i).card := by simp [β]
  obtain ⟨w, zero, ⟨v, hv, nv⟩, signs⟩ :=
    exists_signed_kernel_vector B (vars F \ vars H) (dim.trans_lt lt)
  obtain ⟨i, _, ht0⟩ := mem_biUnion.mp (mem_sdiff.mp hv).1
  obtain ⟨t, ht, hl0⟩ := mem_biUnion.mp ht0
  obtain ⟨l, hl, rfl⟩ := mem_image.mp hl0
  obtain ⟨a, weak, rest⟩ := h.erase_satisfiable i t ht l hl
  let b : Assignment := fun x => if w x = 0 then a x else decide (0 < w x)
  have fixed (j : ι) (p : Term) (hp : p ∈ H j) (q : Literal) (hq : q ∈ p) : w q.1 = 0 := by
    refine zero _ (fun member => (mem_sdiff.mp member).2 ?_)
    exact mem_biUnion.mpr ⟨j, mem_univ _, mem_biUnion.mpr
      ⟨_, hp, mem_image_of_mem _ hq⟩⟩
  have holds_of_agrees (j : ι) (u : Term) (hu : u ∈ F j)
      (agreement : ∀ q ∈ u, w q.1 = 0 → a q.1 = q.2) : Holds b (F j) := by
    by_cases changed : ∃ q ∈ u, w q.1 ≠ 0
    · obtain ⟨p,hp,sub,short⟩ := cover j u hu
      obtain ⟨q,hq,nz⟩ := changed
      have fresh : q ∉ p := fun member => nz (fixed j p hp q member)
      have mem : q ∈ B ⟨j,⟨p,hp⟩⟩ := by
        apply mem_biUnion.mpr
        refine ⟨u, hu, ?_⟩
        simp only [sub, short, and_self, ↓reduceIte]
        exact mem_sdiff.mpr ⟨hq,fresh⟩
      obtain ⟨z,hz,active,yes⟩ := signs _ ⟨q,mem,nz⟩
      refine ⟨insert z p, (mem_extensions.mp hz).2, fun e he => ?_⟩
      rcases mem_insert.mp he with rfl | ep
      · simpa only [b, active, ↓reduceIte] using yes
      · have kept := fixed j p hp e ep
        simpa only [b, kept, ↓reduceIte] using agreement e (sub ep) kept
    · refine ⟨u, hu, fun q hq => ?_⟩
      have kept : w q.1 = 0 := by_contradiction fun ne => changed ⟨q,hq,ne⟩
      simpa only [b, kept, ↓reduceIte] using agreement q hq kept
  apply h.unsat
  refine ⟨b, fun j => ?_⟩
  by_cases same : j = i
  · subst j
    exact holds_of_agrees i t ht (fun q hq kept => weak _ (mem_erase.mpr
      ⟨fun eq => nv (eq ▸ kept), hq⟩))
  · obtain ⟨u, hu, ok⟩ := rest j same
    exact holds_of_agrees j u hu (fun q hq _ => ok q hq)

theorem Minimal.card_vars_le {r : Nat} (h : Minimal F) (hr : 0 < r)
    (width : ∀ i, ∀ t ∈ F i, t.card ≤ r) :
    (vars F).card ≤ r * Fintype.card ι * ((Fintype.card ι - 1) * r + 1) ^ (r - 1) := by
  classical
  choose H size depth level using fun i =>
    exists_prefix_cover (h.exists_hitting_set width i) (r - 1)
  have cover (i : ι) (t : Term) (ht : t ∈ F i) : ∃ p ∈ H i, p ⊆ t ∧ (t \ p).card ≤ 1 := by
    obtain ⟨p, hp, sub, eq⟩ := level i t ht
    refine ⟨p, hp, sub, ?_⟩
    rw [card_sdiff_of_subset sub]
    have := width i t ht
    rcases eq with rfl | eq <;> omega
  let B := ((Fintype.card ι - 1) * r + 1) ^ (r - 1)
  have hc : ∑ i, (H i).card ≤ Fintype.card ι * B := by
    simpa using sum_le_card_nsmul univ (fun i => (H i).card) B (fun i _ => size i)
  have prefix_vars : (vars H).card ≤ (∑ i, (H i).card) * (r-1) := by
    rw [sum_mul]
    refine card_biUnion_le.trans (sum_le_sum (fun i _ => ?_))
    exact card_biUnion_le_card_mul _ _ _ (fun p hp => card_image_le.trans (depth i p hp))
  have split := card_le_card_sdiff_add_card (s := vars F) (t := vars H)
  calc
    _ ≤ _ := split.trans (Nat.add_le_add (h.card_vars_sdiff_le cover) prefix_vars)
    _ = r * ∑ i, (H i).card := by
      rw [Nat.add_comm, Nat.mul_comm _ (r-1), ← Nat.succ_mul, show (r - 1).succ = r by omega]
    _ ≤ r * (Fintype.card ι * B) := Nat.mul_le_mul_left _ hc
    _ = _ := (Nat.mul_assoc ..).symm

end B0005
