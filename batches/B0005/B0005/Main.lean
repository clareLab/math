module

public import B0005.Bound

@[expose] public section

namespace B0005

open Statements
open Finset

theorem Statements.MinimallyUnsatisfiable.minimal {D : Finset (Finset Term)}
    (h : MinimallyUnsatisfiable D) (clean : ∀ d ∈ D, ∀ t ∈ d, ∀ l ∈ t, opposite l ∉ t) :
    Minimal (fun i : D => i.val) := by
  refine ⟨fun i t ht => ⟨fun n => decide ((n, true) ∈ t), ?_⟩,
    fun ⟨a, good⟩ => h.1 ⟨a, fun d hd => good ⟨d, hd⟩⟩, fun i t ht l hl => ?_⟩
  · rintro ⟨n, (_ | _)⟩ lit
    · exact decide_eq_false (clean _ i.property t ht _ lit)
    · exact decide_eq_true lit
  obtain ⟨a, sat⟩ := h.2 i i.property t ht _ (erase_ssubset hl)
  have other (j : D) (ji : j ≠ i) : Holds a j :=
    sat _ (mem_insert_of_mem (mem_erase.mpr ⟨fun e => ji (Subtype.ext e), j.property⟩))
  obtain ⟨v, hv, yes⟩ := sat _ (mem_insert_self ..)
  rcases mem_insert.mp hv with rfl | old
  · exact ⟨a, yes, other⟩
  refine (h.1 ⟨a, fun d hd => ?_⟩).elim
  by_cases di : d = i
  · exact di ▸ ⟨v, (mem_erase.mp old).2, yes⟩
  exact other ⟨d, hd⟩ (fun e => di (congrArg Subtype.val e))

theorem card_varSet_le : ExplicitBound := by
  intro r D hr width clean hD
  have bound := (hD.minimal clean).card_vars_le hr (fun i => width i i.property)
  have eq : varSet D = vars (fun i : D => i.val) := by
    ext
    simp [varSet, vars]
  rw [eq, ← Fintype.card_coe D, Nat.mul_comm r (Fintype.card D - 1)]
  exact bound

theorem card_varSet_le_pow : NordstromRazborov := by
  intro r D hr width clean hD
  refine (card_varSet_le r D hr width clean hD).trans ?_
  cases eq : D.card with
  | zero => simp
  | succ m =>
    rw [Nat.add_sub_cancel]
    calc
      _ ≤ r * (m + 1) * (r * (m + 1)) ^ (r - 1) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by nlinarith) _)
      _ = _ := by
        rw [Nat.mul_comm, ← Nat.pow_succ, show (r - 1).succ = r by omega]

end B0005
