module

public import B0179.Machine.Entry

@[expose] public noncomputable section

namespace B0179.Machine

open B0177

open Matrix

universe u

namespace Multiplicity.Layout

variable {M : Machine} {m t n : ℕ} {β : ℝ} {d : Multiplicity M m t β} (A : d.Layout n)

variable (hr : M.Run (M.initial m) t)
  {q : Fin M.states} {j : Fin M.counters} (hq : M.test q = some j)
  {b s : Fin 2} {i : Fin n}

include hr hq

theorem edge_info (hi : A.part s q b i) :
    (A.read i).time < t ∧
    M.edgeAt (M.initial m) (A.read i).time = M.edge q b ∧
    M.config (M.initial m) ((A.read i).time + 1) =
      M.move (M.edge q b) (M.config (M.initial m) (A.read i).time).2 := by
  obtain ⟨⟨hs, he⟩, hb⟩ := hi
  have ht : (A.read i).time ≤ t := (A.bounds (by simp : Row.state s ≠ .unused) hs).1
  have h₁ : M.test (M.config (M.initial m) (A.read i).time).1 = some j := by rw [he, hq]
  have h₂ : M.branch j (M.config (M.initial m) (A.read i).time).2 = b := by
    simpa only [tested, hq, value, hs, branch] using hb
  have h₃ : M.edgeAt (M.initial m) (A.read i).time = M.edge q b := by
    rw [edgeAt, h₁]
    change M.edge _ (M.branch _ _) = _
    rw [h₂, he]
  refine ⟨lt_of_le_of_ne ht ?_, h₃, ?_⟩
  · intro h
    rw [h, hr.halted] at h₁
    contradiction
  · rw [M.config_succ_of_test h₁, h₃]

theorem target_region {k : Fin n} {u : Fin 2} (hi : A.part s q b i)
    (hu : (A.read k).row = .state u) (ht : (A.read k).time = (A.read i).time + 1) :
    A.region u (M.edge q b).target k := by
  refine ⟨hu, ?_⟩
  rw [ht, (A.edge_info hr hq hi).2.2]
  rfl

theorem target_value {k : Fin n} {u : Fin 2} (hi : A.part s q b i)
    (hu : (A.read k).row = .state u) (ht : (A.read k).time = (A.read i).time + 1)
    (l : Fin M.counters) :
    A.value l k = ((M.edge q b).shift l).apply (A.value l i) := by
  simp only [value, hu, ht, hi.1.1, (A.edge_info hr hq hi).2.2, move]

omit hr hq in
theorem down_valid (hw : M.WellFormed) (hi : A.part s q b i)
    (l : Fin M.counters) (hl : (M.edge q b).shift l = .down) : 0 < A.value l i := by
  obtain ⟨h, rfl⟩ := hw _ _ _ hl
  have H := hi.2
  simp only [tested, h] at H
  by_contra! h'
  simp [Nat.eq_zero_of_le_zero h'] at H

theorem read_primary (a : Fin 32) (hi : A.part 0 q b i) :
    A.read (A.write (A.primaryTarget a i)) = A.primaryTarget a i := by
  have ht := (A.edge_info hr hq hi).1
  have h := (A.bounds (by decide : Row.state 0 ≠ .unused) hi.1.1).2
  refine A.right _ ⟨ht, ?_⟩
  simp only [primaryTarget, count, ↓reduceIte, d.primary_step _ ht] at h ⊢
  omega

theorem primary_inj (a a' : Fin 32) (i i' : Fin n)
    (hi : A.part 0 q b i) (hi' : A.part 0 q b i')
    (h : A.write (A.primaryTarget a i) = A.write (A.primaryTarget a' i')) :
    a = a' ∧ i = i' := by
  have he := congrArg A.read h
  rw [A.read_primary hr hq a hi, A.read_primary hr hq a' hi'] at he
  simp only [primaryTarget, Cell.mk.injEq] at he
  refine ⟨by omega, A.read_inj (by rw [hi.1.1]; simp) ?_⟩
  exact Cell.ext (hi.1.1.trans hi'.1.1.symm) (by omega) (by omega)

variable (F : Type u) [Field F]

theorem primary_support (a : Fin 32) :
    A.primaryMatrix F q b a = projection F (A.region 0 (M.edge q b).target) *
      A.primaryMatrix F q b a * projection F (A.part 0 q b) := by
  refine injection_support F (fun i hi => ⟨hi, A.target_region hr hq hi ?_ ?_⟩)
  all_goals rw [A.read_primary hr hq a hi]; rfl

theorem primary_inverse (a a' : Fin 32) :
    (A.primaryMatrix F q b a)ᵀ * A.primaryMatrix F q b a' =
      if a = a' then projection F (A.part 0 q b) else 0 :=
  inverse_product F (fun _ => A.part 0 q b) (fun l i => A.write (A.primaryTarget l i))
    (A.primary_inj hr hq) a a'

theorem primary_counter [CharZero F] (hw : M.WellFormed) (a : Fin 32) (l : Fin M.counters) :
    powers F (A.value l) * A.primaryMatrix F q b a =
      A.primaryMatrix F q b a *
        shiftMatrix (constant F 2) (constant F 2⁻¹) ((M.edge q b).shift l) *
          powers F (A.value l) := by
  refine injection_shift F _ (fun i hi => A.target_value hr hq (u := 0) hi ?_ ?_ l)
    (fun h _ hi => A.down_valid hw hi l h)
  all_goals rw [A.read_primary hr hq a hi]; rfl

end Multiplicity.Layout

end B0179.Machine
