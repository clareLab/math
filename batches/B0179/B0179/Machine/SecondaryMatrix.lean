module

public import B0179.Machine.Edge
public import B0179.Machine.Copies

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

theorem read_secondary {a : Fin 64} (hn : (M.edge q b).label ≠ .divide)
    (ha : (M.edge q b).label.Active a) (hi : A.part (sourceSide a) q b i) :
    A.read (A.write (A.secondaryTarget (M.edge q b).label a i)) =
      A.secondaryTarget (M.edge q b).label a i := by
  obtain ⟨ht, he, _⟩ := A.edge_info hr hq hi
  have H := d.secondary_step _ ht
  rw [he] at H
  refine A.right _ ⟨ht, ?_⟩
  refine position_lt hn ha (A.secondary_offset hi) ?_
  generalize (M.edge q b).label = l at hn ha H ⊢
  cases l <;> exact H

theorem secondary_inj (hn : (M.edge q b).label ≠ .divide) (a a' : Fin 64)
    (ha : (M.edge q b).label.Active a) (ha' : (M.edge q b).label.Active a')
    (i i' : Fin n) (hi : A.part (sourceSide a) q b i) (hi' : A.part (sourceSide a') q b i')
    (h : A.write (A.secondaryTarget (M.edge q b).label a i) =
      A.write (A.secondaryTarget (M.edge q b).label a' i')) : a = a' ∧ i = i' := by
  have he := congrArg A.read h
  rw [A.read_secondary hr hq hn ha hi, A.read_secondary hr hq hn ha' hi'] at he
  have ht : (A.read i).time = (A.read i').time := Nat.succ.inj (congrArg Cell.time he)
  have ho : position (d.secondary (A.read i).time) (M.edge q b).label a (A.read i).offset =
      position (d.secondary (A.read i').time) (M.edge q b).label a' (A.read i').offset :=
    congrArg Cell.offset he
  have hk := A.secondary_offset hi
  rw [ht] at ho hk
  obtain ⟨rfl, h₁⟩ := position_injective ha ha' hk (A.secondary_offset hi') ho
  exact ⟨rfl, A.read_inj (by rw [hi.1.1]; simp)
    (Cell.ext (hi.1.1.trans hi'.1.1.symm) ht h₁)⟩

theorem read_divide (hl : (M.edge q b).label = .divide) (hi : A.part 1 q b i) :
    A.read (A.divideMap i).2 = A.divideTarget i := by
  obtain ⟨ht, he, _⟩ := A.edge_info hr hq hi
  have H := d.secondary_step _ ht
  rw [he, hl] at H
  change d.secondary (A.read i).time = 32 * d.secondary ((A.read i).time + 1) at H
  have h := (A.bounds (by decide : Row.state 1 ≠ .unused) hi.1.1).2
  refine A.right _ ⟨ht, ?_⟩
  simp only [divideTarget, count, one_ne_zero, ↓reduceIte] at h ⊢
  omega

theorem divide_inj (hl : (M.edge q b).label = .divide)
    (i i' : Fin n) (hi : A.part 1 q b i) (hi' : A.part 1 q b i')
    (h : A.divideMap i = A.divideMap i') : i = i' := by
  have he := congrArg (fun z => A.read z.2) h
  have hm := congrArg (fun z => z.1.val) h
  rw [A.read_divide hr hq hl hi, A.read_divide hr hq hl hi'] at he
  simp only [divideTarget, Cell.mk.injEq] at he
  simp only [divideMap] at hm
  exact A.read_inj (by rw [hi.1.1]; simp)
    (Cell.ext (hi.1.1.trans hi'.1.1.symm) (by omega) (by omega))

variable (F : Type u) [Field F]

theorem secondary_inverse (hn : (M.edge q b).label ≠ .divide) {a a' : Fin 64}
    (ha : (M.edge q b).label.Active a) (ha' : (M.edge q b).label.Active a') :
    (A.secondaryMatrix F q b a)ᵀ * A.secondaryMatrix F q b a' =
      if a = a' then projection F (A.part (sourceSide a) q b) else 0 := by
  let S := {l // (M.edge q b).label.Active l}
  have H := inverse_product F (fun l : S => A.part (sourceSide l.val) q b)
    (fun l i => A.write (A.secondaryTarget (M.edge q b).label l.val i))
    (fun l l' i i' hi hi' h => by
      obtain ⟨h₁, h₂⟩ := A.secondary_inj hr hq hn l.val l'.val l.property l'.property i i' hi hi' h
      exact ⟨Subtype.ext h₁, h₂⟩) ⟨a, ha⟩ ⟨a', ha'⟩
  have he : (⟨a, ha⟩ : S) = ⟨a', ha'⟩ ↔ a = a' := Subtype.ext_iff
  simpa only [secondaryMatrix, hn, ↓reduceIte, he] using H

theorem secondary_cover (hl : (M.edge q b).label = .divide) :
    projection F (A.part 1 q b) = ∑ a : Fin 32,
      (A.secondaryMatrix F q b (a.castLE (by decide)))ᵀ *
        A.secondaryMatrix F q b (a.castLE (by decide)) := by
  simp only [secondaryMatrix, hl, ↓reduceIte, Fin.val_castLE, ← Fin.ext_iff]
  exact (inverse_sum F _ A.divideMap (A.divide_inj hr hq hl)).symm

theorem secondary_support {a : Fin 64} (ha : (M.edge q b).label.Active a) :
    A.secondaryMatrix F q b a = projection F (A.region 1 (M.edge q b).target) *
      A.secondaryMatrix F q b a * projection F (A.part (sourceSide a) q b) := by
  unfold secondaryMatrix
  split
  · next hl =>
    have hs : sourceSide a = 1 := by
      rw [hl] at ha
      simp [sourceSide, show a.val < 32 from ha]
    rw [hs]
    refine injection_support F (fun i hi => ⟨hi.1, A.target_region hr hq hi.1 ?_ ?_⟩)
    all_goals rw [A.read_divide hr hq hl hi.1]; rfl
  · next hn =>
    refine injection_support F (fun i hi => ⟨hi, A.target_region hr hq hi ?_ ?_⟩)
    all_goals rw [A.read_secondary hr hq hn ha hi]; rfl

theorem secondary_counter [CharZero F] (hw : M.WellFormed) {a : Fin 64}
    (ha : (M.edge q b).label.Active a) (l : Fin M.counters) :
    powers F (A.value l) * A.secondaryMatrix F q b a =
      A.secondaryMatrix F q b a *
        shiftMatrix (constant F 2) (constant F 2⁻¹) ((M.edge q b).shift l) *
          powers F (A.value l) := by
  unfold secondaryMatrix
  split
  · next hl =>
    refine injection_shift F _ (fun i hi => A.target_value hr hq (u := 1) hi.1 ?_ ?_ l)
      (fun h _ hi => A.down_valid hw hi.1 l h)
    all_goals rw [A.read_divide hr hq hl hi.1]; rfl
  · next hn =>
    refine injection_shift F _ (fun i hi => A.target_value hr hq (u := 1) hi ?_ ?_ l)
      (fun h _ hi => A.down_valid hw hi l h)
    all_goals rw [A.read_secondary hr hq hn ha hi]; rfl

end Multiplicity.Layout

end B0179.Machine
