module

public import B0179.Machine.Entry

@[expose] public noncomputable section

namespace B0179.Machine

open B0177

open Matrix

universe u

namespace Multiplicity.Layout

variable {M : Machine} {m t n : ℕ} {β : ℝ} {d : Multiplicity M m t β} (A : d.Layout n)

theorem read_output {i : Fin n} (hi : A.row .merge i) :
    A.read (A.write (A.outputTarget i)) = A.outputTarget i := by
  obtain ⟨hj, h⟩ := A.bounds (by decide : Row.merge ≠ .unused) hi
  refine A.right _ ⟨hj, ?_⟩
  simp only [outputTarget, count] at h ⊢
  omega

theorem output_inj (i j : Fin n) (hi : A.row .merge i) (hj : A.row .merge j)
    (h : A.outputMap i = A.outputMap j) : i = j := by
  have he := congrArg (fun z => A.read z.2) h
  have hm := congrArg (fun z => z.1.val) h
  simp only [outputMap, A.read_output hi, A.read_output hj] at he
  simp only [outputTarget, Cell.mk.injEq] at he
  simp only [outputMap] at hm
  unfold row at hi hj
  exact A.read_inj (by rw [hi]; simp) (Cell.ext (hi.trans hj.symm) (by tauto) (by omega))

variable (F : Type u) [Field F]

theorem output_cover :
    projection F (A.row .merge) = ∑ s, (A.outputMatrix F s)ᵀ * A.outputMatrix F s :=
  (inverse_sum F _ A.outputMap A.output_inj).symm

theorem output_support (s : Fin 32) :
    A.outputMatrix F s = projection F (A.row .output) * A.outputMatrix F s *
      projection F (A.row .merge) := by
  refine injection_support F (fun i hi => ⟨hi.1, ?_⟩)
  simp only [row, outputMap, A.read_output hi.1]
  rfl

theorem output_counter (hk : 0 < M.counters) (s : Fin 32) :
    powers F (A.value ⟨0, hk⟩) * A.outputMatrix F s =
      A.outputMatrix F s * powers F (A.value ⟨0, hk⟩) := by
  apply injection_diagonal
  intro i hi
  have h : (A.read i).row = .merge := hi.1
  simp only [value, outputMap, A.read_output hi.1]
  simp [outputTarget, h]

variable (hr : M.Run (M.initial m) t)
  (hl : M.config (M.initial m) t = (M.final, M.initial m))

include hr hl

theorem final_time {i : Fin n} (hi : A.region 1 M.final i) : (A.read i).time = t := by
  have ht : (A.read i).time ≤ t := (A.bounds (by decide : Row.state 1 ≠ .unused) hi.1).1
  refine ht.eq_or_lt.resolve_right fun h => ?_
  have h₁ := hr.running _ h
  have h₂ := hr.halted
  rw [hl] at h₂
  rw [hi.2, show M.test M.final = none from h₂] at h₁
  contradiction

theorem mergeSource_info {s : Fin 2} {i : Fin n} (hi : A.mergeSource s i) :
    (A.mergeTarget s i).time ≤ m ∧
    ((A.mergeTarget s i).time < m ↔ s = 0) ∧
    (A.read i).row = (if s = 0 then Row.output else Row.state 1) ∧
    (A.read i).time = (if s = 0 then (A.mergeTarget s i).time + 1 else t) ∧
    d.Valid (A.mergeTarget s i) := by
  by_cases hs : s = 0
  · have h : A.positive i := by simpa [mergeSource, hs] using hi
    have hz := h.2
    obtain ⟨h₁, h₂⟩ := A.bounds (by decide : Row.output ≠ .unused) h.1
    have ht : (A.read i).time ≤ m := h₁
    simp only [mergeTarget, hs, ↓reduceIte, Valid, limit, count] at h₂ ⊢
    rw [show (A.read i).time = (A.read i).time - 1 + 1 by omega, pow_succ', mul_assoc] at h₂
    exact ⟨by omega, by simp; omega, h.1, by omega, by omega, h₂⟩
  · have h : A.region 1 M.final i := by simpa [mergeSource, hs] using hi
    have ht := A.final_time hr hl h
    have h₂ := (A.bounds (by decide : Row.state 1 ≠ .unused) h.1).2
    simp only [mergeTarget, hs, ↓reduceIte, Valid, limit, count, ht, one_ne_zero,
      d.final] at h₂ ⊢
    exact ⟨le_rfl, by simp, h.1, trivial, le_rfl, h₂⟩

theorem merge_inj (s u : Fin 2) (i j : Fin n) (hi : A.mergeSource s i) (hj : A.mergeSource u j)
    (h : A.write (A.mergeTarget s i) = A.write (A.mergeTarget u j)) : s = u ∧ i = j := by
  obtain ⟨_, hs, hi₁, hi₂, hi₃⟩ := A.mergeSource_info hr hl hi
  obtain ⟨_, hu, hj₁, hj₂, hj₃⟩ := A.mergeSource_info hr hl hj
  have he := congrArg A.read h
  rw [A.right _ hi₃, A.right _ hj₃] at he
  rw [he] at hs hi₂
  have hsu : s = u := by omega
  subst u
  have ho := congrArg Cell.offset he
  refine ⟨rfl, A.read_inj ?_ (Cell.ext (hi₁.trans hj₁.symm)
    (hi₂.trans hj₂.symm) ho)⟩
  rw [hi₁]
  split <;> simp

theorem merge_support (s : Fin 2) :
    A.mergeMatrix F s = projection F (A.row .merge) * A.mergeMatrix F s *
      projection F (A.mergeSource s) := by
  refine injection_support F (fun i hi => ⟨hi, ?_⟩)
  rw [row, A.right _ (A.mergeSource_info hr hl hi).2.2.2.2]
  rfl

theorem merge_inverse (s u : Fin 2) :
    (A.mergeMatrix F s)ᵀ * A.mergeMatrix F u =
      if s = u then projection F (A.mergeSource s) else 0 :=
  inverse_product F A.mergeSource (fun l i => A.write (A.mergeTarget l i))
    (A.merge_inj hr hl) s u

theorem merge_counter [CharZero F] (hk : 0 < M.counters) (s : Fin 2) :
    powers F (A.value ⟨0, hk⟩) * A.mergeMatrix F s =
      A.mergeMatrix F s * (if s = 0 then constant F 2⁻¹ else 1) *
        powers F (A.value ⟨0, hk⟩) := by
  by_cases hs : s = 0
  · simp only [hs, ↓reduceIte]
    apply injection_shift F Shift.down
    · intro i hi
      have h : A.positive i := hi
      have h' : (A.read i).row = .output := h.1
      simp only [value, A.right _ (A.mergeSource_info hr hl hi).2.2.2.2]
      simp [mergeTarget, h', Shift.apply]
    · intro _ i hi
      have h : A.positive i := hi
      have h' : (A.read i).row = .output := h.1
      simpa [value, h'] using Nat.pos_of_ne_zero h.2
  · simp only [hs, ↓reduceIte, Matrix.mul_one]
    apply injection_diagonal
    intro i hi
    have h : A.region 1 M.final i := by simpa [mergeSource, hs] using hi
    simp only [value, A.right _ (A.mergeSource_info hr hl hi).2.2.2.2]
    simp [mergeTarget, hs,
      h.1, A.final_time hr hl h, hl, initial]

end Multiplicity.Layout

end B0179.Machine
