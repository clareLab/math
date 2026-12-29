module

public import B0180.Algorithm.VectorTable
public import B0180.Algorithm.Chain
import Mathlib.Tactic.Linarith

@[expose] public section

open B0041 B0041.Statements

namespace B0180.Ram

variable {d Q base R offset : ℕ} {F : State → Prop} {f : (Fin d → ℤ) → Fin d → ℤ}

def TableRows (offset R : ℕ) (f : (Fin d → ℤ) → Fin d → ℤ) (m : ℕ) (σ : State) : Prop :=
  ∀ j < m, ∀ t : Fin d, σ.arrays 25 ((offset + j) * d + t.1) = f (boxVec R j) t

def TableStable (F : State → Prop) (d offset : ℕ) : Prop :=
  ∀ σ j (t : Fin d) v, F σ → F (σ.write 25 ((offset + j) * d + t.1) v)

theorem varStable_tableRows (offset R : ℕ) (f : (Fin d → ℤ) → Fin d → ℤ) (m k : ℕ) :
    VarStable (TableRows offset R f m) k := fun σ v h j hj t => by
  rw [State.write_arrays, ite_eq_right (by omega)]
  exact h j hj t

theorem arrayStable_tableRows {a : ℕ} (ha : a ≠ 23) (offset R : ℕ)
    (f : (Fin d → ℤ) → Fin d → ℤ) (m : ℕ) : ArrayStable (TableRows offset R f m) a :=
  fun σ i v h j hj t => by
    rw [State.write_arrays, ite_eq_right (by omega)]
    exact h j hj t

theorem tableStable_vectorTable {o : ℕ} (h : o + (2 * R + 1) ^ d ≤ offset) :
    TableStable (VectorTable 23 o R f) d offset := by
  intro σ j t v ht k hk u
  have he : (o + k) * d + u.1 ≠ (offset + j) * d + t.1 := index_ne (by omega) u.2
  rw [State.write_arrays, ite_eq_right (fun h => he h.2)]
  exact ht k hk u

structure TableInput (d Q base offset R : ℕ) (F : State → Prop) : Prop where
  dim : ∀ σ, F σ → inputDim.val Q base σ = d
  start : ∀ σ, F σ → σ.arrays 1 109 = offset
  radius : ∀ σ, F σ → σ.arrays 1 110 = R
  size : ∀ σ, F σ → σ.arrays 1 111 = ((2 * R + 1) ^ d : ℕ)
  v70 : VarStable F 70
  v71 : VarStable F 71
  v108 : VarStable F 108
  a19 : ArrayStable F 19
  table : TableStable F d offset

structure TableBounds (d R offset Q : ℕ) : Prop where
  dim : d < Q
  radius : 2 * R + 1 ≤ Q
  address : (offset + (2 * R + 1) ^ d) * d + d < Q

def storeVector : Command :=
  .loop 70 inputDim
    (.put 23 ((.var 109 + .var 108) * inputDim + .var 70) (.get 22 (.var 70)))

theorem triple_storeVector (hf : TableInput d Q base offset R F)
    (hb : TableBounds d R offset Q) {m : ℕ} (hm : m < (2 * R + 1) ^ d) :
    Triple Q base storeVector
      (fun σ => ((F σ ∧ TableRows offset R f m σ) ∧ σ.arrays 1 108 = m) ∧
        Slot d 22 (f (boxVec R m)) σ)
      (fun σ => F σ ∧ TableRows offset R f (m + 1) σ) (100 + d * 250) := by
  let w := f (boxVec R m)
  let G := fun σ => ((F σ ∧ TableRows offset R f m σ) ∧ σ.arrays 1 108 = m) ∧ Slot d 22 w σ
  have g70 : VarStable G 70 :=
    ((hf.v70.and (varStable_tableRows _ _ _ _ _)).and
      (varStable_var (by decide) _)).and (varStable_slot _ _ _)
  let I := fun u σ => G σ ∧ ∀ t : Fin d, t.1 < u →
    σ.arrays 25 ((offset + m) * d + t.1) = w t
  refine (Triple.loop (I := I) (N := d) (T := 200)
    (fun σ h => by rw [hf.dim σ h.1.1.1, Int.toNat_natCast])
    (fun σ h => ⟨h, fun _ h' => absurd h' (Nat.not_lt_zero _)⟩) fun u hu => ?_).mono
    (fun _ h => h) (fun σ h => ⟨h.1.1.1.1, fun j hj t => ?_⟩) ?_
  · refine (Triple.put fun σ h => ?_).mono (fun _ h => h) (fun _ h => h)
      (by simp [inputDim, Expression.length])
    obtain ⟨τ, ⟨hg, hpart⟩, rfl⟩ := h
    have hg' := g70 τ (u : ℤ) hg
    let σ := τ.write 1 70 u
    have h70 : σ.arrays 1 70 = u := write_var_self _ _ _
    have hl := Nat.mul_le_mul_right d (Nat.add_le_add_left hm.le offset)
    have hle := Nat.le_mul_of_pos_right (offset + m) (show 0 < d by omega)
    have hq := hb.address
    have plus := Term.val_add_nat (Q := Q) (base := base)
      (Term.val_var_nat (hf.start σ hg'.1.1.1)) (Term.val_var_nat hg'.1.2) (by omega)
    have pos := Term.val_add_nat (Term.val_mul_nat plus (hf.dim σ hg'.1.1.1) (by omega))
      (Term.val_var_nat h70) (by omega)
    have ew : σ.arrays 24 u = w ⟨u, hu⟩ := hg'.2 ⟨u, hu⟩
    rw [pos, emod_nat (show (offset + m) * d + u < Q by omega),
      Term.val_get_nat 22 (Term.val_var_nat h70) (hu.trans hb.dim), ew]
    refine ⟨⟨⟨⟨hf.table σ m ⟨u, hu⟩ _ hg'.1.1.1, fun j hj t => ?_⟩, ?_⟩, ?_⟩,
      fun t ht => ?_⟩
    · have hlt : offset + j < offset + m := by omega
      rw [State.write_arrays, ite_eq_right (fun h => index_ne hlt t.2 h.2)]
      exact hg'.1.1.2 j hj t
    · rw [State.write_arrays, ite_eq_right (by omega)]
      exact hg'.1.2
    · exact arrayStable_slot (a := 22) (b := 23) (by decide) w σ _ _ hg'.2
    · rw [State.write_arrays]
      rcases Nat.lt_succ_iff_lt_or_eq.1 ht with h | h
      · rw [ite_eq_right (by omega), State.write_arrays, ite_eq_right (by omega)]
        exact hpart t h
      · rw [ite_eq_left ⟨rfl, by rw [h]⟩, show t = ⟨u, hu⟩ from Fin.ext h]
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
    · exact h.1.1.1.2 j hj t
    · exact h.2 t t.2
  · simp only [inputDim, Term.toExpression_input, Term.toExpression_ofNat,
      Expression.length, length_systemCell]
    omega

end B0180.Ram
