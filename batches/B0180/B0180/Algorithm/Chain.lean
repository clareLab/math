module

public import B0180.Algorithm.ChainTest
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

@[expose] public section

open B0041 B0041.Statements

namespace B0180.Ram

open B0041.Statements Finset

variable {d n Q base : ℕ} [NeZero d] {s : Fin d → Equiv.Perm (Fin n)}

def RowsTable (d j : ℕ) (v : ℕ → Fin d → ℤ) (i : ℕ) (σ : State) : Prop :=
  ∀ m < i, ∀ t : Fin d, σ.arrays (j + 2) (m * d + t.1) = v m t

def storeRow (j a : ℕ) : Command :=
  .loop 70 inputDim (.put j (.var 80 * inputDim + .var 70) (.get a (.var 70)))

omit [NeZero d] in
theorem index_ne {m i t t' : ℕ} (hm : m < i) (ht : t < d) :
    m * d + t ≠ i * d + t' := by
  intro h
  have : m * d + d ≤ i * d := by
    have := Nat.mul_le_mul_right d (show m + 1 ≤ i by omega)
    rw [Nat.add_mul, one_mul] at this
    exact this
  omega

omit [NeZero d] in
theorem index_ne' {i t t' : ℕ} (htt : t ≠ t') : i * d + t ≠ i * d + t' := by omega

omit [NeZero d] in
theorem triple_storeRow {F : State → Prop} {j a : ℕ} {v : ℕ → Fin d → ℤ} {i : ℕ}
    (h70 : VarStable F 70) (hj : ArrayStable F j) (hd : ∀ σ, F σ → inputDim.val Q base σ = d)
    (hi : ∀ σ, F σ → σ.arrays 1 80 = i) (hsl : ∀ σ, F σ → Slot d a (v i) σ) (hid : i < d)
    (hdQ : d * d + d < Q) :
    Triple Q base (storeRow j a) (fun σ => F σ ∧ RowsTable d j v i σ)
      (fun σ => F σ ∧ RowsTable d j v (i + 1) σ) (100 + d * 200) := by
  have hiQ : ∀ t < d, i * d + t < Q := fun t ht => by
    have := Nat.mul_le_mul_right d hid.le
    omega
  refine (Triple.loop (N := d) (T := 150) (I := fun u σ => (F σ ∧ RowsTable d j v i σ) ∧
      ∀ t : Fin d, t.1 < u → σ.arrays (j + 2) (i * d + t.1) = v i t)
    (fun σ h => by rw [hd σ h.1, Int.toNat_natCast])
    (fun σ h => ⟨h, fun _ h' => absurd h' (Nat.not_lt_zero _)⟩) fun u hu => ?_).mono
    (fun _ h => h) (fun σ h => ⟨h.1.1, fun m hm t => ?_⟩) ?_
  · refine (Triple.put fun σ hσ => ?_).mono (fun _ h => h) (fun _ h => h) (by
      simp only [inputDim, Term.toExpression_add, Term.toExpression_mul, Term.toExpression_var,
        Term.toExpression_get, Term.toExpression_input, Term.toExpression_ofNat,
        Expression.length, length_wrapExpression, length_systemCell]
      omega)
    obtain ⟨τ, ⟨⟨hF, hrows⟩, hpart⟩, rfl⟩ := hσ
    have hF' := h70 τ (u : ℤ) hF
    have e70 : (τ.write 1 70 u).arrays 1 70 = u := write_var_self _ _ _
    have hidx : (Term.var 80 * inputDim + Term.var 70).val Q base (τ.write 1 70 u) =
        ((i * d + u : ℕ) : ℤ) :=
      Term.val_add_nat (Term.val_mul_nat (Term.val_var_nat (hi _ hF')) (hd _ hF') (by
        have := Nat.mul_le_mul_right d hid.le
        omega)) (Term.val_var_nat e70) (hiQ u hu).le
    have ea : (τ.write 1 70 u).arrays (a + 2) u = v i ⟨u, hu⟩ := hsl _ hF' ⟨u, hu⟩
    rw [hidx, Term.val_get_nat a (Term.val_var_nat e70) (by omega), ea,
      emod_nat (hiQ u hu)]
    refine ⟨⟨hj _ _ _ hF', fun m hm t => ?_⟩, fun t ht => ?_⟩
    · rw [State.write_arrays, ite_eq_right (fun h => index_ne hm t.2 h.2),
        State.write_arrays, ite_eq_right (by omega)]
      exact hrows m hm t
    · rw [State.write_arrays]
      by_cases htu : t.1 = u
      · rw [ite_eq_left ⟨rfl, by rw [htu]⟩]
        have e : t = ⟨u, hu⟩ := Fin.ext htu
        rw [e]
      · rw [ite_eq_right (fun h => index_ne' htu h.2), State.write_arrays,
          ite_eq_right (by omega)]
        exact hpart t (by omega)
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hm with hm | hm
    · exact h.1.2 m hm t
    · subst hm
      exact h.2 t t.2
  · simp only [inputDim, Term.toExpression_input, Term.toExpression_ofNat, Expression.length,
      length_systemCell]
    omega


omit [NeZero d] in
theorem varStable_rows (j : ℕ) (v : ℕ → Fin d → ℤ) (i k : ℕ) :
    VarStable (RowsTable d j v i) k := fun σ x h m hm t => by
  show (σ.write 1 k x).arrays (j + 2) (m * d + t.1) = v m t
  rw [State.write_arrays, ite_eq_right (by omega)]
  exact h m hm t

omit [NeZero d] in
theorem arrayStable_rows {j j' : ℕ} (hj : j' ≠ j) (v : ℕ → Fin d → ℤ) (i : ℕ) :
    ArrayStable (RowsTable d j v i) j' := fun σ i' x h m hm t => by
  show (σ.write (j' + 2) i' x).arrays (j + 2) (m * d + t.1) = v m t
  rw [State.write_arrays, ite_eq_right (by omega)]
  exact h m hm t

theorem varStable_pivot (v : ℕ → Fin d → ℤ) (i k : ℕ) : VarStable (PivotTable v i) k :=
  fun σ x h m hm => by
    show (σ.write 1 k x).arrays 16 m = _
    rw [State.write_arrays, ite_eq_right (by omega)]
    exact h m hm

theorem arrayStable_pivot {j : ℕ} (hj : j ≠ 14) (v : ℕ → Fin d → ℤ) (i : ℕ) :
    ArrayStable (PivotTable v i) j := fun σ i' x h m hm => by
  show (σ.write (j + 2) i' x).arrays 16 m = _
  rw [State.write_arrays, ite_eq_right (by omega)]
  exact h m hm

def elimRows (v : ℕ → Fin d → ℤ) : ℕ → Fin d → ℤ := fun m => elimNum v m (v m)

theorem varStable_ytab (v : ℕ → Fin d → ℤ) (i k : ℕ) : VarStable (YTable v i) k :=
  varStable_rows 13 (elimRows v) i k

theorem arrayStable_ytab {j : ℕ} (hj : j ≠ 13) (v : ℕ → Fin d → ℤ) (i : ℕ) :
    ArrayStable (YTable v i) j := arrayStable_rows hj (elimRows v) i

structure ChainOuter (s : Fin d → Equiv.Perm (Fin n)) (x : Fin n) (R : ℕ) (K : State → Prop) :
    Prop where
  base : ∀ σ, K σ → BaseFrame s σ
  center : ∀ σ, K σ → σ.arrays 1 50 = (x.1 : ℤ)
  radius : ∀ σ, K σ → σ.arrays 1 90 = R
  size : ∀ σ, K σ → σ.arrays 1 95 = ((2 * R + 1) ^ d : ℕ)
  vars : ∀ k, 51 ≤ k → k ≤ 96 → k ≠ 90 → k ≠ 95 → VarStable K k
  arrays : ∀ j, 9 ≤ j → j ≤ 14 → ArrayStable K j

def Core (K : State → Prop) (i : ℕ) (f : ℤ) (σ : State) : Prop :=
  K σ ∧ σ.arrays 1 80 = i ∧ σ.arrays 1 89 = f

omit [NeZero d] in
theorem varStable_core {s : Fin d → Equiv.Perm (Fin n)} {x : Fin n} {R : ℕ} {K : State → Prop}
    (hK : ChainOuter s x R K) (i : ℕ) (f : ℤ) {k : ℕ} (h1 : 51 ≤ k) (h2 : k ≤ 96) (h3 : k ≠ 90)
    (h4 : k ≠ 95) (h5 : k ≠ 80) (h6 : k ≠ 89) : VarStable (Core K i f) k := fun σ v h =>
  ⟨hK.vars k h1 h2 h3 h4 σ v h.1, (write_var_ne (Ne.symm h5) v).trans h.2.1,
    (write_var_ne (Ne.symm h6) v).trans h.2.2⟩

omit [NeZero d] in
theorem arrayStable_core {s : Fin d → Equiv.Perm (Fin n)} {x : Fin n} {R : ℕ}
    {K : State → Prop} (hK : ChainOuter s x R K) (i : ℕ) (f : ℤ) {j : ℕ} (h1 : 9 ≤ j)
    (h2 : j ≤ 14) : ArrayStable (Core K i f) j := fun σ i' v h =>
  ⟨hK.arrays j h1 h2 σ i' v h.1, by rw [State.write_arrays, ite_eq_right (by omega)]; exact h.2.1,
    by rw [State.write_arrays, ite_eq_right (by omega)]; exact h.2.2⟩

def Tables (Λ : AddSubgroup (Fin d → ℤ)) (i : ℕ) (σ : State) : Prop :=
  RowsTable d 12 (cv Λ) i σ ∧ YTable (cv Λ) i σ ∧ PivotTable (cv Λ) i σ

theorem varStable_tables (Λ : AddSubgroup (Fin d → ℤ)) (i k : ℕ) : VarStable (Tables Λ i) k :=
  fun σ v h => ⟨varStable_rows 12 _ i k σ v h.1, varStable_ytab _ i k σ v h.2.1,
    varStable_pivot _ i k σ v h.2.2⟩

theorem arrayStable_tables (Λ : AddSubgroup (Fin d → ℤ)) (i : ℕ) {j : ℕ} (h1 : j ≠ 12)
    (h2 : j ≠ 13) (h3 : j ≠ 14) : ArrayStable (Tables Λ i) j := fun σ i' v h =>
  ⟨arrayStable_rows h1 _ i σ i' v h.1, arrayStable_ytab h2 _ i σ i' v h.2.1,
    arrayStable_pivot h3 _ i σ i' v h.2.2⟩

def LevelFrame (K : State → Prop) (Λ : AddSubgroup (Fin d → ℤ)) (i : ℕ) (σ : State) : Prop :=
  Core K i 1 σ ∧ Tables Λ i σ

theorem chainFrame_level {s : Fin d → Equiv.Perm (Fin n)} {x : Fin n} {R : ℕ}
    {K : State → Prop} (hK : ChainOuter s x R K) (Λ : AddSubgroup (Fin d → ℤ)) (i : ℕ) :
    ChainFrame s Λ x i (LevelFrame K Λ i) := by
  have hv : ∀ k, 51 ≤ k → k ≤ 96 → k ≠ 90 → k ≠ 95 → k ≠ 80 → k ≠ 89 →
      VarStable (LevelFrame K Λ i) k := fun k h1 h2 h3 h4 h5 h6 σ v h =>
    ⟨varStable_core hK i 1 h1 h2 h3 h4 h5 h6 σ v h.1, varStable_tables Λ i k σ v h.2⟩
  exact ⟨fun σ h => hK.base σ h.1.1, fun σ h => hK.center σ h.1.1, fun σ h => h.1.2.1,
    fun σ h => h.2.2.1, fun σ h => h.2.2.2,
    hv 51 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    hv 52 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    hv 53 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    hv 54 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    hv 55 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    hv 56 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    hv 70 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    hv 72 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    hv 73 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    hv 81 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    hv 82 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    hv 83 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    hv 84 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    hv 85 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    hv 96 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    fun σ i' v h => ⟨arrayStable_core hK i 1 (by decide) (by decide) σ i' v h.1,
      arrayStable_tables Λ i (by decide) (by decide) (by decide) σ i' v h.2⟩⟩

end B0180.Ram
