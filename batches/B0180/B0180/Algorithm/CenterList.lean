module

public import B0180.Algorithm.CopyRows
public import B0180.Algorithm.Overlap

@[expose] public section

open B0041 B0041.Statements

namespace B0180.Ram

open Finset

variable {d n Q base K j : ℕ} [NeZero d] {s : Fin d → Equiv.Perm (Fin n)} {x : Fin n}
variable {G : State → Prop}

def listStore : Command :=
  .seq (.put 59 (2 * .var 195) (.var 121))
    (.seq (.put 59 (2 * .var 195 + 1) (.var 124)) (.assign 195 (.var 195 + 1)))

def listStep : Command :=
  .seq (.assign 121 (.var 175)) (.seq overlapCommand (.cond (.var 124) listStore .skip))

def listCommand : Command := .seq (.assign 195 0) (.loop 175 inputSize listStep)

def CenterTable (s : Fin d → Equiv.Perm (Fin n)) (K : ℕ) (g : ℕ → Fin n) (m : ℕ)
    (σ : State) : Prop :=
  ∀ u < m, σ.arrays 61 (2 * u) = ((g u).1 : ℤ) ∧
    σ.arrays 61 (2 * u + 1) = ((scl K (jOf s K (g u)) : ℕ) : ℤ)

def CenterListBelow (s : Fin d → Equiv.Perm (Fin n)) (K j : ℕ) (x : Fin n) (y : ℕ)
    (σ : State) : Prop :=
  ∃ (g : ℕ → Fin n) (m : ℕ), σ.arrays 1 195 = m ∧ m ≤ y ∧ CenterTable s K g m σ ∧
    (∀ u < m, ∀ u' < m, g u = g u' → u = u') ∧
    ∀ z : Fin n, (∃ u < m, g u = z) ↔ (z ∈ earlierCenters s K j x ∧ z.1 < y)

theorem centerTable_write {g : ℕ → Fin n} {m b i : ℕ} {σ : State} (h : CenterTable s K g m σ)
    (hb : b ≠ 59 ∨ 2 * m ≤ i) (v : ℤ) : CenterTable s K g m (σ.write (b + 2) i v) := by
  intro u hu
  obtain ⟨h1, h2⟩ := h u hu
  refine ⟨?_, ?_⟩
  · rw [State.write_arrays, ite_eq_right (by omega)]
    exact h1
  · rw [State.write_arrays, ite_eq_right (by omega)]
    exact h2

theorem centerTable_var {g : ℕ → Fin n} {m k : ℕ} {σ : State} (h : CenterTable s K g m σ)
    (v : ℤ) : CenterTable s K g m (σ.write 1 k v) := by
  intro u hu
  obtain ⟨h1, h2⟩ := h u hu
  refine ⟨?_, ?_⟩
  · rw [State.write_arrays, ite_eq_right (by omega)]
    exact h1
  · rw [State.write_arrays, ite_eq_right (by omega)]
    exact h2

structure ListInput (s : Fin d → Equiv.Perm (Fin n)) (K j : ℕ) (x : Fin n) (Q base : ℕ)
    (G : State → Prop) : Prop where
  size : ∀ σ, G σ → inputSize.val Q base σ = n
  region : ∀ σ, G σ → RegionTable s x (scl K j) σ
  history : ∀ σ, G σ → History s K j x.1 σ
  vars : ∀ k, k = 121 ∨ k = 123 ∨ k = 124 ∨ k = 175 ∨ k = 195 → VarStable G k
  table : ArrayStable G 59

theorem centerListBelow_var {y k : ℕ} (hk : k ≠ 195) :
    VarStable (CenterListBelow s K j x y) k := by
  rintro σ v ⟨g, m, h1, h2, h3, h4, h5⟩
  exact ⟨g, m, (write_var_ne (Ne.symm hk) _).trans h1, h2, centerTable_var h3 v, h4, h5⟩

def listCost (n : ℕ) := 100 + n * (600 + n * 350)

theorem triple_listCommand (hf : ListInput s K j x Q base G) (hx : x ∈ cent s K j)
    (hn : n * n + n < Q) :
    Triple Q base listCommand G (fun σ => G σ ∧ CenterListBelow s K j x n σ) (listCost n) := by
  let I := fun y σ => G σ ∧ CenterListBelow s K j x y σ
  have step : ∀ y < n, Triple Q base listStep (fun σ => I y σ ∧ σ.arrays 1 175 = y) (I (y + 1))
      (500 + n * 350) := by
    intro y hy
    let yv : Fin n := ⟨y, hy⟩
    let F := fun σ => I y σ ∧ σ.arrays 1 121 = (yv.1 : ℤ)
    have a1 : Triple Q base (.assign 121 (.var 175)) (fun σ => I y σ ∧ σ.arrays 1 175 = y) F
        20 :=
      (Triple.assign fun σ h => ⟨⟨hf.vars 121 (by omega) σ _ h.1.1,
        centerListBelow_var (by decide) σ _ h.1.2⟩, (write_var_self _ _ _).trans h.2⟩).mono
        (fun _ h => h) (fun _ h => h) (by simp [Expression.length])
    have ov := triple_overlap (Q := Q) (base := base) (F := F) (y := yv) hx hn
      ((hf.vars 123 (by omega)).and (centerListBelow_var (by decide)) |>.and
        (varStable_var (by decide) _))
      ((hf.vars 124 (by omega)).and (centerListBelow_var (by decide)) |>.and
        (varStable_var (by decide) _))
      (fun σ h => hf.size σ h.1.1) (fun σ h => hf.region σ h.1.1)
      (fun σ h => hf.history σ h.1.1) (fun σ h => h.2)
    let F2 := fun σ => F σ ∧ Stores (σ.arrays 1 124) (scl K (jOf s K yv))
      (yv ∈ earlierCenters s K j x)
    have yes : Triple Q base listStore (fun σ => F2 σ ∧ (Term.var 124).val Q base σ ≠ 0)
        (I (y + 1)) 300 := by
      rintro σ ⟨⟨⟨⟨hG, g, m, h195, hmy, ht, hinj, hmem⟩, h121⟩, hst⟩, hne⟩
      have hy' : yv ∈ earlierCenters s K j x :=
        (hst.ne_zero_iff (one_le_scl _ _)).1 hne
      have h124 : σ.arrays 1 124 = ((scl K (jOf s K yv) : ℕ) : ℤ) := hst.1 hy'
      have hm2 : 2 * m + 2 ≤ Q := by nlinarith
      let P0 := fun τ : State => G τ ∧ τ.arrays 1 195 = m ∧ τ.arrays 1 121 = (y : ℤ) ∧
        τ.arrays 1 124 = ((scl K (jOf s K yv) : ℕ) : ℤ) ∧ CenterTable s K g m τ
      have w0 : ∀ τ i v, 2 * m ≤ i → P0 τ → P0 (τ.write (59 + 2) i v) := by
        intro τ i v hi h
        refine ⟨hf.table τ i v h.1, ?_, ?_, ?_, centerTable_write h.2.2.2.2 (Or.inr hi) v⟩ <;>
          rw [State.write_arrays, ite_eq_right (by omega)]
        · exact h.2.1
        · exact h.2.2.1
        · exact h.2.2.2.1
      let P1 := fun τ : State => P0 τ ∧ τ.arrays 61 (2 * m) = (y : ℤ)
      have p1 : Triple Q base (.put 59 (2 * .var 195) (.var 121)) P0 P1 60 := by
        refine (Triple.put fun τ h => ?_).mono (fun _ h => h) (fun _ h => h)
          (by simp [Expression.length])
        rw [Term.val_mul_nat (Term.val_ofNat 2) (Term.val_var_nat h.2.1) (by omega),
          emod_nat (by omega), Term.val_var, h.2.2.1]
        exact ⟨w0 τ _ _ le_rfl h, by rw [State.write_arrays, ite_eq_left ⟨rfl, rfl⟩]⟩
      let P2 := fun τ : State => P1 τ ∧
        τ.arrays 61 (2 * m + 1) = ((scl K (jOf s K yv) : ℕ) : ℤ)
      have p2 : Triple Q base (.put 59 (2 * .var 195 + 1) (.var 124)) P1 P2 80 := by
        refine (Triple.put fun τ h => ?_).mono (fun _ h => h) (fun _ h => h)
          (by simp [Expression.length])
        rw [Term.val_add_nat (Term.val_mul_nat (Term.val_ofNat 2) (Term.val_var_nat h.1.2.1)
          (by omega)) (Term.val_ofNat 1) (by omega), emod_nat (by omega), Term.val_var,
          h.1.2.2.2.1]
        refine ⟨⟨w0 τ _ _ (by omega) h.1, ?_⟩, by rw [State.write_arrays, ite_eq_left ⟨rfl, rfl⟩]⟩
        rw [State.write_arrays, ite_eq_right (by omega)]
        exact h.2
      have p3 : Triple Q base (.assign 195 (.var 195 + 1)) P2 (I (y + 1)) 60 := by
        refine (Triple.assign fun τ h => ?_).mono (fun _ h => h) (fun _ h => h)
          (by simp [Expression.length])
        obtain ⟨⟨⟨hG', h195', h121', h124', ht'⟩, c0⟩, c1⟩ := h
        rw [Term.val_add_nat (Term.val_var_nat h195') (Term.val_ofNat 1) (by omega)]
        have old : ∀ w < m, g w ≠ yv := fun w hw hgw => by
          have := ((hmem (g w)).1 ⟨w, hw, rfl⟩).2
          rw [hgw] at this
          exact lt_irrefl y this
        refine ⟨hf.vars 195 (by omega) τ _ hG', Function.update g m yv, m + 1, write_var_self _ _ _,
          by omega, fun u hu => ?_, ?_, fun z => ?_⟩
        · have e1 : ∀ i, (τ.write 1 195 ((m + 1 : ℕ) : ℤ)).arrays 61 i = τ.arrays 61 i :=
            fun i => by rw [State.write_arrays, ite_eq_right (by omega)]
          rw [e1, e1]
          rcases Nat.lt_succ_iff_lt_or_eq.1 hu with hu | rfl
          · rw [Function.update_of_ne (by omega)]
            exact ht' u hu
          · rw [Function.update_self]
            exact ⟨c0.trans (by simp [yv]), c1⟩
        · intro u hu u' hu' he
          rcases Nat.lt_succ_iff_lt_or_eq.1 hu with hu | rfl <;>
            rcases Nat.lt_succ_iff_lt_or_eq.1 hu' with hu' | rfl
          · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)] at he
            exact hinj u hu u' hu' he
          · rw [Function.update_of_ne (by omega), Function.update_self] at he
            exact absurd he (old u hu)
          · rw [Function.update_self, Function.update_of_ne (by omega)] at he
            exact absurd he.symm (old u' hu')
          · rfl
        · constructor
          · rintro ⟨u, hu, rfl⟩
            rcases Nat.lt_succ_iff_lt_or_eq.1 hu with hu | rfl
            · rw [Function.update_of_ne (by omega)]
              obtain ⟨h1, h2⟩ := (hmem (g u)).1 ⟨u, hu, rfl⟩
              exact ⟨h1, by omega⟩
            · rw [Function.update_self]
              exact ⟨hy', by simp [yv]⟩
          · rintro ⟨h1, h2⟩
            rcases Nat.lt_succ_iff_lt_or_eq.1 h2 with h2 | h2
            · obtain ⟨u, hu, hgu⟩ := (hmem z).2 ⟨h1, h2⟩
              exact ⟨u, by omega, by rw [Function.update_of_ne (by omega)]; exact hgu⟩
            · exact ⟨m, by omega, by rw [Function.update_self]; exact Fin.ext h2.symm⟩
      exact (p1.seq (p2.seq p3)).mono (fun _ h => h) (fun _ h => h) (by omega) σ
        ⟨hG, h195, h121, h124, ht⟩
    have no : Triple Q base .skip (fun σ => F2 σ ∧ (Term.var 124).val Q base σ = 0)
        (I (y + 1)) 300 := by
      refine Triple.skip_of fun σ h => ?_
      obtain ⟨⟨⟨⟨hG, g, m, h195, hmy, ht, hinj, hmem⟩, h121⟩, hst⟩, h0⟩ := h
      have hy' : yv ∉ earlierCenters s K j x := fun hy' =>
        (hst.ne_zero_iff (one_le_scl _ _)).2 hy' h0
      refine ⟨hG, g, m, h195, by omega, ht, hinj, fun z => ?_⟩
      rw [hmem z]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨h1, by omega⟩
      · rintro ⟨h1, h2⟩
        refine ⟨h1, ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 h2 with h2 | h2
        · exact h2
        · exact absurd (show z = yv from Fin.ext h2) (fun e => hy' (e ▸ h1))
    refine (a1.seq (ov.seq (Triple.cond yes no))).mono (fun _ h => h) (fun _ h => h) ?_
    simp only [Term.toExpression_var, Expression.length]
    omega
  have a0 : Triple Q base (.assign 195 0) G (I 0) 8 := by
    refine Triple.assign fun σ h => ⟨hf.vars 195 (by omega) σ _ h, fun _ => x, 0,
      by rw [write_var_self]; rfl, le_rfl, fun u hu => absurd hu (Nat.not_lt_zero _),
      fun u hu => absurd hu (Nat.not_lt_zero _), fun z => ⟨fun ⟨u, hu, _⟩ =>
        absurd hu (Nat.not_lt_zero _), fun ⟨_, h'⟩ => absurd h' (Nat.not_lt_zero _)⟩⟩
  have lp := Triple.loop_var (Q := Q) (base := base) (k := 175) (e := inputSize) (N := n)
    (b := listStep) (T := 500 + n * 350) (P := I 0) (I := I)
    (fun σ h => by rw [hf.size σ h.1, Int.toNat_natCast]) (fun σ h => h)
    (fun y _ => (hf.vars 175 (by omega)).and (centerListBelow_var (by decide))) step
  refine (a0.seq lp).mono (fun _ h => h) (fun _ h => h) ?_
  simp only [listCost, inputSize, Term.toExpression_input, Term.toExpression_ofNat,
    Expression.length, length_systemCell]
  nlinarith

end B0180.Ram
