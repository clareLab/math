module

public import B0180.Algorithm.Greedy
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

@[expose] public section

open B0041 B0041.Statements

namespace B0180.Ram

open B0041.Statements Finset

variable {d n Q base : ℕ} {s : Fin d → Equiv.Perm (Fin n)}

theorem reachSet_point_iff {x y : Fin n} {m : ℕ} : ReachSet s (fun z => z = x) m y ↔ Reach s y x
      m :=
  ⟨fun ⟨_, hz, h⟩ => hz ▸ h, fun h => ⟨x, rfl, h⟩⟩

def MarkTable (M : Fin n → Prop) (σ : State) : Prop :=
  ∀ z : Fin n, IsFlag (σ.arrays 8 z.1) (M z)

theorem triple_markCommand (hb : Sizes d n Q base) (hQ4 : 4 ≤ Q) {F : State → Prop}
    {M N : Fin n → Prop}
    (hF : ∀ σ j i v, (j = 1 ∧ i = 43) ∨ j = 8 → F σ → F (σ.write j i v))
    (hin : ∀ σ, F σ → Input s σ) :
    Triple Q base markCommand
      (fun σ => (F σ ∧ ∀ z : Fin n, IsFlag (σ.arrays 4 z.1) (N z)) ∧ MarkTable M σ)
      (fun σ => (F σ ∧ ∀ z : Fin n, IsFlag (σ.arrays 4 z.1) (N z)) ∧
        MarkTable (fun z => M z ∨ N z) σ) (100 + n * 300) := by
  have hq := hb.q
  refine (Triple.loop (N := n) (T := 250) (I := fun y σ =>
      (F σ ∧ ∀ z : Fin n, IsFlag (σ.arrays 4 z.1) (N z)) ∧
        ∀ z : Fin n, IsFlag (σ.arrays 8 z.1) (if z.1 < y then M z ∨ N z else M z))
    (fun σ h => by rw [val_inputSize (hin σ h.1.1) hb, Int.toNat_natCast])
    (fun σ h => ⟨h.1, fun z => by simpa using h.2 z⟩) fun y hy => ?_).mono (fun _ h => h)
    (fun σ ⟨h, hp⟩ => ⟨h, fun z => by simpa [z.2] using hp z⟩) (by
      simp only [inputSize, Term.toExpression_input, Term.toExpression_ofNat, Expression.length,
        length_systemCell]
      omega)
  refine (Triple.put fun σ ⟨τ, ⟨⟨hFτ, hN⟩, hp⟩, hσ⟩ => ?_).mono (fun _ h => h) (fun _ h => h)
    (by
      simp only [Term.toExpression_add, Term.toExpression_sub, Term.toExpression_mul,
        Term.toExpression_var, Term.toExpression_get, Expression.length, length_wrapExpression,
        length_systemCell]
      omega)
  subst hσ
  have h43 : (τ.write 1 43 y).arrays 1 43 = y := write_var_self _ _ _
  have hyQ : y < Q := by omega
  have f6 := val_flag_get (j := 6) (base := base) h43 hyQ (by
    rw [State.write_arrays, ite_eq_right (by omega)]
    have := hp ⟨y, hy⟩
    rw [ite_eq_right (lt_irrefl y)] at this
    exact this)
  have f2 := val_flag_get (j := 2) (base := base) h43 hyQ (by
    rw [State.write_arrays, ite_eq_right (by omega)]
    exact hN ⟨y, hy⟩)
  have hv := isFlag_or hQ4 f6 f2
  rw [Term.val_var, h43, emod_nat hyQ]
  refine ⟨⟨hF _ _ _ _ (Or.inr rfl) (hF _ _ _ _ (Or.inl ⟨rfl, rfl⟩) hFτ), fun z => ?_⟩,
    fun z => ?_⟩
  · rw [State.write_arrays, ite_eq_right (by omega), State.write_arrays, ite_eq_right (by omega)]
    exact hN z
  · rw [State.write_arrays]
    by_cases hz : z.1 = y
    · rw [ite_eq_left ⟨rfl, hz⟩, ite_eq_left (by omega)]
      have e : z = ⟨y, hy⟩ := Fin.ext hz
      subst e
      simp only [Term.val_add, Term.val_sub, Term.val_mul] at hv ⊢
      exact hv
    · rw [ite_eq_right (fun h => hz h.2), State.write_arrays, ite_eq_right (by omega)]
      have := hp z
      by_cases hzy : z.1 < y
      · rw [ite_eq_left hzy] at this
        rwa [ite_eq_left (by omega)]
      · rw [ite_eq_right hzy] at this
        rwa [ite_eq_right (by omega)]

def CandP (s : Fin d → Equiv.Perm (Fin n)) (C : Fin n → Prop) (r : ℕ) (y : Fin n) : Prop :=
  DefectFree s y (aB d * r) ∧ ¬ C y

open Classical in
noncomputable def CandSet (s : Fin d → Equiv.Perm (Fin n)) (C : Fin n → Prop) (r : ℕ) :
    Finset (Fin n) := univ.filter (CandP s C r)

def Marked (s : Fin d → Equiv.Perm (Fin n)) (C : Fin n → Prop) (r x : ℕ) (z : Fin n) : Prop :=
  ∃ y : Fin n, y.1 < x ∧ inSep s (CandSet s C r) r y ∧ Reach s z y r

def CoreFrame (s : Fin d → Equiv.Perm (Fin n)) (C : Fin n → Prop) (r : ℕ) (σ : State) : Prop :=
  GreedyFrame s C r σ ∧ SourceFlags 4 (CandP s C r) σ

theorem CoreFrame.write_var {C : Fin n → Prop} {r k : ℕ} {σ : State} (h : CoreFrame s C r σ)
    (h36 : k ≠ 36) (h40 : k ≠ 40) (v : ℤ) : CoreFrame s C r (σ.write 1 k v) :=
  ⟨h.1.write_var h36 h40 v, sourceFlags_write_var h.2 v⟩

theorem CoreFrame.write_array {C : Fin n → Prop} {r j i : ℕ} {σ : State}
    (h : CoreFrame s C r σ) (hj : j = 7 ∨ j = 8 ∨ j = 9) (v : ℤ) :
    CoreFrame s C r (σ.write j i v) :=
  ⟨h.1.write_array (by omega) (by omega) (by omega) (by omega) v,
    sourceFlags_write_other h.2 (by omega) v⟩

theorem CoreFrame.reach {C : Fin n → Prop} {r a : ℕ} {σ : State} (h : CoreFrame s C r σ) :
    CoreFrame s C r ((reachCommand a).exec Q base σ) :=
  ⟨h.1.reach, h.2.exec (reachCommand_writesArray a (by decide) (by decide))⟩

def GreedyState (s : Fin d → Equiv.Perm (Fin n)) (C : Fin n → Prop) (r x : ℕ) (σ : State) :
    Prop :=
  (CoreFrame s C r σ ∧ SourceFlags 5 (fun _ : Fin n => False) σ) ∧ MarkTable (Marked s C r x) σ ∧
    ∀ x' : Fin n, x'.1 < x → IsFlag (σ.arrays 9 x'.1) (inSep s (CandSet s C r) r x')

theorem markTable_write_other {M : Fin n → Prop} {σ : State} {j i : ℕ} (h : MarkTable M σ)
    (hj : j ≠ 8) (v : ℤ) : MarkTable M (σ.write j i v) := fun z => by
  rw [State.write_arrays, ite_eq_right (fun h' => hj h'.1.symm)]
  exact h z

theorem cent_write_other {P : Fin n → Prop} {x : ℕ} {σ : State} {j i : ℕ}
    (h : ∀ x' : Fin n, x'.1 < x → IsFlag (σ.arrays 9 x'.1) (P x')) (hj : j ≠ 9) (v : ℤ) :
    ∀ x' : Fin n, x'.1 < x → IsFlag ((σ.write j i v).arrays 9 x'.1) (P x') := fun x' hx' => by
  rw [State.write_arrays, ite_eq_right (fun h' => hj h'.1.symm)]
  exact h x' hx'

theorem cent_write_self {P : Fin n → Prop} {x : ℕ} (hx : x < n) {σ : State} {v : ℤ}
    (h : ∀ x' : Fin n, x'.1 < x → IsFlag (σ.arrays 9 x'.1) (P x')) (hv : IsFlag v (P ⟨x, hx⟩)) :
    ∀ x' : Fin n, x'.1 < x + 1 → IsFlag ((σ.write 9 x v).arrays 9 x'.1) (P x') := fun x' hx' => by
  rw [State.write_arrays]
  by_cases hxx : x'.1 = x
  · rw [ite_eq_left ⟨rfl, hxx⟩]
    have e : x' = ⟨x, hx⟩ := Fin.ext hxx
    subst e
    exact hv
  · rw [ite_eq_right (fun h' => hxx h'.2)]
    exact h x' (by omega)

theorem marked_succ {C : Fin n → Prop} {r x : ℕ} (hx : x < n) (z : Fin n) :
    Marked s C r (x + 1) z ↔ Marked s C r x z ∨
      (inSep s (CandSet s C r) r ⟨x, hx⟩ ∧ Reach s z ⟨x, hx⟩ r) := by
  constructor
  · rintro ⟨y, hy, hi, hn⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hy with h | h
    · exact Or.inl ⟨y, h, hi, hn⟩
    · have e : y = ⟨x, hx⟩ := Fin.ext h
      subst e
      exact Or.inr ⟨hi, hn⟩
  · rintro (⟨y, hy, hi, hn⟩ | ⟨hi, hn⟩)
    · exact ⟨y, by omega, hi, hn⟩
    · exact ⟨⟨x, hx⟩, by simp, hi, hn⟩

theorem inSep_iff_marked {C : Fin n → Prop} {r x : ℕ} (hx : x < n) :
    inSep s (CandSet s C r) r ⟨x, hx⟩ ↔ CandP s C r ⟨x, hx⟩ ∧ ¬ Marked s C r x ⟨x, hx⟩ := by
  classical
  rw [inSep_iff]
  constructor
  · rintro ⟨hm, hno⟩
    refine ⟨(mem_filter.1 hm).2, fun ⟨y, hy, hi, hn⟩ => hno y (Fin.lt_def.2 hy) hi hn⟩
  · rintro ⟨hc, hno⟩
    exact ⟨mem_filter.2 ⟨mem_univ _, hc⟩, fun y hy hi hn => hno ⟨y, Fin.lt_def.1 hy, hi, hn⟩⟩

def CentPartial (s : Fin d → Equiv.Perm (Fin n)) (C : Fin n → Prop) (r x : ℕ) (σ : State) :
    Prop :=
  ∀ x' : Fin n, x'.1 < x → IsFlag (σ.arrays 9 x'.1) (inSep s (CandSet s C r) r x')

theorem triple_chooseCommand (hb : Sizes d n Q base) (hQ4 : 4 ≤ Q) {C : Fin n → Prop} {r x : ℕ}
    (hx : x < n) (hsep : inSep s (CandSet s C r) r ⟨x, hx⟩) :
    Triple Q base chooseCommand (fun σ => GreedyState s C r x σ ∧ σ.arrays 1 42 = x)
      (GreedyState s C r (x + 1)) (1000 + n * 500 + r * (300 + n * (300 + d * 4000))) := by
  have hq := hb.q
  have hxQ : x < Q := by omega
  have c1 : Triple Q base (.put 7 (.var 42) 1)
      (fun σ => GreedyState s C r x σ ∧ σ.arrays 1 42 = x)
      (fun σ => ((CoreFrame s C r σ ∧ SourceFlags 5 (fun _ : Fin n => False) σ) ∧
        MarkTable (Marked s C r x) σ ∧ CentPartial s C r (x + 1) σ) ∧ σ.arrays 1 42 = x) 50 :=
    (Triple.put fun σ ⟨⟨⟨hC, hS⟩, hM, hc⟩, h42⟩ => by
      rw [Term.val_var, h42, emod_nat hxQ, Term.val_ofNat, Nat.cast_one]
      exact ⟨⟨⟨hC.write_array (by omega) _, sourceFlags_write_other hS (by omega) _⟩,
        markTable_write_other hM (by omega) _, cent_write_self hx hc (isFlag_one.congr
          ⟨fun _ => hsep, fun _ => trivial⟩)⟩, by
        rw [State.write_arrays, ite_eq_right (by omega), h42]⟩).mono (fun _ h => h)
      (fun _ h => h) (by simp [Expression.length])
  have c2 : Triple Q base (.put 5 (.var 42) 1)
      (fun σ => ((CoreFrame s C r σ ∧ SourceFlags 5 (fun _ : Fin n => False) σ) ∧
        MarkTable (Marked s C r x) σ ∧ CentPartial s C r (x + 1) σ) ∧ σ.arrays 1 42 = x)
      (fun σ => ((CoreFrame s C r σ ∧ SourceFlags 5 (fun z : Fin n => z = ⟨x, hx⟩) σ) ∧
        MarkTable (Marked s C r x) σ ∧ CentPartial s C r (x + 1) σ) ∧ σ.arrays 1 42 = x) 50 :=
    (Triple.put fun σ ⟨⟨⟨hC, hS⟩, hM, hc⟩, h42⟩ => by
      rw [Term.val_var, h42, emod_nat hxQ, Term.val_ofNat, Nat.cast_one]
      refine ⟨⟨⟨hC.write_array (by omega) _, sourceFlags_write_self (x := ⟨x, hx⟩) hS
        (isFlag_one.congr ⟨fun _ => rfl, fun _ => trivial⟩) fun z hz => ⟨False.elim, hz⟩⟩,
        markTable_write_other hM (by omega) _, cent_write_other hc (by omega) _⟩, ?_⟩
      rw [State.write_arrays, ite_eq_right (by omega), h42]).mono (fun _ h => h)
      (fun _ h => h) (by simp [Expression.length])
  have c3 : Triple Q base (.assign 26 (.var 40))
      (fun σ => ((CoreFrame s C r σ ∧ SourceFlags 5 (fun z : Fin n => z = ⟨x, hx⟩) σ) ∧
        MarkTable (Marked s C r x) σ ∧ CentPartial s C r (x + 1) σ) ∧ σ.arrays 1 42 = x)
      (fun σ => (((CoreFrame s C r σ ∧ SourceFlags 5 (fun z : Fin n => z = ⟨x, hx⟩) σ) ∧
        MarkTable (Marked s C r x) σ ∧ CentPartial s C r (x + 1) σ) ∧ σ.arrays 1 42 = x) ∧
        σ.arrays 1 26 = r) 20 :=
    (Triple.assign fun σ ⟨⟨⟨hC, hS⟩, hM, hc⟩, h42⟩ => ⟨⟨⟨⟨hC.write_var (by decide)
      (by decide) _, sourceFlags_write_var hS _⟩, markTable_write_other hM (by omega) _,
      cent_write_other hc (by omega) _⟩, (write_var_ne (by decide) _).trans h42⟩, by
        rw [write_var_self, Term.val_var, hC.1.2.2]⟩).mono (fun _ h => h) (fun _ h => h)
      (by simp [Expression.length])
  have c4 : Triple Q base (reachCommand 5)
      (fun σ => (((CoreFrame s C r σ ∧ SourceFlags 5 (fun z : Fin n => z = ⟨x, hx⟩) σ) ∧
        MarkTable (Marked s C r x) σ ∧ CentPartial s C r (x + 1) σ) ∧ σ.arrays 1 42 = x) ∧
        σ.arrays 1 26 = r)
      (fun σ => (((CoreFrame s C r σ ∧ SourceFlags 5 (fun z : Fin n => z = ⟨x, hx⟩) σ) ∧
        CentPartial s C r (x + 1) σ ∧ σ.arrays 1 42 = x) ∧
        ReachTable s (fun z : Fin n => z = ⟨x, hx⟩) r σ) ∧ MarkTable (Marked s C r x) σ)
      (200 + n * 100 + r * (300 + n * (300 + d * 4000))) := by
    intro σ ⟨⟨⟨⟨hC, hS⟩, hM, hc⟩, h42⟩, h26⟩
    obtain ⟨⟨_, hN⟩, hcost⟩ := triple_reachCommand (s := s) (S := fun z : Fin n => z = ⟨x, hx⟩)
      (l := r) hb (a := 5) (by decide) σ ⟨⟨hC.1.1.1, hS⟩, h26⟩
    have hw := reachCommand_writesArray 5 (j := 7) (by decide) (by decide)
    refine ⟨⟨⟨⟨⟨hC.reach, hS.exec (reachCommand_writesArray 5 (by decide) (by decide))⟩,
      fun x' hx' => ?_, var_exec (reachCommand_writesVar 5 (by decide)) h42⟩, hN⟩,
      SourceFlags.exec (a := 6) (reachCommand_writesArray 5 (by decide) (by decide)) hM⟩, hcost⟩
    have e : ((reachCommand 5).exec Q base σ).arrays 9 = σ.arrays 9 :=
      Command.exec_array_eq _ 7 hw σ
    rw [e]
    exact hc x' hx'
  have c5 : Triple Q base (.put 5 (.var 42) 0)
      (fun σ => (((CoreFrame s C r σ ∧ SourceFlags 5 (fun z : Fin n => z = ⟨x, hx⟩) σ) ∧
        CentPartial s C r (x + 1) σ ∧ σ.arrays 1 42 = x) ∧
        ReachTable s (fun z : Fin n => z = ⟨x, hx⟩) r σ) ∧ MarkTable (Marked s C r x) σ)
      (fun σ => (((CoreFrame s C r σ ∧ SourceFlags 5 (fun _ : Fin n => False) σ) ∧
        CentPartial s C r (x + 1) σ) ∧ ∀ z : Fin n, IsFlag (σ.arrays 4 z.1)
          (ReachSet s (fun z : Fin n => z = ⟨x, hx⟩) r z)) ∧ MarkTable (Marked s C r x) σ) 50 :=
    (Triple.put fun σ ⟨⟨⟨⟨hC, hS⟩, hc, h42⟩, hN⟩, hM⟩ => by
      rw [Term.val_var, h42, emod_nat hxQ, Term.val_ofNat, Nat.cast_zero]
      refine ⟨⟨⟨⟨hC.write_array (by omega) _, sourceFlags_write_self (x := ⟨x, hx⟩) hS
        (isFlag_zero.congr ⟨False.elim, False.elim⟩) fun z hz => ⟨hz, False.elim⟩⟩,
        cent_write_other hc (by omega) _⟩, fun z => ?_⟩, markTable_write_other hM (by omega) _⟩
      rw [State.write_arrays, ite_eq_right (by omega)]
      exact hN z).mono (fun _ h => h) (fun _ h => h) (by simp [Expression.length])
  have c6 := triple_markCommand (s := s) (Q := Q) (base := base) hb hQ4
    (F := fun σ => (CoreFrame s C r σ ∧ SourceFlags 5 (fun _ : Fin n => False) σ) ∧
      CentPartial s C r (x + 1) σ) (M := Marked s C r x)
    (N := ReachSet s (fun z : Fin n => z = ⟨x, hx⟩) r)
    (fun σ j i v hj ⟨⟨hC, hS⟩, hc⟩ => by
      rcases hj with ⟨rfl, rfl⟩ | rfl
      · exact ⟨⟨hC.write_var (by decide) (by decide) _, sourceFlags_write_var hS _⟩,
          cent_write_other hc (by omega) _⟩
      · exact ⟨⟨hC.write_array (by omega) _, sourceFlags_write_other hS (by omega) _⟩,
          cent_write_other hc (by omega) _⟩)
    (fun σ h => h.1.1.1.1.1.1)
  refine (c1.seq (c2.seq (c3.seq (c4.seq (c5.seq c6))))).mono (fun _ h => h)
    (fun σ ⟨⟨⟨hCS, hc⟩, _⟩, hM⟩ => ⟨hCS, fun z => (hM z).congr ?_, hc⟩) (by nlinarith)
  beta_reduce
  rw [marked_succ hx, reachSet_point_iff]
  exact or_congr_right ⟨fun h => ⟨hsep, h⟩, fun h => h.2⟩

theorem GreedyState.write_var {C : Fin n → Prop} {r x k : ℕ} {σ : State}
    (h : GreedyState s C r x σ) (h36 : k ≠ 36) (h40 : k ≠ 40) (v : ℤ) :
    GreedyState s C r x (σ.write 1 k v) :=
  ⟨⟨h.1.1.write_var h36 h40 v, sourceFlags_write_var h.1.2 v⟩,
    markTable_write_other h.2.1 (by omega) v, cent_write_other h.2.2 (by omega) v⟩

theorem triple_greedyStep (hb : Sizes d n Q base) (hQ4 : 4 ≤ Q) {C : Fin n → Prop} {r x : ℕ}
    (hx : x < n) :
    Triple Q base greedyStep (fun σ => ∃ τ, GreedyState s C r x τ ∧ σ = τ.write 1 42 x)
      (GreedyState s C r (x + 1)) (2000 + n * 500 + r * (300 + n * (300 + d * 4000))) := by
  have hq := hb.q
  have hxQ : x < Q := by omega
  have hval : ∀ σ, GreedyState s C r x σ → σ.arrays 1 42 = x →
      IsFlag ((Term.get 4 (.var 42) * (1 - Term.get 6 (.var 42))).val Q base σ)
        (inSep s (CandSet s C r) r ⟨x, hx⟩) := by
    intro σ h h42
    have f4 := val_flag_get (j := 4) (base := base) h42 hxQ (h.1.1.2 ⟨x, hx⟩)
    have f6 := val_flag_get (j := 6) (base := base) h42 hxQ (h.2.1 ⟨x, hx⟩)
    have hv := isFlag_and_not hQ4 f4 f6
    simp only [Term.val_mul, Term.val_sub, Term.val_ofNat, Nat.cast_one]
    exact hv.congr (inSep_iff_marked hx).symm
  refine (Triple.cond (T₁ := 1000 + n * 500 + r * (300 + n * (300 + d * 4000))) (T₂ := 50)
    (P := fun σ => GreedyState s C r x σ ∧ σ.arrays 1 42 = x) ?_ ?_).mono (fun σ ⟨τ, hτ, hσ⟩ => by
      subst hσ
      exact ⟨hτ.write_var (by decide) (by decide) _, write_var_self _ _ _⟩) (fun _ h => h) (by
      simp only [Term.toExpression_mul, Term.toExpression_sub, Term.toExpression_var,
        Term.toExpression_get, Term.toExpression_ofNat, Expression.length, length_wrapExpression,
        length_systemCell]
      omega)
  · by_cases hsep : inSep s (CandSet s C r) r ⟨x, hx⟩
    · exact (triple_chooseCommand hb hQ4 hx hsep).mono (fun σ h => h.1) (fun _ h => h) le_rfl
    · intro σ ⟨⟨h, h42⟩, hv⟩
      exact absurd ((hval σ h h42).ne_zero_iff.1 hv) hsep
  · by_cases hsep : inSep s (CandSet s C r) r ⟨x, hx⟩
    · intro σ ⟨⟨h, h42⟩, hv⟩
      exact absurd ((hval σ h h42).eq_zero_iff.1 hv) (not_not.2 hsep)
    · refine (Triple.put fun σ ⟨⟨⟨⟨hC, hS⟩, hM, hc⟩, h42⟩, _⟩ => ?_).mono (fun _ h => h)
        (fun _ h => h) (by simp [Expression.length])
      rw [Term.val_var, h42, emod_nat hxQ, Term.val_ofNat, Nat.cast_zero]
      refine ⟨⟨hC.write_array (by omega) _, sourceFlags_write_other hS (by omega) _⟩,
        fun z => ?_, cent_write_self hx hc (isFlag_zero.congr ⟨False.elim, hsep⟩)⟩
      rw [State.write_arrays, ite_eq_right (by omega)]
      refine (hM z).congr ?_
      rw [marked_succ hx]
      exact ⟨Or.inl, fun h => h.elim id fun h' => absurd h'.1 hsep⟩

theorem triple_clearCommand (hb : Sizes d n Q base) {C : Fin n → Prop} {r : ℕ} :
    Triple Q base clearCommand (CoreFrame s C r) (GreedyState s C r 0) (100 + n * 200) := by
  have hq := hb.q
  refine (Triple.loop (N := n) (T := 100) (I := fun y σ => CoreFrame s C r σ ∧
      ∀ z : Fin n, z.1 < y → IsFlag (σ.arrays 7 z.1) False ∧ IsFlag (σ.arrays 8 z.1) False)
    (fun σ h => by rw [val_inputSize h.1.1.1.1 hb, Int.toNat_natCast])
    (fun σ h => ⟨h, fun _ h' => absurd h' (Nat.not_lt_zero _)⟩) fun y hy => ?_).mono
    (fun _ h => h) (fun σ ⟨h, hp⟩ => ⟨⟨h, fun z => (hp z z.2).1⟩, fun z => (hp z z.2).2.congr
      ⟨False.elim, fun ⟨_, h', _⟩ => absurd h' (Nat.not_lt_zero _)⟩,
      fun _ h' => absurd h' (Nat.not_lt_zero _)⟩) (by
      simp only [inputSize, Term.toExpression_input, Term.toExpression_ofNat, Expression.length,
        length_systemCell]
      omega)
  have t1 : Triple Q base (.put 5 (.var 42) 0) (fun σ => ∃ τ, (CoreFrame s C r τ ∧
      ∀ z : Fin n, z.1 < y → IsFlag (τ.arrays 7 z.1) False ∧ IsFlag (τ.arrays 8 z.1) False) ∧
      σ = τ.write 1 42 y) (fun σ => CoreFrame s C r σ ∧ σ.arrays 1 42 = y ∧
        ∀ z : Fin n, (z.1 < y + 1 → IsFlag (σ.arrays 7 z.1) False) ∧
          (z.1 < y → IsFlag (σ.arrays 8 z.1) False)) 30 := by
    refine (Triple.put fun σ h => ?_).mono (fun _ h => h) (fun _ h => h)
      (by simp [Expression.length])
    obtain ⟨τ, ⟨hC, hp⟩, hσ⟩ := h
    subst hσ
    have h42 : (τ.write 1 42 y).arrays 1 42 = y := write_var_self _ _ _
    rw [Term.val_var, h42, emod_nat (show y < Q by omega), Term.val_ofNat, Nat.cast_zero]
    refine ⟨(hC.write_var (by decide) (by decide) _).write_array (by omega) _, by
      rw [State.write_arrays, ite_eq_right (by omega), h42], fun z => ⟨fun hz => ?_, fun hz => ?_⟩⟩
    · rw [State.write_arrays]
      by_cases hzy : z.1 = y
      · rw [ite_eq_left ⟨rfl, hzy⟩]
        exact isFlag_zero
      · rw [ite_eq_right (fun h' => hzy h'.2), State.write_arrays, ite_eq_right (by omega)]
        exact (hp z (by omega)).1
    · rw [State.write_arrays, ite_eq_right (by omega), State.write_arrays,
        ite_eq_right (by omega)]
      exact (hp z hz).2
  have t2 : Triple Q base (.put 6 (.var 42) 0) (fun σ => CoreFrame s C r σ ∧ σ.arrays 1 42 = y ∧
        ∀ z : Fin n, (z.1 < y + 1 → IsFlag (σ.arrays 7 z.1) False) ∧
          (z.1 < y → IsFlag (σ.arrays 8 z.1) False))
      (fun σ => CoreFrame s C r σ ∧ ∀ z : Fin n, z.1 < y + 1 → IsFlag (σ.arrays 7 z.1) False ∧
        IsFlag (σ.arrays 8 z.1) False) 30 := by
    refine (Triple.put fun σ ⟨hC, h42, hp⟩ => ?_).mono (fun _ h => h) (fun _ h => h)
      (by simp [Expression.length])
    rw [Term.val_var, h42, emod_nat (show y < Q by omega), Term.val_ofNat, Nat.cast_zero]
    refine ⟨hC.write_array (by omega) _, fun z hz => ⟨?_, ?_⟩⟩
    · rw [State.write_arrays, ite_eq_right (by omega)]
      exact (hp z).1 hz
    · rw [State.write_arrays]
      by_cases hzy : z.1 = y
      · rw [ite_eq_left ⟨rfl, hzy⟩]
        exact isFlag_zero
      · rw [ite_eq_right (fun h' => hzy h'.2)]
        exact (hp z).2 (by omega)
  exact (t1.seq t2).mono (fun _ h => h) (fun _ h => h) (by omega)

theorem triple_greedyCommand (hb : Sizes d n Q base) (hQ4 : 4 ≤ Q) {C : Fin n → Prop} {r : ℕ}
    (hQ : aB d * r ≤ Q) :
    Triple Q base greedyCommand (GreedyFrame s C r) (GreedyState s C r n)
      (1000 + n * 3000 + n * n * 500 + (aB d + n) * r * (300 + n * (300 + d * 4000))) := by
  have h1 := triple_candCommand (s := s) (C := C) hb hQ hQ4
  have h2 := triple_clearCommand (s := s) (C := C) (r := r) hb
  have h3 := Triple.loop (Q := Q) (base := base) (k := 42) (e := inputSize) (N := n)
    (b := greedyStep) (T := 2000 + n * 500 + r * (300 + n * (300 + d * 4000)))
    (P := GreedyState s C r 0) (I := GreedyState s C r)
    (fun σ h => by rw [val_inputSize h.1.1.1.1.1.1 hb, Int.toNat_natCast]) (fun σ h => h)
    fun x hx => triple_greedyStep hb hQ4 hx
  refine (h1.seq (h2.seq h3)).mono (fun _ h => h) (fun _ h => h) ?_
  simp only [inputSize, Term.toExpression_input, Term.toExpression_ofNat, Expression.length,
    length_systemCell]
  nlinarith

theorem mem_maxSep_iff_inSep {S : Finset (Fin n)} {l : ℕ} (x : Fin n) :
    x ∈ maxSep s S l ↔ inSep s S l x := by
  classical
  unfold maxSep
  rw [mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨((inSep_iff s S l x).1 h).1, h⟩⟩

theorem cent_flags {C : Fin n → Prop} {r : ℕ} {σ : State} (h : GreedyState s C r n σ)
    (x : Fin n) : IsFlag (σ.arrays 9 x.1) (x ∈ maxSep s (CandSet s C r) r) :=
  (h.2.2 x x.2).congr (mem_maxSep_iff_inSep x).symm

theorem candSet_eq_candOf (Cset : Finset (Fin n)) (r : ℕ) :
    CandSet s (· ∈ Cset) r = candOf s Cset r := by
  ext x
  simp [CandSet, candOf, CandP]

end B0180.Ram
