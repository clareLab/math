module

public import B0180.Algorithm.CutList
public import B0180.Algorithm.CutLevels

@[expose] public section

open B0041 B0041.Statements

namespace B0180.Ram

open Finset

variable {d Q base : ℕ} [NeZero d] {Λ : AddSubgroup (Fin d → ℤ)}

theorem abs_lin_le {a x b : ℤ} {α ξ β : ℕ} (ha : |a| ≤ α) (hx : |x| ≤ ξ) (hb : |b| ≤ β)
    (hQ : α + ξ * β ≤ Q) : |x * b| ≤ Q ∧ |a + x * b| ≤ Q ∧ |a - x * b| ≤ Q := by
  have h1 : |x * b| ≤ ((ξ * β : ℕ) : ℤ) := by
    rw [abs_mul, Nat.cast_mul]
    exact mul_le_mul hx hb (abs_nonneg _) (by positivity)
  have hQ' : (α : ℤ) + ((ξ * β : ℕ) : ℤ) ≤ Q := by exact_mod_cast hQ
  have hα : (0 : ℤ) ≤ α := by positivity
  rw [abs_le] at ha h1
  refine ⟨?_, ?_, ?_⟩ <;> rw [abs_le] <;> constructor <;> linarith

omit [NeZero d] in
theorem entry_le {w : Fin d → ℤ} {Y : ℕ} (hw : nrm w ≤ Y) (t : Fin d) : |w t| ≤ Y := by
  have := natAbs_le_nrm w t
  rw [Int.abs_eq_natAbs]
  exact_mod_cast this.trans hw

def hvTerm : Term := .get 15 (.var 164 * inputDim + .var 70)

def qStep (a : ℕ) : Command :=
  .seq (fillSlot 55 (.get 54 (.var 70) - (.var 160 + 1) * hvTerm)) (appendCut a 55 (.var 161) 0)

def qLoop (a : ℕ) : Command := .loop 160 (.var 167) (qStep a)

def kStep (a : ℕ) : Command :=
  .seq (fillSlot 54 (.get 53 (.var 70) + (.var 159 - .var 166) * hvTerm))
    (.seq (appendCut a 54 (.var 156) (.var 157))
      (.seq (appendCut a 54 (.var 161) 0)
        (.seq (appendCut a 54 (.var 161) (.var 162)) (qLoop a))))

def expandRow (a : ℕ) : Command := .loop 159 (2 * .var 166 + 1) (kStep a)

def baseRow (a : ℕ) : Command := .seq (fillSlot 54 0) (qLoop a)

structure ExpandInput (Λ : AddSubgroup (Fin d → ℤ)) (a i K : ℕ) (Q base : ℕ)
    (G : State → Prop) : Prop where
  dim : ∀ σ, G σ → inputDim.val Q base σ = d
  level : ∀ σ, G σ → σ.arrays 1 164 = i
  rows : ∀ σ, G σ → RowsTable d 15 (hv Λ) (i + 1) σ
  pivot : ∀ σ, G σ → σ.arrays 1 161 = ((pv (cv Λ) i : Fin d) : ℕ)
  top : ∀ σ, G σ → σ.arrays 1 162 = ((tau d * cl Λ i : ℕ) : ℤ) + 1
  width : ∀ σ, G σ → σ.arrays 1 166 = K
  count : ∀ σ, G σ → σ.arrays 1 167 = qB d
  vars : ∀ k, k = 70 ∨ k = 150 ∨ k = 160 → VarStable G k
  arrays : ∀ b, b = 54 ∨ b = 55 → ArrayStable G b
  cuts : ArrayStable G a
  ne : a ≠ 54 ∧ a ≠ 55

structure ExpandBounds (d i K Y H Q : ℕ) : Prop where
  dim : d * d + d < Q
  index : i < d
  value : Y + K * H + qB d * H ≤ Q
  count : 2 * K + qB d + 2 ≤ Q

theorem val_hvTerm {G : State → Prop} {a i K : ℕ} (hf : ExpandInput Λ a i K Q base G)
    {Y H : ℕ} (hb : ExpandBounds d i K Y H Q) {σ : State} (h : G σ) {t : Fin d}
    (h70 : σ.arrays 1 70 = t.1) : hvTerm.val Q base σ = hv Λ i t := by
  have hi := hb.index
  have ht := t.2
  have hid : i * d + d ≤ d * d := by nlinarith
  have hdQ := hb.dim
  have h1 := Term.val_mul_nat (Term.val_var_nat (hf.level σ h)) (hf.dim σ h)
    (show i * d ≤ Q by omega)
  have h2 := Term.val_add_nat h1 (Term.val_var_nat h70) (show i * d + t.1 ≤ Q by omega)
  rw [hvTerm, Term.val_get_nat 15 h2 (by omega)]
  exact hf.rows σ h i (by omega) t

noncomputable def qPoint (Λ : AddSubgroup (Fin d → ℤ)) (i : ℕ) (v : Fin d → ℤ) (m : ℕ) : Cut d :=
  (v + (-((m + 1 : ℕ) : ℤ)) • hv Λ i, pv (cv Λ) i, 0)

def qCost (d : ℕ) := 500 + d * 500

theorem triple_qStep {G : State → Prop} {a i K s c m Y H : ℕ} {f0 : ℕ → Cut d}
    {P : Cut d → Prop} {v : Fin d → ℤ} (hf : ExpandInput Λ a i K Q base G)
    (hb : ExpandBounds d i K Y H Q) (hvn : nrm v ≤ Y + K * H) (hH : nrm (hv Λ i) ≤ H)
    (hm : m < qB d) (hQ : (s + c + 1) * (d + 2) ≤ Q) :
    Triple Q base (qStep a)
      (fun σ => ((G σ ∧ Slot d 54 v σ) ∧ CutList a s c f0 P σ) ∧ σ.arrays 1 160 = m)
      (fun σ => (G σ ∧ Slot d 54 v σ) ∧
        CutList a s (c + 1) f0 (fun e => P e ∨ e = qPoint Λ i v m) σ) (qCost d) := by
  have hdQ := hb.dim
  have hcnt := hb.count
  let F := fun σ => ((G σ ∧ Slot d 54 v σ) ∧ CutList a s c f0 P σ) ∧ σ.arrays 1 160 = m
  have f70 : VarStable F 70 := (((hf.vars 70 (by decide)).and (varStable_slot _ _ _)).and
    (varStable_cutList (by decide))).and (varStable_var (by decide) _)
  have f55 : ArrayStable F 55 := (((hf.arrays 55 (by decide)).and (arrayStable_slot
    (by decide) _)).and (arrayStable_cutList (Ne.symm hf.ne.2))).and (arrayStable_var _ _ _)
  have fill := triple_fillSlot (Q := Q) (base := base) (F := F) (a := 55)
    (u := .get 54 (.var 70) - (.var 160 + 1) * hvTerm) (w := (qPoint Λ i v m).1) f70 f55
    (fun σ h => hf.dim σ h.1.1.1) (fun σ h t h70 => by
      have e1 : (Term.get 54 (.var 70)).val Q base σ = v t := val_get_slot h.1.1.2 h70 (by omega)
      have e2 := Term.val_add_nat (Term.val_var_nat h.2) (Term.val_ofNat (Q := Q) (base := base)
        (σ := σ) 1) (show m + 1 ≤ Q by omega)
      have e3 := val_hvTerm hf hb h.1.1.1 h70
      have hm' : |((m + 1 : ℕ) : ℤ)| ≤ ((qB d : ℕ) : ℤ) := by
        rw [Nat.abs_cast]
        exact_mod_cast Nat.succ_le_of_lt hm
      obtain ⟨b1, -, b3⟩ := abs_lin_le (Q := Q) (entry_le hvn t) hm' (entry_le hH t)
        hb.value
      rw [val_sub_int e1 (val_mul_int e2 e3 b1) b3]
      simp only [qPoint, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring) (by omega)
  have app := triple_appendList (G := fun σ => (G σ ∧ Slot d 54 v σ) ∧
      σ.arrays 1 160 = m ∧ Slot d 55 (qPoint Λ i v m).1 σ) (a := a) (b := 55) (s := s) (c := c)
    (f0 := f0) (P := P) (w := (qPoint Λ i v m).1) (qv := pv (cv Λ) i) (cv := 0)
    (q := .var 161) (thr := 0)
    (((hf.vars 70 (by decide)).and (varStable_slot _ _ _)).and
      ((varStable_var (by decide) _).and (varStable_slot _ _ _)))
    (((hf.vars 150 (by decide)).and (varStable_slot _ _ _)).and
      ((varStable_var (by decide) _).and (varStable_slot _ _ _)))
    ((hf.cuts.and (arrayStable_slot hf.ne.1 _)).and
      ((arrayStable_var _ _ _).and (arrayStable_slot hf.ne.2 _)))
    (fun σ h => hf.dim σ h.1.1) (fun σ h => h.2.2) (fun σ h => hf.pivot σ h.1.1)
    (fun σ h => (Term.val_ofNat 0).trans Nat.cast_zero) (by omega) hQ
  refine (fill.seq (app.mono (fun σ h => ⟨⟨h.1.1.1, h.1.2, h.2⟩, h.1.1.2⟩)
    (fun σ h => ⟨h.1.1, h.2⟩) le_rfl)).mono (fun _ h => h) (fun _ h => h) ?_
  simp only [qCost, hvTerm, inputDim, Term.toExpression_add, Term.toExpression_sub,
    Term.toExpression_mul, Term.toExpression_var, Term.toExpression_get, Term.toExpression_ofNat,
    Term.toExpression_input, Expression.length, length_wrapExpression, length_systemCell]
  omega

theorem triple_qLoop {G : State → Prop} {a i K s c Y H : ℕ} {f0 : ℕ → Cut d}
    {P : Cut d → Prop} {v : Fin d → ℤ} (hf : ExpandInput Λ a i K Q base G)
    (hb : ExpandBounds d i K Y H Q) (hvn : nrm v ≤ Y + K * H) (hH : nrm (hv Λ i) ≤ H)
    (hQ : (s + c + qB d) * (d + 2) ≤ Q) :
    Triple Q base (qLoop a) (fun σ => (G σ ∧ Slot d 54 v σ) ∧ CutList a s c f0 P σ)
      (fun σ => (G σ ∧ Slot d 54 v σ) ∧ CutList a s (c + qB d) f0
        (fun e => P e ∨ ∃ m < qB d, e = qPoint Λ i v m) σ) (40 + qB d * (47 + qCost d)) := by
  let I := fun m σ => (G σ ∧ Slot d 54 v σ) ∧ CutList a s (c + m) f0
    (fun e => P e ∨ ∃ m' < m, e = qPoint Λ i v m') σ
  refine (Triple.loop_var (N := qB d) (T := qCost d) (I := I) (fun σ h => by
      rw [Term.val_var, hf.count σ h.1.1, Int.toNat_natCast]) (fun σ h => ?_)
    (fun m _ => ((hf.vars 160 (by decide)).and (varStable_slot _ _ _)).and
      (varStable_cutList (by decide))) fun m hm => ?_).mono (fun _ h => h) (fun _ h => h)
    (by simp only [Term.toExpression_var, Expression.length]; omega)
  · refine ⟨h.1, h.2.mono (by omega) fun e => ?_⟩
    simp
  · refine (triple_qStep hf hb hvn hH hm (le_trans (Nat.mul_le_mul_right _ (by omega)) hQ)).mono
      (fun σ h => h) (fun σ h => ⟨h.1, h.2.mono (by omega) fun e => ?_⟩) le_rfl
    constructor
    · rintro ((h | ⟨m', hm', h⟩) | h)
      · exact Or.inl h
      · exact Or.inr ⟨m', by omega, h⟩
      · exact Or.inr ⟨m, by omega, h⟩
    · rintro (h | ⟨m', hm', h⟩)
      · exact Or.inl (Or.inl h)
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hm' with h' | h'
        · exact Or.inl (Or.inr ⟨m', h', h⟩)
        · exact Or.inr (h' ▸ h)

def kCost (d : ℕ) := 2000 + d * 1500 + qB d * (47 + qCost d)

theorem triple_kStep {G : State → Prop} {a i K s c k Y H : ℕ} {f0 : ℕ → Cut d}
    {P : Cut d → Prop} {y : Fin d → ℤ} {q : Fin d} {th : ℤ}
    (hf : ExpandInput Λ a i K Q base G) (hb : ExpandBounds d i K Y H Q)
    (hy : ∀ σ, G σ → Slot d 53 y σ) (hq : ∀ σ, G σ → σ.arrays 1 156 = (q.1 : ℤ))
    (ht : ∀ σ, G σ → σ.arrays 1 157 = th)
    (hY : nrm y ≤ Y) (hH : nrm (hv Λ i) ≤ H) (hk : k < 2 * K + 1)
    (hQ : (s + c + (qB d + 3)) * (d + 2) ≤ Q) :
    Triple Q base (kStep a) (fun σ => (G σ ∧ CutList a s c f0 P σ) ∧ σ.arrays 1 159 = k)
      (fun σ => G σ ∧ CutList a s (c + (qB d + 3)) f0
        (fun e => P e ∨ ExpandPiece Λ i y q th ((k : ℤ) - K) e) σ) (kCost d) := by
  have hdQ := hb.dim
  have hcnt := hb.count
  let v : Fin d → ℤ := y + ((k : ℤ) - K) • hv Λ i
  have hvn : nrm v ≤ Y + K * H := by
    refine (nrm_add_le _ _).trans (Nat.add_le_add hY ?_)
    exact (nrm_zsmul_le _ _).trans (Nat.mul_le_mul (by omega) hH)
  let F := fun σ => (G σ ∧ CutList a s c f0 P σ) ∧ σ.arrays 1 159 = k
  have f70 : VarStable F 70 := ((hf.vars 70 (by decide)).and
    (varStable_cutList (by decide))).and (varStable_var (by decide) _)
  have f54 : ArrayStable F 54 := ((hf.arrays 54 (by decide)).and
    (arrayStable_cutList (Ne.symm hf.ne.1))).and (arrayStable_var _ _ _)
  have fill := triple_fillSlot (Q := Q) (base := base) (F := F) (a := 54)
    (u := .get 53 (.var 70) + (.var 159 - .var 166) * hvTerm) (w := v) f70 f54
    (fun σ h => hf.dim σ h.1.1) (fun σ h t h70 => by
      have e1 : (Term.get 53 (.var 70)).val Q base σ = y t :=
        val_get_slot (hy σ h.1.1) h70 (by omega)
      have hK := hf.width σ h.1.1
      have hkK : |(k : ℤ) - K| ≤ ((K : ℕ) : ℤ) := by rw [abs_le]; constructor <;> omega
      have e2 := val_sub_int (base := base) (Term.val_var_nat h.2) (Term.val_var_nat hK)
        (x := (k : ℤ))
        (y := (K : ℤ)) (hkK.trans (by exact_mod_cast (show K ≤ Q by omega)))
      have e3 := val_hvTerm hf hb h.1.1 h70
      obtain ⟨b1, b2, -⟩ := abs_lin_le (Q := Q) (entry_le hY t) hkK (entry_le hH t)
        (by have := hb.value; omega)
      rw [val_add_int e1 (val_mul_int e2 e3 b1) b2]
      simp only [v, Pi.add_apply, Pi.smul_apply, smul_eq_mul]) (by omega)
  let G1 := fun σ => (G σ ∧ σ.arrays 1 159 = k) ∧ Slot d 54 v σ
  have g70 : VarStable G1 70 := ((hf.vars 70 (by decide)).and (varStable_var (by decide) _)).and
    (varStable_slot _ _ _)
  have g150 : VarStable G1 150 := ((hf.vars 150 (by decide)).and
    (varStable_var (by decide) _)).and (varStable_slot _ _ _)
  have ga : ArrayStable G1 a := (hf.cuts.and (arrayStable_var _ _ _)).and
    (arrayStable_slot hf.ne.1 _)
  have gd : ∀ σ, G1 σ → inputDim.val Q base σ = d := fun σ h => hf.dim σ h.1.1
  have gw : ∀ σ, G1 σ → Slot d 54 v σ := fun σ h => h.2
  have cap : ∀ j, j ≤ qB d + 3 → (s + (c + j)) * (d + 2) ≤ Q := fun j hj =>
    le_trans (Nat.mul_le_mul_right _ (by omega)) hQ
  have a1 := triple_appendList (f0 := f0) (P := P) (s := s) (c := c) (qv := q) (cv := th)
    (q := .var 156) (thr := .var 157) g70 g150 ga gd gw (fun σ h => hq σ h.1.1)
    (fun σ h => ht σ h.1.1) (by omega) (le_trans (Nat.mul_le_mul_right _ (by omega)) hQ)
  have a2 := triple_appendList (f0 := f0) (P := fun e => P e ∨ e = (v, q, th)) (s := s)
    (c := c + 1) (qv := pv (cv Λ) i) (cv := 0) (q := .var 161) (thr := 0) g70 g150 ga gd gw
    (fun σ h => hf.pivot σ h.1.1) (fun σ h => (Term.val_ofNat 0).trans Nat.cast_zero)
    (by omega) (le_trans (Nat.mul_le_mul_right _ (by omega)) hQ)
  have a3 := triple_appendList (f0 := f0)
    (P := fun e => (P e ∨ e = (v, q, th)) ∨ e = (v, pv (cv Λ) i, 0)) (s := s)
    (c := c + 1 + 1) (qv := pv (cv Λ) i) (cv := ((tau d * cl Λ i : ℕ) : ℤ) + 1)
    (q := .var 161) (thr := .var 162) g70 g150 ga gd gw
    (fun σ h => hf.pivot σ h.1.1) (fun σ h => hf.top σ h.1.1)
    (by omega) (le_trans (Nat.mul_le_mul_right _ (by omega)) hQ)
  have hf' : ExpandInput Λ a i K Q base (fun σ => G σ ∧ σ.arrays 1 159 = k) :=
    ⟨fun σ h => hf.dim σ h.1, fun σ h => hf.level σ h.1, fun σ h => hf.rows σ h.1,
      fun σ h => hf.pivot σ h.1, fun σ h => hf.top σ h.1, fun σ h => hf.width σ h.1,
      fun σ h => hf.count σ h.1,
      fun k' hk' => (hf.vars k' hk').and (varStable_var (by omega) _),
      fun b hb' => (hf.arrays b hb').and (arrayStable_var _ _ _),
      hf.cuts.and (arrayStable_var _ _ _), hf.ne⟩
  have ql := triple_qLoop (s := s) (c := c + 1 + 1 + 1) (f0 := f0)
    (P := fun e => ((P e ∨ e = (v, q, th)) ∨ e = (v, pv (cv Λ) i, 0)) ∨
      e = (v, pv (cv Λ) i, ((tau d * cl Λ i : ℕ) : ℤ) + 1)) hf' hb hvn hH
    (by have := cap (qB d + 3) le_rfl
        exact le_trans (Nat.mul_le_mul_right _ (by omega)) this)
  have key : ∀ e : Cut d, ((((P e ∨ e = (v, q, th)) ∨ e = (v, pv (cv Λ) i, 0)) ∨
      e = (v, pv (cv Λ) i, ((tau d * cl Λ i : ℕ) : ℤ) + 1)) ∨ ∃ m < qB d, e = qPoint Λ i v m) ↔
      P e ∨ ExpandPiece Λ i y q th ((k : ℤ) - K) e := by
    intro e
    simp only [ExpandPiece, qPoint, v]
    constructor
    · rintro ((((h | h) | h) | h) | ⟨m, hm, h⟩)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨m, hm, h⟩)))
    · rintro (h | h | h | h | ⟨m, hm, h⟩)
      · exact Or.inl (Or.inl (Or.inl (Or.inl h)))
      · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
      · exact Or.inl (Or.inl (Or.inr h))
      · exact Or.inl (Or.inr h)
      · exact Or.inr ⟨m, hm, h⟩
  refine (fill.seq ((a1.seq (a2.seq (a3.seq ql))).mono (fun σ h => ⟨⟨⟨h.1.1.1, h.1.2⟩, h.2⟩,
    h.1.1.2⟩) (fun σ h => ⟨h.1.1.1, h.2.mono (by omega) key⟩) le_rfl)).mono
    (fun _ h => h) (fun _ h => h) ?_
  simp only [kCost, qCost, hvTerm, inputDim, Term.toExpression_add, Term.toExpression_sub,
    Term.toExpression_mul, Term.toExpression_var, Term.toExpression_get,
    Term.toExpression_ofNat, Term.toExpression_input, Expression.length,
    length_wrapExpression, length_systemCell]
  omega

def expandCost (d K : ℕ) := 100 + (2 * K + 1) * (47 + kCost d)

theorem triple_expandRow {G : State → Prop} {a i K s c Y H : ℕ} {f0 : ℕ → Cut d}
    {P : Cut d → Prop} {y : Fin d → ℤ} {q : Fin d} {th : ℤ}
    (hf : ExpandInput Λ a i K Q base G) (h159 : VarStable G 159)
    (hb : ExpandBounds d i K Y H Q)
    (hy : ∀ σ, G σ → Slot d 53 y σ) (hq : ∀ σ, G σ → σ.arrays 1 156 = (q.1 : ℤ))
    (ht : ∀ σ, G σ → σ.arrays 1 157 = th)
    (hY : nrm y ≤ Y) (hH : nrm (hv Λ i) ≤ H)
    (hQ : (s + c + (2 * K + 1) * (qB d + 3)) * (d + 2) ≤ Q) :
    Triple Q base (expandRow a) (fun σ => G σ ∧ CutList a s c f0 P σ)
      (fun σ => G σ ∧ CutList a s (c + (2 * K + 1) * (qB d + 3)) f0
        (fun e => P e ∨ e ∈ expand Λ i K (y, q, th)) σ) (expandCost d K) := by
  let I := fun k σ => G σ ∧ CutList a s (c + k * (qB d + 3)) f0
    (fun e => P e ∨ ∃ k' < k, ExpandPiece Λ i y q th ((k' : ℤ) - K) e) σ
  have hcnt := hb.count
  have step : ∀ k < 2 * K + 1, Triple Q base (kStep a) (fun σ => I k σ ∧ σ.arrays 1 159 = k)
      (I (k + 1)) (kCost d) := by
    intro k hk
    have hk' : (s + (c + k * (qB d + 3)) + (qB d + 3)) * (d + 2) ≤ Q := by
      refine le_trans (Nat.mul_le_mul_right _ ?_) hQ
      have : (k + 1) * (qB d + 3) ≤ (2 * K + 1) * (qB d + 3) := Nat.mul_le_mul_right _ hk
      rw [add_one_mul] at this
      omega
    have key : ∀ e : Cut d, ((P e ∨ ∃ k' < k, ExpandPiece Λ i y q th ((k' : ℤ) - K) e) ∨
        ExpandPiece Λ i y q th ((k : ℤ) - K) e) ↔
        P e ∨ ∃ k' < k + 1, ExpandPiece Λ i y q th ((k' : ℤ) - K) e := by
      intro e
      constructor
      · rintro ((h | ⟨k', hk', h⟩) | h)
        · exact Or.inl h
        · exact Or.inr ⟨k', by omega, h⟩
        · exact Or.inr ⟨k, by omega, h⟩
      · rintro (h | ⟨k', hk', h⟩)
        · exact Or.inl (Or.inl h)
        · rcases Nat.lt_succ_iff_lt_or_eq.1 hk' with h' | h'
          · exact Or.inl (Or.inr ⟨k', h', h⟩)
          · exact Or.inr (h' ▸ h)
    exact (triple_kStep (s := s) (f0 := f0) hf hb hy hq ht hY hH hk hk').mono (fun σ h => h)
      (fun σ h => ⟨h.1, h.2.mono (by rw [add_one_mul]; omega) key⟩) le_rfl
  have key : ∀ e : Cut d, (P e ∨ ∃ k' < 2 * K + 1, ExpandPiece Λ i y q th ((k' : ℤ) - K) e) ↔
      P e ∨ e ∈ expand Λ i K (y, q, th) := by
    intro e
    simp only [mem_expand_iff]
  refine (Triple.loop_var (N := 2 * K + 1) (T := kCost d) (I := I) (fun σ h => by
      have e := Term.val_add_nat (Term.val_mul_nat (Term.val_ofNat (Q := Q) (base := base)
        (σ := σ) 2) (Term.val_var_nat (hf.width σ h.1)) (show 2 * K ≤ Q by omega))
        (Term.val_ofNat (Q := Q) (base := base) (σ := σ) 1) (show 2 * K + 1 ≤ Q by omega)
      rw [e, Int.toNat_natCast]) (fun σ h => ⟨h.1, h.2.mono (by omega) fun e => by simp⟩)
    (fun k _ => h159.and (varStable_cutList (by decide))) step).mono (fun _ h => h)
    (fun σ h => ⟨h.1, h.2.mono le_rfl key⟩) ?_
  simp only [expandCost, Term.toExpression_add, Term.toExpression_mul, Term.toExpression_var,
    Term.toExpression_ofNat, length_wrapExpression, Expression.length]
  omega

def baseCost (d : ℕ) := 140 + d * 100 + qB d * (47 + qCost d)

theorem triple_baseRow {G : State → Prop} {a i K s c Y H : ℕ} {f0 : ℕ → Cut d}
    {P : Cut d → Prop} (hf : ExpandInput Λ a i K Q base G) (hb : ExpandBounds d i K Y H Q)
    (hH : nrm (hv Λ i) ≤ H) (hQ : (s + c + qB d) * (d + 2) ≤ Q) :
    Triple Q base (baseRow a) (fun σ => G σ ∧ CutList a s c f0 P σ)
      (fun σ => G σ ∧ CutList a s (c + qB d) f0 (fun e => P e ∨ e ∈ baseA Λ i) σ)
      (baseCost d) := by
  have hdQ := hb.dim
  have f70 : VarStable (fun σ => G σ ∧ CutList a s c f0 P σ) 70 :=
    (hf.vars 70 (by decide)).and (varStable_cutList (by decide))
  have f54 : ArrayStable (fun σ => G σ ∧ CutList a s c f0 P σ) 54 :=
    (hf.arrays 54 (by decide)).and (arrayStable_cutList (Ne.symm hf.ne.1))
  have fill := triple_fillSlot (Q := Q) (base := base) (a := 54) (u := 0)
    (w := (0 : Fin d → ℤ)) f70 f54 (fun σ h => hf.dim σ h.1)
    (fun σ h t _ => by simp) (by omega)
  have ql := triple_qLoop (s := s) (c := c) (f0 := f0) (P := P) (v := 0) hf hb
    (by simp) hH hQ
  have key : ∀ e : Cut d, (P e ∨ ∃ m < qB d, e = qPoint Λ i 0 m) ↔ P e ∨ e ∈ baseA Λ i := by
    intro e
    rw [mem_baseA_iff]
    simp only [qPoint, zero_add]
  refine (fill.seq (ql.mono (fun σ h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩)
    (fun σ h => ⟨h.1.1, h.2.mono le_rfl key⟩) le_rfl)).mono (fun _ h => h) (fun _ h => h) ?_
  simp only [baseCost, Term.toExpression_ofNat, Expression.length]
  omega

end B0180.Ram
