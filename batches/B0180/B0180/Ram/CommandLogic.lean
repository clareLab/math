module

public import B0180.Ram.CommandState

@[expose] public section

open B0041 B0041.Statements

namespace B0180.Ram

open B0180.Statements.WordRam

variable {Q base : ℕ}

namespace Term

instance : Add Term := ⟨.bin .add⟩
instance : Sub Term := ⟨.bin .sub⟩
instance : Mul Term := ⟨.bin .mul⟩
instance : Div Term := ⟨.bin .div⟩
instance : Mod Term := ⟨.bin .mod⟩
instance (k : ℕ) : OfNat Term k := ⟨.lit k⟩

def lt (a b : Term) : Term := .bin .lt a b

def eq (a b : Term) : Term := .bin .eq a b

variable {σ : State} {a b e : Term}

@[simp] theorem val_lit (v : ℤ) : (lit v).val Q base σ = v := rfl

@[simp] theorem val_ofNat (k : ℕ) : (no_index (OfNat.ofNat k : Term)).val Q base σ = k := rfl

@[simp] theorem val_var (k : ℕ) : (var k).val Q base σ = σ.arrays 1 k := rfl

@[simp] theorem val_get (j : ℕ) :
    (get j e).val Q base σ = σ.arrays (j + 2) (e.val Q base σ % Q).toNat := rfl

@[simp] theorem val_input : (input e).val Q base σ = σ.memory (e.val Q base σ % base).toNat :=
  rfl

@[simp] theorem val_add : (a + b).val Q base σ = wrap Q (a.val Q base σ + b.val Q base σ) := rfl

@[simp] theorem val_sub : (a - b).val Q base σ = wrap Q (a.val Q base σ - b.val Q base σ) := rfl

@[simp] theorem val_mul : (a * b).val Q base σ = wrap Q (a.val Q base σ * b.val Q base σ) := rfl

@[simp] theorem val_div : (a / b).val Q base σ = a.val Q base σ / divisor (b.val Q base σ) :=
  rfl

@[simp] theorem val_mod : (a % b).val Q base σ = a.val Q base σ % divisor (b.val Q base σ) :=
  rfl

@[simp] theorem val_lt :
    (lt a b).val Q base σ = if a.val Q base σ < b.val Q base σ then 1 else 0 := rfl

@[simp] theorem val_eq :
    (eq a b).val Q base σ = if a.val Q base σ = b.val Q base σ then 1 else 0 := rfl

theorem divisor_of_ne {y : ℤ} (h : y ≠ 0) : divisor y = y := by
  simp [divisor, h]

@[simp] theorem toExpression_add :
    (a + b).toExpression = wrapExpression (.op .add a.toExpression b.toExpression) := rfl

@[simp] theorem toExpression_sub :
    (a - b).toExpression = wrapExpression (.op .sub a.toExpression b.toExpression) := rfl

@[simp] theorem toExpression_mul :
    (a * b).toExpression = wrapExpression (.op .mul a.toExpression b.toExpression) := rfl

@[simp] theorem toExpression_div :
    (a / b).toExpression = .op .div a.toExpression (divisorExpression b.toExpression) := rfl

@[simp] theorem toExpression_mod :
    (a % b).toExpression = .op .mod a.toExpression (divisorExpression b.toExpression) := rfl

@[simp] theorem toExpression_lt : (lt a b).toExpression = .op .lt a.toExpression b.toExpression :=
  rfl

@[simp] theorem toExpression_eq : (eq a b).toExpression = .op .eq a.toExpression b.toExpression :=
  rfl

@[simp] theorem toExpression_ofNat (k : ℕ) :
    (no_index (OfNat.ofNat k : Term)).toExpression = .const (k : ℤ) := rfl

@[simp] theorem toExpression_lit (v : ℤ) : (lit v).toExpression = .const v := rfl

@[simp] theorem toExpression_var (k : ℕ) : (var k).toExpression = .cell 1 (.const (k : ℤ)) := rfl

@[simp] theorem toExpression_get (j : ℕ) :
    (get j e).toExpression = .cell (j + 2) (.op .mod e.toExpression (systemCell 0)) := rfl

@[simp] theorem toExpression_input :
    (input e).toExpression = .memory (.op .mod e.toExpression (systemCell 2)) := rfl

end Term

theorem wrap_nat {m : ℕ} (h : m ≤ Q) : wrap Q (m : ℤ) = m :=
  wrap_of_abs_le (by rw [Nat.abs_cast]; exact_mod_cast h)

theorem emod_nat {m b : ℕ} (h : m < b) : ((m : ℤ) % (b : ℤ)).toNat = m := by
  rw [Int.emod_eq_of_lt (Int.natCast_nonneg m) (by exact_mod_cast h), Int.toNat_natCast]

namespace Term

variable {σ : State} {a b e : Term} {x y : ℕ}

theorem val_add_nat (ha : a.val Q base σ = x) (hb : b.val Q base σ = y) (h : x + y ≤ Q) :
    (a + b).val Q base σ = ((x + y : ℕ) : ℤ) := by
  rw [val_add, ha, hb, ← Nat.cast_add, wrap_nat h]

theorem val_mul_nat (ha : a.val Q base σ = x) (hb : b.val Q base σ = y) (h : x * y ≤ Q) :
    (a * b).val Q base σ = ((x * y : ℕ) : ℤ) := by
  rw [val_mul, ha, hb, ← Nat.cast_mul, wrap_nat h]

theorem val_sub_nat (ha : a.val Q base σ = x) (hb : b.val Q base σ = y) (hyx : y ≤ x)
    (h : x ≤ Q) : (a - b).val Q base σ = ((x - y : ℕ) : ℤ) := by
  rw [val_sub, ha, hb, ← Nat.cast_sub hyx, wrap_nat (by omega)]

theorem val_input_nat (he : e.val Q base σ = x) (hx : x < base) :
    (input e).val Q base σ = σ.memory x := by
  rw [val_input, he, emod_nat hx]

theorem val_get_nat (j : ℕ) (he : e.val Q base σ = x) (hx : x < Q) :
    (get j e).val Q base σ = σ.arrays (j + 2) x := by
  rw [val_get, he, emod_nat hx]

theorem val_var_nat {k : ℕ} (h : σ.arrays 1 k = x) : (var k).val Q base σ = x := h

end Term

@[simp] theorem length_systemCell (i : ℕ) : (systemCell i).length = 7 := rfl

@[simp] theorem length_wrapExpression (x : Expression) :
    (wrapExpression x).length = x.length + 24 := by
  simp only [wrapExpression, systemCell, Expression.length]

@[simp] theorem length_divisorExpression (x : Expression) :
    (divisorExpression x).length = 2 * x.length + 3 := by
  simp only [divisorExpression, Expression.length]
  omega

namespace Command

def writesVar (k : ℕ) : Command → Bool
  | skip => false
  | assign k' _ => k' == k
  | put _ _ _ => false
  | output _ _ => false
  | seq a b => a.writesVar k || b.writesVar k
  | cond _ a b => a.writesVar k || b.writesVar k
  | loop k' _ b => k' == k || b.writesVar k

def writesArray (j : ℕ) : Command → Bool
  | skip => false
  | assign _ _ => false
  | put j' _ _ => j' == j
  | output _ _ => false
  | seq a b => a.writesArray j || b.writesArray j
  | cond _ a b => a.writesArray j || b.writesArray j
  | loop _ _ b => b.writesArray j

def writesOutput : Command → Bool
  | skip => false
  | assign _ _ => false
  | put _ _ _ => false
  | output _ _ => true
  | seq a b => a.writesOutput || b.writesOutput
  | cond _ a b => a.writesOutput || b.writesOutput
  | loop _ _ b => b.writesOutput

variable {σ : State}

@[simp] theorem exec_skip : skip.exec Q base σ = σ := rfl

@[simp] theorem exec_assign (k : ℕ) (e : Term) :
    (assign k e).exec Q base σ = σ.write 1 k (e.val Q base σ) := rfl

@[simp] theorem exec_put (j : ℕ) (i e : Term) :
    (put j i e).exec Q base σ = σ.write (j + 2) (i.val Q base σ % Q).toNat (e.val Q base σ) := rfl

@[simp] theorem exec_output (i e : Term) :
    (output i e).exec Q base σ =
      σ.writeMemory (i.val Q base σ % base).toNat (e.val Q base σ) := rfl

@[simp] theorem exec_seq (a b : Command) :
    (seq a b).exec Q base σ = b.exec Q base (a.exec Q base σ) := rfl

theorem exec_cond (e : Term) (a b : Command) :
    (cond e a b).exec Q base σ = if e.val Q base σ ≠ 0 then a.exec Q base σ
      else b.exec Q base σ := rfl

theorem exec_loop (k : ℕ) (e : Term) (b : Command) :
    (loop k e b).exec Q base σ = loopRun (b.exec Q base) k (e.val Q base σ).toNat 0 σ := rfl

theorem cost_seq (a b : Command) :
    (seq a b).cost Q base σ = a.cost Q base σ + b.cost Q base (a.exec Q base σ) := rfl

theorem cost_cond (e : Term) (a b : Command) :
    (cond e a b).cost Q base σ = if e.val Q base σ ≠ 0 then
      e.toExpression.length + 1 + a.cost Q base σ
      else e.toExpression.length + 2 + b.cost Q base σ := rfl

theorem cost_loop (k : ℕ) (e : Term) (b : Command) :
    (loop k e b).cost Q base σ = e.toExpression.length + 32 +
      loopCost (b.exec Q base) (b.cost Q base) k (e.val Q base σ).toNat 0 σ := rfl

end Command

theorem loopRun_frame {f : State → State} {k : ℕ} {F : State → Prop}
    (hf : ∀ τ, F τ → F (f τ)) (hw : ∀ τ (j : ℕ), F τ → F (τ.write 1 k j)) :
    ∀ m i σ, F σ → F (loopRun f k m i σ) := by
  intro m
  induction m with
  | zero => intro i σ h; exact h
  | succ m ih => intro i σ h; exact ih _ _ (hf _ (hw σ i h))

theorem Command.exec_var_eq (p : Command) (k : ℕ) (hp : p.writesVar k = false) :
    ∀ σ : State, (p.exec Q base σ).arrays 1 k = σ.arrays 1 k := by
  induction p with
  | skip => intro σ; rfl
  | assign k' e =>
    intro σ
    simp only [writesVar, beq_eq_false_iff_ne] at hp
    rw [exec_assign, State.write_arrays, ite_eq_right (fun h => hp h.2.symm)]
  | put j i e =>
    intro σ
    rw [exec_put, State.write_arrays, ite_eq_right (fun h => by omega)]
  | output i e => intro σ; rfl
  | seq a b iha ihb =>
    intro σ
    simp only [writesVar, Bool.or_eq_false_iff] at hp
    rw [exec_seq, ihb hp.2, iha hp.1]
  | cond e a b iha ihb =>
    intro σ
    simp only [writesVar, Bool.or_eq_false_iff] at hp
    rw [exec_cond]
    split_ifs
    · exact iha hp.1 σ
    · exact ihb hp.2 σ
  | loop k' e b ih =>
    intro σ
    simp only [writesVar, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hp
    rw [exec_loop]
    refine loopRun_frame (F := fun τ => τ.arrays 1 k = σ.arrays 1 k)
      (fun τ h => (ih hp.2 τ).trans h) (fun τ j h => ?_) _ _ _ rfl
    rw [State.write_arrays, ite_eq_right (fun h => hp.1 h.2.symm)]
    exact h

theorem Command.exec_array_eq (p : Command) (j : ℕ) (hp : p.writesArray j = false) :
    ∀ σ : State, (p.exec Q base σ).arrays (j + 2) = σ.arrays (j + 2) := by
  induction p with
  | skip => intro σ; rfl
  | assign k e =>
    intro σ
    funext i
    rw [exec_assign, State.write_arrays, ite_eq_right (fun h => by omega)]
  | put j' i e =>
    intro σ
    simp only [writesArray, beq_eq_false_iff_ne] at hp
    funext i'
    rw [exec_put, State.write_arrays, ite_eq_right (fun h => hp (by omega))]
  | output i e => intro σ; rfl
  | seq a b iha ihb =>
    intro σ
    simp only [writesArray, Bool.or_eq_false_iff] at hp
    rw [exec_seq, ihb hp.2, iha hp.1]
  | cond e a b iha ihb =>
    intro σ
    simp only [writesArray, Bool.or_eq_false_iff] at hp
    rw [exec_cond]
    split_ifs
    · exact iha hp.1 σ
    · exact ihb hp.2 σ
  | loop k e b ih =>
    intro σ
    simp only [writesArray] at hp
    rw [exec_loop]
    refine loopRun_frame (F := fun τ => τ.arrays (j + 2) = σ.arrays (j + 2))
      (fun τ h => (ih hp τ).trans h) (fun τ i h => ?_) _ _ _ rfl
    funext i'
    rw [State.write_arrays, ite_eq_right (fun h => by omega)]
    exact congrFun h i'

theorem Command.exec_memory_eq (p : Command) (hp : p.writesOutput = false) :
    ∀ σ : State, (p.exec Q base σ).memory = σ.memory := by
  induction p with
  | skip => intro σ; rfl
  | assign k e => intro σ; rfl
  | put j i e => intro σ; rfl
  | output i e => simp [writesOutput] at hp
  | seq a b iha ihb =>
    intro σ
    simp only [writesOutput, Bool.or_eq_false_iff] at hp
    rw [exec_seq, ihb hp.2, iha hp.1]
  | cond e a b iha ihb =>
    intro σ
    simp only [writesOutput, Bool.or_eq_false_iff] at hp
    rw [exec_cond]
    split_ifs
    · exact iha hp.1 σ
    · exact ihb hp.2 σ
  | loop k e b ih =>
    intro σ
    simp only [writesOutput] at hp
    rw [exec_loop]
    exact loopRun_frame (F := fun τ => τ.memory = σ.memory) (fun τ h => (ih hp τ).trans h)
      (fun τ i h => h) _ _ _ rfl

def Triple (Q base : ℕ) (p : Command) (P R : State → Prop) (T : ℕ) : Prop :=
  ∀ σ, P σ → R (p.exec Q base σ) ∧ p.cost Q base σ ≤ T

namespace Triple

variable {p a b : Command} {P P' R R' S : State → Prop} {T T' T₁ T₂ : ℕ}

theorem mono (h : Triple Q base p P R T) (hP : ∀ σ, P' σ → P σ) (hR : ∀ σ, R σ → R' σ)
    (hT : T ≤ T') : Triple Q base p P' R' T' := fun σ hσ =>
  ⟨hR _ (h σ (hP σ hσ)).1, (h σ (hP σ hσ)).2.trans hT⟩

theorem seq (h₁ : Triple Q base a P S T₁) (h₂ : Triple Q base b S R T₂) :
    Triple Q base (.seq a b) P R (T₁ + T₂) := fun σ hσ =>
  ⟨(h₂ _ (h₁ σ hσ).1).1, Nat.add_le_add (h₁ σ hσ).2 (h₂ _ (h₁ σ hσ).1).2⟩

theorem assign {k : ℕ} {e : Term} (h : ∀ σ, P σ → R (σ.write 1 k (e.val Q base σ))) :
    Triple Q base (.assign k e) P R (e.toExpression.length + 7) := fun σ hσ =>
  ⟨h σ hσ, le_rfl⟩

theorem put {j : ℕ} {i e : Term}
    (h : ∀ σ, P σ → R (σ.write (j + 2) (i.val Q base σ % Q).toNat (e.val Q base σ))) :
    Triple Q base (.put j i e) P R (i.toExpression.length + e.toExpression.length + 14) :=
  fun σ hσ => ⟨h σ hσ, le_rfl⟩

theorem output {i e : Term}
    (h : ∀ σ, P σ → R (σ.writeMemory (i.val Q base σ % base).toNat (e.val Q base σ))) :
    Triple Q base (.output i e) P R (i.toExpression.length + e.toExpression.length + 9) :=
  fun σ hσ => ⟨h σ hσ, le_rfl⟩

theorem skip : Triple Q base .skip P P 0 := fun _ h => ⟨h, le_rfl⟩

theorem cond {e : Term} (h₁ : Triple Q base a (fun σ => P σ ∧ e.val Q base σ ≠ 0) R T₁)
    (h₂ : Triple Q base b (fun σ => P σ ∧ e.val Q base σ = 0) R T₂) :
    Triple Q base (.cond e a b) P R (e.toExpression.length + 2 + max T₁ T₂) := by
  intro σ hσ
  rw [Command.exec_cond, Command.cost_cond]
  by_cases hv : e.val Q base σ = 0
  · rw [ite_eq_right (not_not.2 hv), ite_eq_right (not_not.2 hv)]
    exact ⟨(h₂ σ ⟨hσ, hv⟩).1, by have := (h₂ σ ⟨hσ, hv⟩).2; have := le_max_right T₁ T₂; omega⟩
  · rw [ite_eq_left hv, ite_eq_left hv]
    exact ⟨(h₁ σ ⟨hσ, hv⟩).1, by have := (h₁ σ ⟨hσ, hv⟩).2; have := le_max_left T₁ T₂; omega⟩

theorem loop {k : ℕ} {e : Term} {N : ℕ} {I : ℕ → State → Prop}
    (he : ∀ σ, P σ → (e.val Q base σ).toNat = N) (h0 : ∀ σ, P σ → I 0 σ)
    (hb : ∀ i < N, Triple Q base b (fun σ => ∃ τ, I i τ ∧ σ = τ.write 1 k i) (I (i + 1)) T) :
    Triple Q base (.loop k e b) P (I N) (e.toExpression.length + 32 + N * (47 + T)) := by
  intro σ hσ
  rw [Command.exec_loop, Command.cost_loop, he σ hσ]
  have key : ∀ m i τ, i + m = N → I i τ →
      I N (loopRun (b.exec Q base) k m i τ) ∧
        loopCost (b.exec Q base) (b.cost Q base) k m i τ ≤ m * (47 + T) := by
    intro m
    induction m with
    | zero => intro i τ hm h; rw [show i = N by omega] at h; exact ⟨h, by simp [loopCost]⟩
    | succ m ih =>
      intro i τ hm h
      obtain ⟨h1, h2⟩ := hb i (by omega) _ ⟨τ, h, rfl⟩
      obtain ⟨h3, h4⟩ := ih (i + 1) _ (by omega) h1
      refine ⟨h3, ?_⟩
      show 47 + b.cost Q base (τ.write 1 k i) +
        loopCost (b.exec Q base) (b.cost Q base) k m (i + 1) (b.exec Q base (τ.write 1 k i)) ≤ _
      rw [Nat.succ_mul]
      omega
  obtain ⟨h1, h2⟩ := key N 0 σ (by omega) (h0 σ hσ)
  exact ⟨h1, by omega⟩

theorem frame (h : Triple Q base p P R T) {F : State → Prop}
    (hF : ∀ σ, F σ → F (p.exec Q base σ)) :
    Triple Q base p (fun σ => P σ ∧ F σ) (fun σ => R σ ∧ F σ) T := fun σ ⟨hP, hFσ⟩ =>
  ⟨⟨(h σ hP).1, hF σ hFσ⟩, (h σ hP).2⟩

theorem exists_pre {ι : Sort*} {P : ι → State → Prop} (h : ∀ x, Triple Q base p (P x) R T) :
    Triple Q base p (fun σ => ∃ x, P x σ) R T := fun σ ⟨x, hx⟩ => h x σ hx

end Triple

end B0180.Ram
