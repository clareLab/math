module

public import B0180.Ram.Loop

@[expose] public section

open B0041 B0041.Statements

namespace B0180.Ram

open B0180.Statements.WordRam

variable {A M base : ℕ}

def State.write (σ : State) (j i : ℕ) (v : ℤ) : State :=
  { σ with arrays := Function.update σ.arrays j (Function.update (σ.arrays j) i v) }

def State.writeMemory (σ : State) (i : ℕ) (v : ℤ) : State :=
  { σ with memory := Function.update σ.memory i v }

theorem State.setVar_eq_write (σ : State) (k : ℕ) (v : ℤ) : σ.setVar k v = σ.write 0 k v := rfl

theorem State.write_arrays (σ : State) (j i : ℕ) (v : ℤ) (j' i' : ℕ) :
    (σ.write j i v).arrays j' i' = if j' = j ∧ i' = i then v else σ.arrays j' i' := by
  unfold State.write
  by_cases h : j' = j
  · subst h
    by_cases h' : i' = i
    · subst h'
      simp
    · simp [h']
  · simp [h]

@[simp] theorem State.write_memory (σ : State) (j i : ℕ) (v : ℤ) :
    (σ.write j i v).memory = σ.memory := rfl

@[simp] theorem State.writeMemory_arrays (σ : State) (i : ℕ) (v : ℤ) :
    (σ.writeMemory i v).arrays = σ.arrays := rfl

theorem State.writeMemory_memory (σ : State) (i : ℕ) (v : ℤ) (i' : ℕ) :
    (σ.writeMemory i v).memory i' = if i' = i then v else σ.memory i' := by
  unfold State.writeMemory
  by_cases h : i' = i
  · subst h
    simp
  · simp [h]

namespace Expression

def value (σ : State) : Expression → ℤ
  | const v => v
  | cell j e => σ.arrays j (e.value σ).toNat
  | memory e => σ.memory (e.value σ).toNat
  | op o e₁ e₂ => (o.eval (e₁.value σ) (e₂.value σ)).getD 0

def Safe (A M base : ℕ) (σ : State) : Expression → Prop
  | const v => |v| ≤ M
  | cell j e => e.Safe A M base σ ∧ j < A ∧ 0 ≤ e.value σ ∧ e.value σ ≤ M ∧
      |σ.arrays j (e.value σ).toNat| ≤ M
  | memory e => e.Safe A M base σ ∧ 0 ≤ e.value σ ∧ e.value σ < base ∧
      |σ.memory (e.value σ).toNat| ≤ M
  | op o e₁ e₂ => e₁.Safe A M base σ ∧ e₂.Safe A M base σ ∧
      (o.eval (e₁.value σ) (e₂.value σ)).isSome ∧ |(op o e₁ e₂).value σ| ≤ M

theorem eval_of_safe {σ : State} (e : Expression) (h : e.Safe A M base σ) :
    e.eval A M base σ = some (e.value σ) := by
  induction e with
  | const v =>
    simp only [Safe] at h
    simp [eval, value, h]
  | cell j e ih =>
    simp only [Safe] at h
    obtain ⟨h, hj, h0, hM, hv⟩ := h
    simp [eval, value, ih h, hj, h0, hM, hv]
  | memory e ih =>
    simp only [Safe] at h
    obtain ⟨h, h0, hb, hv⟩ := h
    simp [eval, value, ih h, h0, hb, hv]
  | op o e₁ e₂ ih₁ ih₂ =>
    simp only [Safe] at h
    obtain ⟨h₁, h₂, hs, hv⟩ := h
    obtain ⟨v, hov⟩ := Option.isSome_iff_exists.mp hs
    have hv' : |v| ≤ M := by simpa [value, hov] using hv
    simp [eval, value, ih₁ h₁, ih₂ h₂, hov, hv']

instance : Add Expression := ⟨fun a b => .op .add a b⟩
instance : Sub Expression := ⟨fun a b => .op .sub a b⟩
instance : Mul Expression := ⟨fun a b => .op .mul a b⟩
instance : Div Expression := ⟨fun a b => .op .div a b⟩
instance : Mod Expression := ⟨fun a b => .op .mod a b⟩
instance (k : ℕ) : OfNat Expression k := ⟨.const k⟩

def lt (a b : Expression) : Expression := .op .lt a b

def eq (a b : Expression) : Expression := .op .eq a b

def get (j : ℕ) (e : Expression) : Expression := .cell j e

variable {σ : State} {a b e : Expression}

theorem add_def : a + b = op .add a b := rfl

theorem sub_def : a - b = op .sub a b := rfl

theorem mul_def : a * b = op .mul a b := rfl

theorem div_def : a / b = op .div a b := rfl

theorem mod_def : a % b = op .mod a b := rfl

@[simp] theorem value_const (v : ℤ) : (const v).value σ = v := rfl

@[simp] theorem value_ofNat (k : ℕ) : (no_index (OfNat.ofNat k : Expression)).value σ = k := rfl

@[simp] theorem value_add : (a + b).value σ = a.value σ + b.value σ := rfl

@[simp] theorem value_sub : (a - b).value σ = a.value σ - b.value σ := rfl

@[simp] theorem value_mul : (a * b).value σ = a.value σ * b.value σ := rfl

theorem value_div (h : b.value σ ≠ 0) : (a / b).value σ = a.value σ / b.value σ := by
  show (Operation.eval .div _ _).getD 0 = _
  simp [Operation.eval, h]

theorem value_mod (h : b.value σ ≠ 0) : (a % b).value σ = a.value σ % b.value σ := by
  show (Operation.eval .mod _ _).getD 0 = _
  simp [Operation.eval, h]

@[simp] theorem value_lt : (lt a b).value σ = if a.value σ < b.value σ then 1 else 0 := rfl

@[simp] theorem value_eq : (eq a b).value σ = if a.value σ = b.value σ then 1 else 0 := rfl

@[simp] theorem value_get (j : ℕ) : (get j e).value σ = σ.arrays j (e.value σ).toNat := rfl

@[simp] theorem value_memory : (memory e).value σ = σ.memory (e.value σ).toNat := rfl

@[simp] theorem value_var (k : ℕ) : (var k).value σ = σ.arrays 0 k := rfl

@[simp] theorem safe_const (v : ℤ) : (const v).Safe A M base σ ↔ |v| ≤ M := Iff.rfl

@[simp] theorem safe_ofNat (k : ℕ) :
    (no_index (OfNat.ofNat k : Expression)).Safe A M base σ ↔ k ≤ M := by
  show |((k : ℕ) : ℤ)| ≤ M ↔ _
  rw [abs_of_nonneg (Int.natCast_nonneg k)]
  omega

@[simp] theorem safe_add : (a + b).Safe A M base σ ↔
    a.Safe A M base σ ∧ b.Safe A M base σ ∧ |a.value σ + b.value σ| ≤ M := by
  rw [add_def]
  exact ⟨fun h => ⟨h.1, h.2.1, h.2.2.2⟩, fun h => ⟨h.1, h.2.1, rfl, h.2.2⟩⟩

@[simp] theorem safe_sub : (a - b).Safe A M base σ ↔
    a.Safe A M base σ ∧ b.Safe A M base σ ∧ |a.value σ - b.value σ| ≤ M := by
  rw [sub_def]
  exact ⟨fun h => ⟨h.1, h.2.1, h.2.2.2⟩, fun h => ⟨h.1, h.2.1, rfl, h.2.2⟩⟩

@[simp] theorem safe_mul : (a * b).Safe A M base σ ↔
    a.Safe A M base σ ∧ b.Safe A M base σ ∧ |a.value σ * b.value σ| ≤ M := by
  rw [mul_def]
  exact ⟨fun h => ⟨h.1, h.2.1, h.2.2.2⟩, fun h => ⟨h.1, h.2.1, rfl, h.2.2⟩⟩

theorem safe_div (h : b.value σ ≠ 0) : (a / b).Safe A M base σ ↔
    a.Safe A M base σ ∧ b.Safe A M base σ ∧ |a.value σ / b.value σ| ≤ M := by
  have hv := value_div (a := a) h
  rw [div_def] at hv ⊢
  constructor
  · rintro ⟨h1, h2, -, h4⟩
    rw [hv] at h4
    exact ⟨h1, h2, h4⟩
  · rintro ⟨h1, h2, h4⟩
    refine ⟨h1, h2, by simp [Operation.eval, h], ?_⟩
    rw [hv]
    exact h4

theorem safe_mod (h : b.value σ ≠ 0) : (a % b).Safe A M base σ ↔
    a.Safe A M base σ ∧ b.Safe A M base σ ∧ |a.value σ % b.value σ| ≤ M := by
  have hv := value_mod (a := a) h
  rw [mod_def] at hv ⊢
  constructor
  · rintro ⟨h1, h2, -, h4⟩
    rw [hv] at h4
    exact ⟨h1, h2, h4⟩
  · rintro ⟨h1, h2, h4⟩
    refine ⟨h1, h2, by simp [Operation.eval, h], ?_⟩
    rw [hv]
    exact h4

theorem safe_lt (hM : 1 ≤ M) : (lt a b).Safe A M base σ ↔
    a.Safe A M base σ ∧ b.Safe A M base σ := by
  unfold lt
  refine ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, rfl, ?_⟩⟩
  show |(if a.value σ < b.value σ then (1 : ℤ) else 0)| ≤ M
  split_ifs <;> simp only [abs_one, abs_zero] <;> omega

theorem safe_eq (hM : 1 ≤ M) : (eq a b).Safe A M base σ ↔
    a.Safe A M base σ ∧ b.Safe A M base σ := by
  unfold eq
  refine ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, rfl, ?_⟩⟩
  show |(if a.value σ = b.value σ then (1 : ℤ) else 0)| ≤ M
  split_ifs <;> simp only [abs_one, abs_zero] <;> omega

@[simp] theorem safe_get (j : ℕ) : (get j e).Safe A M base σ ↔ e.Safe A M base σ ∧ j < A ∧
    0 ≤ e.value σ ∧ e.value σ ≤ M ∧ |σ.arrays j (e.value σ).toNat| ≤ M := Iff.rfl

@[simp] theorem safe_memory : (memory e).Safe A M base σ ↔ e.Safe A M base σ ∧
    0 ≤ e.value σ ∧ e.value σ < base ∧ |σ.memory (e.value σ).toNat| ≤ M := Iff.rfl

theorem safe_var (hA : 0 < A) {k : ℕ} (hk : k ≤ M) :
    (var k).Safe A M base σ ↔ |σ.arrays 0 k| ≤ M := by
  have hk' : (k : ℤ) ≤ M := by exact_mod_cast hk
  have h0 : (0 : ℤ) ≤ k := Int.natCast_nonneg k
  simp only [var, Safe, value, Int.toNat_natCast, abs_of_nonneg h0]
  exact ⟨fun h => h.2.2.2.2, fun h => ⟨hk', hA, h0, hk', h⟩⟩

@[simp] theorem depth_add : (a + b).depth = max a.depth (b.depth + 1) := rfl

@[simp] theorem depth_sub : (a - b).depth = max a.depth (b.depth + 1) := rfl

@[simp] theorem depth_mul : (a * b).depth = max a.depth (b.depth + 1) := rfl

@[simp] theorem depth_ofNat (k : ℕ) : (OfNat.ofNat k : Expression).depth = 1 := rfl

@[simp] theorem depth_lt : (lt a b).depth = max a.depth (b.depth + 1) := rfl

@[simp] theorem depth_eq : (eq a b).depth = max a.depth (b.depth + 1) := rfl

@[simp] theorem depth_get (j : ℕ) : (get j e).depth = max e.depth 2 := rfl

@[simp] theorem depth_memory : (memory e).depth = e.depth := rfl

@[simp] theorem depth_var (k : ℕ) : (var k).depth = 2 := rfl

@[simp] theorem length_add : (a + b).length = a.length + b.length + 1 := rfl

@[simp] theorem length_sub : (a - b).length = a.length + b.length + 1 := rfl

@[simp] theorem length_mul : (a * b).length = a.length + b.length + 1 := rfl

@[simp] theorem length_ofNat (k : ℕ) : (OfNat.ofNat k : Expression).length = 1 := rfl

@[simp] theorem length_lt : (lt a b).length = a.length + b.length + 1 := rfl

@[simp] theorem length_eq : (eq a b).length = a.length + b.length + 1 := rfl

@[simp] theorem length_get (j : ℕ) : (get j e).length = e.length + 6 := rfl

@[simp] theorem length_memory : (memory e).length = e.length + 1 := rfl

@[simp] theorem length_var (k : ℕ) : (var k).length = 7 := rfl

end Expression

namespace Spec

open Expression

variable {s s₁ s₂ : Statement} {P Q : State → Prop} {T T₁ T₂ : ℕ}

theorem write' {j : ℕ} {e₁ e₂ : Expression} (d₁ : e₁.depth ≤ 15) (d₂ : e₂.depth ≤ 14)
    (hj : j < A)
    (h : ∀ σ, P σ → e₁.Safe A M base σ ∧ e₂.Safe A M base σ ∧ 0 ≤ e₁.value σ ∧
      e₁.value σ ≤ M ∧ Q (σ.write j (e₁.value σ).toNat (e₂.value σ))) :
    Spec A M base (.write j e₁ e₂) P Q (e₁.length + e₂.length + 6) :=
  write d₁ d₂ hj fun σ hσ => by
    obtain ⟨h₁, h₂, h0, hM, hQ⟩ := h σ hσ
    exact ⟨_, _, eval_of_safe e₁ h₁, eval_of_safe e₂ h₂, h0, hM, hQ⟩

theorem writeMemory' {e₁ e₂ : Expression} (d₁ : e₁.depth ≤ 15) (d₂ : e₂.depth ≤ 14)
    (h : ∀ σ, P σ → e₁.Safe A M base σ ∧ e₂.Safe A M base σ ∧ 0 ≤ e₁.value σ ∧
      e₁.value σ < base ∧ Q (σ.writeMemory (e₁.value σ).toNat (e₂.value σ))) :
    Spec A M base (.writeMemory e₁ e₂) P Q (e₁.length + e₂.length + 1) :=
  writeMemory d₁ d₂ fun σ hσ => by
    obtain ⟨h₁, h₂, h0, hb, hQ⟩ := h σ hσ
    exact ⟨_, _, eval_of_safe e₁ h₁, eval_of_safe e₂ h₂, h0, hb, hQ⟩

theorem assign' {k : ℕ} {e : Expression} (hA : 0 < A) (hk : k ≤ M) (de : e.depth ≤ 14)
    (h : ∀ σ, P σ → e.Safe A M base σ ∧ Q (σ.write 0 k (e.value σ))) :
    Spec A M base (.assign k e) P Q (e.length + 7) :=
  assign hA hk de fun σ hσ => by
    obtain ⟨h₁, hQ⟩ := h σ hσ
    exact ⟨_, eval_of_safe e h₁, hQ⟩

theorem ite' {e : Expression} (de : e.depth ≤ 15) (hev : ∀ σ, P σ → e.Safe A M base σ)
    (h₁ : Spec A M base s₁ (fun σ => P σ ∧ e.value σ ≠ 0) Q T₁)
    (h₂ : Spec A M base s₂ (fun σ => P σ ∧ e.value σ = 0) Q T₂) :
    Spec A M base (.ite e s₁ s₂) P Q (e.length + 1 + max T₁ T₂ + 1) :=
  ite de (fun σ hσ => ⟨_, eval_of_safe e (hev σ hσ)⟩)
    (h₁.consequence (fun σ ⟨hP, hne⟩ => ⟨hP, fun h0 => hne (by
      rw [eval_of_safe e (hev σ hP), h0])⟩) (fun _ h => h) le_rfl)
    (h₂.consequence (fun σ ⟨hP, heq⟩ => ⟨hP, by
      rw [eval_of_safe e (hev σ hP)] at heq
      exact Option.some.inj heq⟩) (fun _ h => h) le_rfl)

theorem loop' {e : Expression} {I : State → Prop} {μ : State → ℕ} (de : e.depth ≤ 15)
    (hev : ∀ σ, I σ → e.Safe A M base σ)
    (hbody : ∀ m, Spec A M base s (fun σ => I σ ∧ e.value σ ≠ 0 ∧ μ σ = m)
      (fun σ => I σ ∧ μ σ < m) T) (m : ℕ) :
    Spec A M base (.loop e s) (fun σ => I σ ∧ μ σ ≤ m)
      (fun σ => I σ ∧ e.value σ = 0) (m * (e.length + 2 + T) + e.length + 2) :=
  (loop de (fun σ hσ => ⟨_, eval_of_safe e (hev σ hσ)⟩) (fun m' =>
    (hbody m').consequence (fun σ ⟨hI, hne, hμ⟩ => ⟨hI, fun h0 => hne (by
      rw [eval_of_safe e (hev σ hI), h0]), hμ⟩) (fun _ h => h) le_rfl) m).consequence
    (fun _ h => h) (fun σ ⟨hI, h0⟩ => ⟨hI, by
      rw [eval_of_safe e (hev σ hI)] at h0
      exact Option.some.inj h0⟩) le_rfl

theorem forRange' {k N T : ℕ} {n : Expression} {body : Statement} {P : State → Prop}
    {I : ℕ → State → Prop} (hA : 0 < A) (hk : k ≤ M) (hN : N + 1 ≤ M) (dn : n.depth ≤ 14)
    (hP : ∀ σ, P σ → I 0 (σ.write 0 k 0))
    (hI : ∀ i σ, i ≤ N → I i σ → σ.arrays 0 k = i ∧ n.Safe A M base σ ∧ n.value σ = N)
    (hbody : ∀ i < N, Spec A M base body (I i)
      (fun σ => σ.arrays 0 k = i ∧ I (i + 1) (σ.write 0 k (i + 1))) T) :
    Spec A M base (.forRange k n body) P (I N)
      (8 + (N * (n.length + T + 26) + n.length + 10)) :=
  forRange hA hk hN dn hP (fun i σ hi h => by
    obtain ⟨hk', hs, hv⟩ := hI i σ hi h
    exact ⟨hk', by rw [eval_of_safe n hs, hv]⟩) hbody

theorem of_eq {T' : ℕ} (h : Spec A M base s P Q T) (e : T = T') : Spec A M base s P Q T' :=
  e ▸ h

theorem of_le {T' : ℕ} (h : Spec A M base s P Q T) (e : T ≤ T') : Spec A M base s P Q T' :=
  h.consequence (fun _ h => h) (fun _ h => h) e

theorem post {Q' : State → Prop} (h : Spec A M base s P Q T) (hQ : ∀ σ, Q σ → Q' σ) :
    Spec A M base s P Q' T :=
  h.consequence (fun _ h => h) hQ le_rfl

theorem pre {P' : State → Prop} (h : Spec A M base s P Q T) (hP : ∀ σ, P' σ → P σ) :
    Spec A M base s P' Q T :=
  h.consequence hP (fun _ h => h) le_rfl

theorem exists_pre {ι : Type*} {P : ι → State → Prop} (h : ∀ i, Spec A M base s (P i) Q T) :
    Spec A M base s (fun σ => ∃ i, P i σ) Q T := fun σ ⟨i, hi⟩ => h i σ hi

end Spec

end B0180.Ram
