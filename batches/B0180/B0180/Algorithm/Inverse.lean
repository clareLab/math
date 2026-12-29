module

public import B0180.Ram.CommandLogic
public import B0180.Algorithm.Copy
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section

open B0041 B0041.Statements

namespace B0180.Ram

open B0041.Statements

def inputDim : Term := .input 0

def inputSize : Term := .input 1

def inputPerm (i y : Term) : Term := .input (2 + i * inputSize + y)

def inverseIndex : Term := .var 0 * inputSize + inputPerm (.var 0) (.var 1)

def inverseCommand : Command :=
  .loop 0 inputDim (.loop 1 inputSize (.put 0 inverseIndex (.var 1)))

variable {d n Q base : ℕ} {s : Fin d → Equiv.Perm (Fin n)} {σ : State}

structure Sizes (d n Q base : ℕ) : Prop where
  base_eq : base = 2 + 2 * d * n
  q : 2 + 2 * d * n + 2 * d + 2 * n ≤ Q

theorem Sizes.dn_le (h : Sizes d n Q base) : d * n + 2 ≤ Q := by
  have := h.q
  have : 2 * d * n = 2 * (d * n) := by ring
  omega

theorem Sizes.dn_lt_base (h : Sizes d n Q base) : 2 + d * n ≤ base := by
  rw [h.base_eq]
  have : 2 * d * n = 2 * (d * n) := by ring
  omega

theorem val_inputDim (h : Input s σ) (hb : Sizes d n Q base) :
    inputDim.val Q base σ = d := by
  have := hb.dn_lt_base
  rw [inputDim, Term.val_input_nat (e := 0) (x := 0) (by simp) (by omega), h.dim]

theorem val_inputSize (h : Input s σ) (hb : Sizes d n Q base) :
    inputSize.val Q base σ = n := by
  have := hb.dn_lt_base
  rw [inputSize, Term.val_input_nat (e := 1) (x := 1) (by simp) (by rw [hb.base_eq]; omega),
    h.size]

theorem val_inputPerm (h : Input s σ) (hb : Sizes d n Q base) {i y : Term} {a b : ℕ}
    (ha : i.val Q base σ = a) (hy : y.val Q base σ = b) (had : a < d) (hbn : b < n) :
    (inputPerm i y).val Q base σ = ((s ⟨a, had⟩ ⟨b, hbn⟩ : ℕ) : ℤ) := by
  have hlt := index_lt had hbn
  have hq := hb.dn_le
  have hbase := hb.dn_lt_base
  rw [inputPerm, Term.val_input_nat (Term.val_add_nat (Term.val_add_nat (x := 2)
    (Term.val_ofNat 2) (Term.val_mul_nat ha (val_inputSize h hb) (by omega)) (by omega)) hy
    (by omega)) (by omega)]
  exact h.perm ⟨a, had⟩ ⟨b, hbn⟩

def InverseTable (s : Fin d → Equiv.Perm (Fin n)) (σ : State) : Prop :=
  ∀ (i : Fin d) (y : Fin n), σ.arrays 2 (i.1 * n + y.1) = (((s i)⁻¹ y : Fin n) : ℕ)

def InversePartial (s : Fin d → Equiv.Perm (Fin n)) (i x : ℕ) (σ : State) : Prop :=
  (∀ (i' : Fin d) (y : Fin n), i'.1 < i →
      σ.arrays 2 (i'.1 * n + y.1) = (((s i')⁻¹ y : Fin n) : ℕ)) ∧
    ∀ (hi : i < d) (x' : Fin n), x'.1 < x →
      σ.arrays 2 (i * n + (s ⟨i, hi⟩ x').1) = (x'.1 : ℤ)

theorem inversePartial_step {i x : ℕ} (hi : i < d) (hx : x < n) {τ : State}
    (hτ : InversePartial s i x τ) :
    InversePartial s i (x + 1) (τ.write 2 (i * n + (s ⟨i, hi⟩ ⟨x, hx⟩).1) x) := by
  obtain ⟨h1, h2⟩ := hτ
  refine ⟨fun i' y hi' => ?_, fun hi'' x' hx' => ?_⟩
  · have hne : ¬ (2 = 2 ∧ i'.1 * n + y.1 = i * n + (s ⟨i, hi⟩ ⟨x, hx⟩).1) := fun h => by
      have := index_injective y.2 (s ⟨i, hi⟩ ⟨x, hx⟩).2 h.2
      omega
    rw [State.write_arrays, ite_eq_right hne]
    exact h1 i' y hi'
  · by_cases hxx : x'.1 = x
    · have e : x' = ⟨x, hx⟩ := Fin.ext hxx
      subst e
      rw [State.write_arrays, ite_eq_left ⟨rfl, rfl⟩]
    · have hne : ¬ (2 = 2 ∧ i * n + (s ⟨i, hi''⟩ x').1 = i * n + (s ⟨i, hi⟩ ⟨x, hx⟩).1) :=
        fun h => by
          have e : (s ⟨i, hi⟩ x').1 = (s ⟨i, hi⟩ ⟨x, hx⟩).1 := by omega
          exact hxx (congrArg Fin.val ((s ⟨i, hi⟩).injective (Fin.ext e)))
      rw [State.write_arrays, ite_eq_right hne]
      exact h2 hi'' x' (by omega)

theorem inversePartial_next {i : ℕ} (hi : i < d) {τ : State} (hτ : InversePartial s i n τ) :
    InversePartial s (i + 1) 0 τ := by
  refine ⟨fun i' y hi' => ?_, fun _ x' hx' => absurd hx' (Nat.not_lt_zero _)⟩
  rcases Nat.lt_succ_iff_lt_or_eq.1 hi' with h | h
  · exact hτ.1 i' y h
  · have e : i' = ⟨i, hi⟩ := Fin.ext h
    subst e
    have := hτ.2 hi ((s ⟨i, hi⟩)⁻¹ y) ((s ⟨i, hi⟩)⁻¹ y).2
    have e : (s ⟨i, hi⟩) ((s ⟨i, hi⟩)⁻¹ y) = y := Equiv.apply_symm_apply _ _
    rwa [e] at this

theorem inversePartial_write_var {i x k : ℕ} {τ : State} (h : InversePartial s i x τ) (v : ℤ) :
    InversePartial s i x (τ.write 1 k v) :=
  ⟨fun i' y hi' => by rw [State.write_arrays, ite_eq_right (by omega)]; exact h.1 i' y hi',
    fun hi'' x' hx' => by rw [State.write_arrays, ite_eq_right (by omega)]; exact h.2 hi'' x' hx'⟩

theorem triple_inverseInner (hb : Sizes d n Q base) {i : ℕ} (hi : i < d) :
    Triple Q base (.loop 1 inputSize (.put 0 inverseIndex (.var 1)))
      (fun σ => σ.arrays 1 0 = i ∧ Input s σ ∧ InversePartial s i 0 σ)
      (fun σ => σ.arrays 1 0 = i ∧ Input s σ ∧ InversePartial s i n σ) (100 + n * 300) := by
  refine (Triple.loop (N := n) (I := fun x σ => σ.arrays 1 0 = i ∧ Input s σ ∧
    InversePartial s i x σ)
    (T := inverseIndex.toExpression.length + (Term.var 1).toExpression.length + 14)
    (fun σ ⟨_, hin, _⟩ => by rw [val_inputSize hin hb, Int.toNat_natCast])
    (fun σ h => h) fun x hx => ?_).mono (fun _ h => h) (fun _ h => h) (by
      simp only [inputSize, inverseIndex, inputPerm, Term.toExpression_add,
        Term.toExpression_mul, Term.toExpression_var, Term.toExpression_input,
        Term.toExpression_ofNat, Expression.length, length_wrapExpression, length_systemCell]
      omega)
  refine Triple.put fun σ ⟨τ, ⟨h0, hin, hp⟩, hσ⟩ => ?_
  subst hσ
  have hlt := index_lt hi (s ⟨i, hi⟩ ⟨x, hx⟩).2
  have hq := hb.dn_le
  have hin' := hin.write 1 1 x
  have hv0 : (τ.write 1 1 x).arrays 1 0 = i := by
    rw [State.write_arrays, ite_eq_right (by omega), h0]
  have hv1 : (τ.write 1 1 x).arrays 1 1 = x := by
    rw [State.write_arrays, ite_eq_left ⟨rfl, rfl⟩]
  have hidx : inverseIndex.val Q base (τ.write 1 1 x) =
      ((i * n + (s ⟨i, hi⟩ ⟨x, hx⟩).1 : ℕ) : ℤ) :=
    Term.val_add_nat (Term.val_mul_nat (Term.val_var_nat hv0) (val_inputSize hin' hb)
      (by omega)) (val_inputPerm hin' hb (Term.val_var_nat hv0) (Term.val_var_nat hv1) hi hx)
      (by omega)
  rw [hidx, Term.val_var, hv1, emod_nat (show i * n + (s ⟨i, hi⟩ ⟨x, hx⟩).1 < Q by omega)]
  refine ⟨?_, hin'.write _ _ _, inversePartial_step hi hx (inversePartial_write_var hp _)⟩
  rw [State.write_arrays, ite_eq_right (by omega), hv0]

theorem triple_inverseCommand (hb : Sizes d n Q base) :
    Triple Q base inverseCommand (Input s) (fun σ => Input s σ ∧ InverseTable s σ)
      (100 + d * (200 + n * 300)) := by
  refine (Triple.loop (N := d) (I := fun i σ => Input s σ ∧ InversePartial s i 0 σ)
    (T := 100 + n * 300) (fun σ hin => by rw [val_inputDim hin hb, Int.toNat_natCast])
    (fun σ hin => ⟨hin, fun _ _ h => absurd h (Nat.not_lt_zero _),
      fun _ _ h => absurd h (Nat.not_lt_zero _)⟩) fun i hi => ?_).mono (fun _ h => h)
    (fun σ ⟨hin, hp⟩ => ⟨hin, fun i y => hp.1 i y i.2⟩) (by
      simp only [inputDim, Term.toExpression_input, Term.toExpression_ofNat,
        Expression.length, length_systemCell]
      nlinarith)
  refine (triple_inverseInner hb hi).mono (fun σ ⟨τ, ⟨hin, hp⟩, hσ⟩ => ?_)
    (fun σ ⟨_, hin, hp⟩ => ⟨hin, inversePartial_next hi hp⟩) le_rfl
  subst hσ
  exact ⟨by rw [State.write_arrays, ite_eq_left ⟨rfl, rfl⟩], hin.write _ _ _,
    inversePartial_write_var hp _⟩

end B0180.Ram
