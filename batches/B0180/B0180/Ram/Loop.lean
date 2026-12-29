module

public import B0180.Ram.Logic

@[expose] public section

open B0041 B0041.Statements

namespace B0180.Ram

open B0180.Statements.WordRam

variable {A M base : ℕ}

def State.setVar (σ : State) (k : ℕ) (v : ℤ) : State :=
  { σ with arrays := Function.update σ.arrays 0 (Function.update (σ.arrays 0) k v) }

def Statement.forRange (k : ℕ) (n : Expression) (body : Statement) : Statement :=
  .seq (.assign k (.const 0))
    (.loop (.op .lt (.var k) n) (.seq body (.assign k (.op .add (.var k) (.const 1)))))

theorem State.setVar_self (σ : State) (k : ℕ) (v : ℤ) : (σ.setVar k v).arrays 0 k = v := by
  simp [State.setVar]

theorem Spec.assign {k : ℕ} {e : Expression} {P Q : State → Prop} (hA : 0 < A) (hk : k ≤ M)
    (de : e.depth ≤ 14) (h : ∀ σ, P σ → ∃ v, e.eval A M base σ = some v ∧ Q (σ.setVar k v)) :
    Spec A M base (.assign k e) P Q (e.length + 7) := by
  have hk' : |(k : ℤ)| ≤ M := by
    rw [abs_of_nonneg (Int.natCast_nonneg k)]; exact_mod_cast hk
  refine Spec.consequence (Spec.write (e₁ := .const k) (by simp [Expression.depth]) de hA
    (fun σ hσ => ?_)) (fun _ h => h) (fun _ h => h) (by show 1 + e.length + 6 ≤ e.length + 7; omega)
  obtain ⟨v, hv, hQ⟩ := h σ hσ
  exact ⟨k, v, eval_const hk', hv, Int.natCast_nonneg k, by exact_mod_cast hk, hQ⟩

theorem Spec.forRange {k N T : ℕ} {n : Expression} {body : Statement} {P : State → Prop}
    {I : ℕ → State → Prop} (hA : 0 < A) (hk : k ≤ M) (hN : N + 1 ≤ M) (dn : n.depth ≤ 14)
    (hP : ∀ σ, P σ → I 0 (σ.setVar k 0))
    (hI : ∀ i σ, i ≤ N → I i σ → σ.arrays 0 k = i ∧ n.eval A M base σ = some (N : ℤ))
    (hbody : ∀ i < N, Spec A M base body (I i)
      (fun σ => σ.arrays 0 k = i ∧ I (i + 1) (σ.setVar k (i + 1))) T) :
    Spec A M base (.forRange k n body) P (I N)
      (8 + (N * (n.length + T + 26) + n.length + 10)) := by
  have hM1 : (1 : ℤ) ≤ M := by exact_mod_cast (show 1 ≤ M by omega)
  have hvar : ∀ (σ : State) (i : ℕ), σ.arrays 0 k = i → i ≤ M →
      (Expression.var k).eval A M base σ = some (i : ℤ) := by
    intro σ i hc hi
    rw [eval_var hA hk (by rw [hc, abs_of_nonneg (Int.natCast_nonneg i)]; exact_mod_cast hi), hc]
  have hev : ∀ i σ, i ≤ N → I i σ →
      (Expression.op .lt (.var k) n).eval A M base σ = some (if (i : ℤ) < N then 1 else 0) := by
    intro i σ hi h
    obtain ⟨hc, hn⟩ := hI i σ hi h
    exact eval_op (hvar σ i hc (by omega)) hn rfl
      (by split_ifs <;> simp only [abs_one, abs_zero] <;> omega)
  have de : (Expression.op .lt (.var k) n).depth ≤ 15 :=
    max_le (by simp [Expression.var, Expression.depth]) (by omega)
  have hlen : (Expression.op .lt (.var k) n).length = n.length + 8 := by
    show 1 + 6 + n.length + 1 = n.length + 8
    omega
  have hinc : (Expression.op .add (.var k) (.const 1)).length + 7 = 16 := rfl
  have hloop := Spec.loop (A := A) (M := M) (base := base)
    (s := .seq body (.assign k (.op .add (.var k) (.const 1))))
    (I := fun σ => ∃ i ≤ N, I i σ) (μ := fun σ => N - (σ.arrays 0 k).toNat) (T := T + 16) de
    (fun σ ⟨i, hi, h⟩ => ⟨_, hev i σ hi h⟩) (fun m => by
      rintro σ ⟨⟨i, hi, hIi⟩, hc, hμ⟩
      have hlt : i < N := by
        by_contra hge
        have hnot : ¬ ((i : ℤ) < N) := by omega
        apply hc
        rw [hev i σ hi hIi, ite_eq_right hnot]
      obtain ⟨k₁, σ₁, hk₁, hkT, hc₁, hI₁⟩ := hbody i hlt σ hIi
      have hstep := Spec.assign (A := A) (M := M) (base := base) (k := k)
        (e := .op .add (.var k) (.const 1)) (P := fun τ => τ = σ₁)
        (Q := fun τ => τ = σ₁.setVar k (i + 1)) hA hk
        (max_le (by simp [Expression.var, Expression.depth]) (by simp [Expression.depth]))
        (fun τ hτ => by
          subst hτ
          refine ⟨(i : ℤ) + 1, eval_op (hvar τ i hc₁ (by omega)) (eval_const (by
            rw [abs_one]; exact hM1)) rfl ?_, rfl⟩
          rw [abs_of_nonneg (show (0 : ℤ) ≤ (i : ℤ) + 1 by omega)]
          exact_mod_cast (show i + 1 ≤ M by omega))
      obtain ⟨k₂, σ₂, hk₂, hk₂T, rfl⟩ := hstep σ₁ rfl
      refine ⟨k₁ + k₂, _, .seq hk₁ hk₂, by omega, ⟨i + 1, hlt, hI₁⟩, ?_⟩
      have hc0 := (hI i σ hi hIi).1
      have hm : m = N - i := by
        rw [← hμ]
        show N - (σ.arrays 0 k).toNat = N - i
        rw [hc0, Int.toNat_natCast]
      show N - ((σ₁.setVar k ((i : ℤ) + 1)).arrays 0 k).toNat < m
      rw [State.setVar_self, Int.toNat_natCast_add_one]
      omega) N
  refine Spec.consequence (Spec.seq (R := fun σ => (∃ i ≤ N, I i σ) ∧ N - (σ.arrays 0 k).toNat ≤ N)
    (Spec.assign (e := .const 0) hA hk (by simp [Expression.depth])
      (fun σ hσ => ⟨0, eval_const (by simp), ⟨0, Nat.zero_le N, hP σ hσ⟩, Nat.sub_le _ _⟩))
    hloop) (fun _ h => h) ?_ ?_
  · rintro σ ⟨⟨i, hi, hIi⟩, h0⟩
    have hge : ¬ (i : ℤ) < N := by
      intro hlt
      rw [hev i σ hi hIi, ite_eq_left hlt] at h0
      exact absurd (Option.some.inj h0) one_ne_zero
    have : i = N := by omega
    exact this ▸ hIi
  · rw [hlen]
    have h1 : (Expression.const 0).length = 1 := rfl
    rw [h1, show n.length + 8 + 2 + (T + 16) = n.length + T + 26 by omega]
    omega

end B0180.Ram
