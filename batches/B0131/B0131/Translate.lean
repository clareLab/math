module

public import B0057.Failure

@[expose] public section

namespace B0131

open Finset B0057 B0057.Statements
open scoped BigOperators ComplexConjugate

variable {p : ℕ} [hp : Fact p.Prime]

theorem secondDigit_add_nsmul (u : ZMod (p ^ 2)) (j : ℕ) :
    secondDigit p (u + j • (p : ZMod (p ^ 2))) = secondDigit p u + j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [succ_nsmul, ← add_assoc, secondDigit_add, ih]
    push_cast
    ring

def translate (p : ℕ) (r s : ZMod p) : ResidueTriple p := (r.val • (p : ZMod (p ^ 2)), s, 0)

theorem phase_add_translate (v : ResidueTriple p) (r s : ZMod p) :
    phase p (v + translate p r s) =
      toCircle (p ^ 2) v.2.2 + toCircle p ((secondDigit p v.1 + r) * (v.2.1 + s)) := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  simp only [phase, translate, Prod.fst_add, Prod.snd_add, add_zero]
  rw [secondDigit_add_nsmul, ZMod.natCast_zmod_val]

theorem sum_sum_toCircle_mul_add (d w : ZMod p) :
    ∑ r : ZMod p, ∑ s : ZMod p,
      (AddCircle.toCircle (toCircle p ((d + r) * (w + s))) : ℂ) = p := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have h1 : ∀ r' : ZMod p, ∑ s : ZMod p, (AddCircle.toCircle (toCircle p (r' * (w + s))) : ℂ) =
      if r' = 0 then (p : ℂ) else 0 := by
    intro r'
    rw [← sum_toCircle_mul p r']
    refine Fintype.sum_equiv (Equiv.addLeft w) _ _ fun s => ?_
    simp only [Equiv.coe_addLeft]
    rw [mul_comm]
  calc ∑ r : ZMod p, ∑ s : ZMod p, (AddCircle.toCircle (toCircle p ((d + r) * (w + s))) : ℂ)
      = ∑ r' : ZMod p, ∑ s : ZMod p, (AddCircle.toCircle (toCircle p (r' * (w + s))) : ℂ) :=
        Fintype.sum_equiv (Equiv.addLeft d) _ _ fun r => by simp only [Equiv.coe_addLeft]
    _ = ∑ r' : ZMod p, if r' = 0 then (p : ℂ) else 0 := sum_congr rfl fun r' _ => h1 r'
    _ = p := by simp

theorem exists_inv_le_norm_of_sum_eq (a : ZMod p → ZMod p → ℂ)
    (h : ∑ r, ∑ s, a r s = p) : ∃ r s, 1 / (p : ℝ) ≤ ‖a r s‖ := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  by_contra hne
  push Not at hne
  have hlt : ∑ r : ZMod p, ∑ s : ZMod p, ‖a r s‖ < ∑ _r : ZMod p, ∑ _s : ZMod p, 1 / (p : ℝ) :=
    sum_lt_sum_of_nonempty univ_nonempty fun r _ =>
      sum_lt_sum_of_nonempty univ_nonempty fun s _ => hne r s
  have hle : (p : ℝ) ≤ ∑ r : ZMod p, ∑ s : ZMod p, ‖a r s‖ := by
    calc (p : ℝ) = ‖(p : ℂ)‖ := by simp
      _ = ‖∑ r, ∑ s, a r s‖ := by rw [h]
      _ ≤ ∑ r, ‖∑ s, a r s‖ := norm_sum_le _ _
      _ ≤ ∑ r, ∑ s, ‖a r s‖ := sum_le_sum fun r _ => norm_sum_le _ _
  have hval : ∑ _r : ZMod p, ∑ _s : ZMod p, 1 / (p : ℝ) = p := by
    simp only [sum_const, card_univ, ZMod.card, nsmul_eq_mul]
    rw [mul_one_div_cancel hp0, mul_one]
  linarith

theorem exists_translate_correlation {X : Type*} [Fintype X] [Nonempty X]
    (V : X → ResidueTriple p) :
    ∃ r s : ZMod p, 1 / (p : ℝ) ≤
      ‖𝔼 x, (AddCircle.toCircle (phase p (V x + translate p r s)) : ℂ) *
        conj (AddCircle.toCircle (toCircle (p ^ 2) (V x).2.2) : ℂ)‖ := by
  have hpt : ∀ x r s, (AddCircle.toCircle (phase p (V x + translate p r s)) : ℂ) *
      conj (AddCircle.toCircle (toCircle (p ^ 2) (V x).2.2) : ℂ) =
      (AddCircle.toCircle (toCircle p ((secondDigit p (V x).1 + r) * ((V x).2.1 + s))) : ℂ) := by
    intro x r s
    rw [phase_add_translate, coe_toCircle_add]
    linear_combination
      (AddCircle.toCircle (toCircle p ((secondDigit p (V x).1 + r) * ((V x).2.1 + s))) : ℂ) *
        mul_conj_toCircle (toCircle (p ^ 2) (V x).2.2)
  refine exists_inv_le_norm_of_sum_eq (fun r s => 𝔼 x,
    (AddCircle.toCircle (phase p (V x + translate p r s)) : ℂ) *
      conj (AddCircle.toCircle (toCircle (p ^ 2) (V x).2.2) : ℂ)) ?_
  simp only [hpt]
  simp_rw [← Finset.expect_sum_comm]
  simp only [sum_sum_toCircle_mul_add, Fintype.expect_const]

theorem translate_mem_carrier {q a b k : ℕ} (A : AdmissibleFamily p q a b k) {n : ℕ}
    {V : (Fin n → ZMod q) → ResidueTriple p} (hV : V ∈ A.family.carrier n) (r s : ZMod p) :
    (fun x => V x + translate p r s) ∈ A.family.carrier n := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have h1 := A.family.derivSubgroup_le_carrier n a (A.const_fst_mem n)
  have h2 := A.family.derivSubgroup_le_carrier n b (A.const_snd_mem n)
  have e : (fun x => V x + translate p r s) =
      V + (fun _ => ((r.val • (p : ZMod (p ^ 2)), 0, 0) : ResidueTriple p)) +
        (fun _ => ((0, s, 0) : ResidueTriple p)) := by
    funext x
    ext <;> simp [translate]
  have e1 : (fun _ => ((r.val • (p : ZMod (p ^ 2)), 0, 0) : ResidueTriple p)) =
      (r.val * p) • (fun _ : Fin n → ZMod q => ((1, 0, 0) : ResidueTriple p)) := by
    funext x
    simp only [Pi.smul_apply, Prod.smul_mk, smul_zero]
    simp only [nsmul_eq_mul, mul_one, Nat.cast_mul]
  have e2 : (fun _ => ((0, s, 0) : ResidueTriple p)) =
      s.val • (fun _ : Fin n → ZMod q => ((0, 1, 0) : ResidueTriple p)) := by
    funext x
    simp only [Pi.smul_apply, Prod.smul_mk, smul_zero]
    simp only [nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
  rw [e, e1, e2]
  exact add_mem (add_mem hV (nsmul_mem h1 _)) (nsmul_mem h2 _)

end B0131
