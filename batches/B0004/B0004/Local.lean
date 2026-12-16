import B0004.Statements.Construction

namespace B0004

open Finset Statements

lemma sgn_xor (a b : Bool) : sgn (a ^^ b) = sgn a * sgn b := by
  cases a <;> cases b <;> norm_num [sgn]

lemma sgn_mul_self (a : Bool) : sgn a * sgn a = 1 := by cases a <;> norm_num [sgn]

lemma sgn_not (a : Bool) : sgn (!a) = - sgn a := by cases a <;> norm_num [sgn]

lemma abs_sgn (a : Bool) : |sgn a| = 1 := by cases a <;> norm_num [sgn]

lemma sgn_inj {a b : Bool} (h : sgn a = sgn b) : a = b := by
  cases a <;> cases b <;> norm_num [sgn] at h <;> rfl

section Chi

variable {B : Type}

noncomputable def chi (T : Finset B) (y : B → Bool) : ℝ := ∏ b ∈ T, sgn (y b)

lemma abs_chi (T : Finset B) (y : B → Bool) : |chi T y| = 1 := by
  rw [chi, abs_prod]
  exact prod_eq_one fun b _ => abs_sgn _

lemma chi_xor (T : Finset B) (y d : B → Bool) :
    chi T (fun b => y b ^^ d b) = chi T y * chi T d := by
  simp only [chi, sgn_xor, prod_mul_distrib]

lemma chi_single_flip [DecidableEq B] (T : Finset B) (d : B → Bool) {b0 : B} (hb0 : b0 ∈ T)
    (hd : d b0 = true) (honly : ∀ b ∈ T, d b = true → b = b0) : chi T d = -1 := by
  rw [chi, ← mul_prod_erase T _ hb0, hd, prod_eq_one fun b hb => ?_]
  · norm_num [sgn]
  · simp [sgn, show d b = false by grind]

lemma sum_eq_zero_of_flip {α : Type} (s : Finset α) (f : α → ℝ) (τ : α → α)
    (hmem : ∀ a ∈ s, τ a ∈ s) (hinv : ∀ a ∈ s, τ (τ a) = a) (hneg : ∀ a ∈ s, f (τ a) = - f a) :
    ∑ a ∈ s, f a = 0 := by
  have h : ∑ a ∈ s, f a = ∑ a ∈ s, f (τ a) :=
    sum_nbij' τ τ hmem hmem hinv hinv (fun a ha => by rw [hinv a ha])
  rw [sum_congr rfl hneg, sum_neg_distrib] at h
  linarith

end Chi

section Clauses

variable {V : Type} [DecidableEq V]

lemma clause3_holds (x : V → Bool) (a b c : V) (α β γ : Bool) :
    (∃ l ∈ ({(a, α), (b, β), (c, γ)} : Clause V), x l.1 = l.2) ↔
      (x a = α ∨ x b = β ∨ x c = γ) := by
  simp

lemma clause3_exact {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (α β γ : Bool) :
    ({(a, α), (b, β), (c, γ)} : Clause V).card = 3 ∧
      (({(a, α), (b, β), (c, γ)} : Clause V).image Prod.fst).card = 3 := by
  simp [hab, hac, hbc]

lemma xorCNF_holds (a b c : V) (r : Bool) (x : V → Bool) :
    (∀ cl ∈ xorCNF a b c r, ∃ l ∈ cl, x l.1 = l.2) ↔ (x a ^^ x b ^^ x c) = r := by
  simp only [xorCNF, forall_mem_image, mem_filter, mem_univ, true_and, clause3_holds, Prod.forall]
  cases x a <;> cases x b <;> cases x c <;> cases r <;> decide

lemma xorCNF_exact {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (r : Bool) :
    ∀ cl ∈ xorCNF a b c r, cl.card = 3 ∧ (cl.image Prod.fst).card = 3 := by
  simp only [xorCNF, forall_mem_image]
  exact fun _ _ => clause3_exact hab hac hbc _ _ _

lemma xorCNF_card (a b c : V) (r : Bool) : (xorCNF a b c r).card ≤ 4 := by
  refine card_image_le.trans (le_of_eq ?_)
  revert r
  decide

end Clauses

end B0004
