module

public import SelbergOrthogonality.Definitions
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

open Filter Finset
open scoped ComplexConjugate

namespace Selberg

def Factors (a : Coeff) : Prop :=
  ∃ m : ℕ, ∃ f : Fin m → Coeff, (∀ i, Primitive (f i)) ∧ ∏ i, f i = a

theorem Factors.one : Factors 1 :=
  ⟨0, Fin.elim0, fun i => Fin.elim0 i, by simp⟩

theorem Primitive.factors {a : Coeff} (ha : Primitive a) : Factors a :=
  ⟨1, fun _ => a, fun _ => ha, by simp⟩

theorem Factors.mul {a b : Coeff} (ha : Factors a) (hb : Factors b) : Factors (a * b) := by
  obtain ⟨m, f, hf, rfl⟩ := ha
  obtain ⟨n, g, hg, rfl⟩ := hb
  refine ⟨m+n, Fin.append f g, ?_, ?_⟩
  · intro i
    refine Fin.addCases (motive := fun i => Primitive (Fin.append f g i)) ?_ ?_ i
    · intro j
      simpa using hf j
    · intro j
      simpa using hg j
  · rw [Fin.prod_univ_add]
    simp

theorem factors_of_degree (d : Coeff → ℝ)
    (gap : ∀ a, Member a → a ≠ 1 → 1 ≤ d a)
    (add : ∀ b c, Member b → Member c → d (b * c) = d b + d c)
    (a : Coeff) (ha : Member a) : Factors a := by
  obtain ⟨n, hn⟩ := exists_nat_gt (d a)
  induction n generalizing a with
  | zero =>
    by_cases h : a = 1
    · exact h.symm ▸ Factors.one
    · have := gap a ha h
      simp at hn
      linarith
  | succ n ih =>
    by_cases h : a = 1
    · exact h.symm ▸ Factors.one
    by_cases hp : Primitive a
    · exact hp.factors
    have hsplit : ¬∀ b c : Coeff, Member b → Member c → a = b * c → b = 1 ∨ c = 1 :=
      fun h' => hp ⟨ha, h, h'⟩
    push Not at hsplit
    obtain ⟨b, c, hb, hc, rfl, hbn, hcn⟩ := hsplit
    rw [add b c hb hc, Nat.cast_succ] at hn
    exact (ih b hb (by linarith [gap c hc hcn])).mul (ih c hc (by linarith [gap b hb hbn]))

end Selberg
