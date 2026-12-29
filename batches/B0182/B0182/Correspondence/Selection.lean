module

public import B0182.Correspondence.Choice

@[expose] public section

namespace B0182

open Finset
open scoped BigOperators ComplexConjugate Classical

section Selection

variable {G : Type*} [AddCommGroup G] [Fintype G]

def HasPhaseApprox (m k M : ℕ) [NeZero m] (ε : ℕ → ℝ) (f : G → ℂ) (h : Fin M → G) : Prop :=
  ∃ j : ℕ, 1 ≤ j ∧ j ≤ M ∧ ∃ P : G → UnitAddCircle, Statements.IsNonclassicalPoly k P ∧
    ∃ F : EuclideanSpace ℂ (Fin M → ZMod m) → ℂ, LipschitzWith (M : NNReal) F ∧
      1 / (j : ℝ) ≤ ‖𝔼 x, f x * conj (AddCircle.toCircle (P x) : ℂ)‖ ∧
      𝔼 x, ‖(AddCircle.toCircle (P x) : ℂ) -
        F (WithLp.toLp 2 fun a => f (x + ∑ t, (a t).val • h t))‖ ≤ ε j

theorem exists_not_hasPhaseApprox_isSampling {m k M L : ℕ} [NeZero m] (hML : M ≤ L)
    {ε : ℕ → ℝ} {f : G → ℂ} (a : ℕ → ℕ) (S : Finset ℕ)
    (net : (t : ℕ) → Finset (((Fin t → ZMod m) → ℂ) → ℂ))
    (hdec : 𝔼 h : Fin M → G, (if HasPhaseApprox m k M ε f h then (1 : ℝ) else 0) < 1 / 2)
    (hsamp : 𝔼 h : Fin L → G, (if IsSampling a S net f h then (0 : ℝ) else 1) ≤ 1 / 4) :
    ∃ h : Fin L → G, ¬ HasPhaseApprox m k M ε f (fun i => h (Fin.castLE hML i)) ∧
      IsSampling a S net f h := by
  by_contra hc
  have hpt : ∀ h : Fin L → G, (1 : ℝ) ≤
      (fun h' : Fin M → G => if HasPhaseApprox m k M ε f h' then (1 : ℝ) else 0)
        (fun i => h (Fin.castLE hML i)) +
      (if IsSampling a S net f h then (0 : ℝ) else 1) := fun h => by
    by_cases h1 : HasPhaseApprox m k M ε f (fun i => h (Fin.castLE hML i))
    · simp only [h1, ↓reduceIte]
      split_ifs <;> norm_num
    · by_cases h2 : IsSampling a S net f h
      · exact (hc ⟨h, h1, h2⟩).elim
      · simp only [h1, h2, ↓reduceIte]
        norm_num
  have key := expect_le_expect (s := univ) fun h _ => hpt h
  rw [Fintype.expect_const, expect_add_distrib] at key
  have e := expect_comp_restrict hML
    (fun h' : Fin M → G => if HasPhaseApprox m k M ε f h' then (1 : ℝ) else 0)
  rw [e] at key
  linarith

end Selection

theorem exists_of_not_strongInverse {m k : ℕ} [NeZero m] {ι : Type*} (G : ι → Type*)
    [∀ i, AddCommGroup (G i)] [∀ i, Fintype (G i)] (hG : ¬ Statements.StrongInverse m k G) :
    ∃ η : ℝ, 0 < η ∧ ∃ ε : ℕ → ℝ, (∀ j, 0 < ε j) ∧ Antitone ε ∧ ∀ M : ℕ,
      ∃ (i : ι) (f : G i → ℂ), (∀ x, ‖f x‖ ≤ 1) ∧ η ≤ gowersNorm (k + 1) f ∧
        𝔼 h : Fin M → G i, (if HasPhaseApprox m k M ε f h then (1 : ℝ) else 0) < 1 / 2 := by
  by_contra hc
  apply hG
  intro η hη ε hε hanti
  by_contra hM
  apply hc
  refine ⟨η, hη, ε, hε, hanti, fun M => ?_⟩
  by_contra hM'
  apply hM
  refine ⟨M, fun i f hf hηf => ⟨univ.filter (HasPhaseApprox m k M ε f), ?_,
    fun h hh => (mem_filter.1 hh).2⟩⟩
  have hle : 1 / 2 ≤ 𝔼 h : Fin M → G i, (if HasPhaseApprox m k M ε f h then (1 : ℝ) else 0) :=
    not_lt.1 fun hlt => hM' ⟨i, f, hf, hηf, hlt⟩
  rw [card_filter_eq_mul_expect, Fintype.card_fun, Fintype.card_fin]
  push_cast
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left hle (by positivity)

end B0182
