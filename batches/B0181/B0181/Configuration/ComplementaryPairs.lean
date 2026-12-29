module

public import B0181.Configuration.TripleProducts
public import Mathlib.Data.Set.Finite.Lattice

@[expose] public section

namespace B0181

open MvPolynomial

variable {ι Λ K : Type} [Field K]

theorem exists_complementary_pairs [Infinite K] [Finite ι] [Finite Λ]
    {x : ι → K} (hx : ∀ i, x i ≠ 0) {v : Λ → K}
    (hv : Function.Injective v) (hv₀ : ∀ l, v l ≠ 0) :
    ∃ c : Λ ⊕ ι × Bool → K, Function.Injective c ∧ (∀ l, c l ≠ 0) ∧ c ∘ Sum.inl = v ∧
      (∀ i, x i = c (.inr (i, true)) + c (.inr (i, false))) ∧
      ∀ i j b, x i ≠ c (.inr (j, b)) := by
  classical
  let D := Set.range x ∪ Set.range v
  have : Finite D := (Set.finite_range _).union (Set.finite_range _)
  let f (z : ι × Bool) : MvPolynomial ι K := if z.2 then X z.1 else C (x z.1) - X z.1
  have hc (z : ι × Bool) (a : K) : f z ≠ C a := by
    intro he
    have H₀ := congrArg (eval (0 : ι → K)) he
    have H₁ := congrArg (eval (1 : ι → K)) he
    rcases z with ⟨i, _ | _⟩ <;> simp [f] at H₀ H₁ <;> grind
  have hi : Function.Injective f := by
    rintro ⟨i, b⟩ ⟨j, d⟩ he
    have he' : b = d := by
      have H := congrArg (eval (0 : ι → K)) he
      cases b <;> cases d <;> first | rfl | simp [f, hx, Ne.symm (hx _)] at H
    subst d
    by_contra hn
    have hij : i ≠ j := fun h => hn (by rw [h])
    have H := congrArg (eval (Pi.single i (1 : K))) he
    have H' := congrArg (eval (0 : ι → K)) he
    cases b <;> simp [f, Ne.symm hij] at H H'
    grind
  let F : D ⊕ ι × Bool → MvPolynomial ι K := Sum.elim (fun a => C a.val) f
  have hF : Function.Injective F := by
    rintro (a | a) (b | b) he
    · exact congrArg Sum.inl (Subtype.ext (C_injective _ _ he))
    · exact (hc _ _ he.symm).elim
    · exact (hc _ _ he).elim
    · exact congrArg Sum.inr (hi he)
  have hn (a) : F a ≠ 0 := by
    rcases a with ⟨_, ⟨i, rfl⟩ | ⟨j, rfl⟩⟩ | z
    · exact (map_ne_zero_iff C (C_injective _ _)).mpr (hx i)
    · exact (map_ne_zero_iff C (C_injective _ _)).mpr (hv₀ j)
    · exact fun he => hc z 0 (he.trans (map_zero C).symm)
  obtain ⟨u, hu, hu₀⟩ := exists_injective_specialization F hF hn
  let c := Sum.elim v (fun z => eval u (f z))
  have he (z : ι × Bool) (a : K) (ha : a ∈ D) : a ≠ eval u (f z) := by
    intro h
    have H : (Sum.inl ⟨a, ha⟩ : D ⊕ ι × Bool) = Sum.inr z := hu (by simpa [F] using h)
    contradiction
  refine ⟨c, ?_, ?_, rfl, fun i => ?_, fun i j b => he (j, b) _ (.inl ⟨i, rfl⟩)⟩
  · rintro (a | a) (b | b) H
    · exact congrArg Sum.inl (hv H)
    · exact (he b _ (.inr ⟨a, rfl⟩) H).elim
    · exact (he a _ (.inr ⟨b, rfl⟩) H.symm).elim
    · have heq : (Sum.inr a : D ⊕ ι × Bool) = .inr b := hu H
      exact congrArg Sum.inr (Sum.inr_injective heq)
  · rintro (a | z)
    · exact hv₀ a
    · exact hu₀ (.inr z)
  · simp [c, f]

end B0181
