module

public import B0181.Flock.AdditionFrame

@[expose] public section

open B0178

namespace B0181

open GatePoint

variable {Λ A M K : Type} [Finite Λ] [Finite A] [Finite M] [Field K]
  [Fintype (GatePoint Λ A M)] [DecidableEq (GatePoint Λ A M)]
  {S : GateSystem Λ A M} {hS : S.IsAdmissible}
  {V : (GatePoint Λ A M → ℤ) → Submodule K (GatePoint Λ A M → K)} {r : ℕ}

local notation "P" => GatePoint Λ A M

theorem GateSystem.exists_additive_of_isFlock (hV : IsFlock K r V)
    (hM : ∀ B : Set P, (S.matroid hS).IsBase B ↔
      ∃ a, Function.Bijective (restrictTo (V a) B))
    {d : P} (hd : ¬ IsLinePoint d) (e : ℤ)
    (g₀ : A) (hx : ∀ g, lineDifference (flockValuation V r) d (S.summand₁ g) = e)
    (hy : ∀ g, lineDifference (flockValuation V r) d (S.summand₂ g) = e)
    (hz : ∀ g, lineDifference (flockValuation V r) d (S.sum g) = e) :
    ∃ c : Λ → K, (∀ s, lineDifference (flockValuation V r) d s = e → c s ≠ 0) ∧
      ∀ g, c (S.sum g) = c (S.summand₁ g) + c (S.summand₂ g) := by
  choose a f H using fun g => GateSystem.exists_additionFrame hV hM hd e g (hx g) (hy g) (hz g)
  let c (g : A) (s : Λ) := f g (name s) 2 / f g (name s) 1
  have he (g : A) (s : Λ) (hs : lineDifference (flockValuation V r) d s = e) :
      c g₀ s = c g s := by
    have hn : ¬ (S.matroid hS).Indep {zero, infinity, name s} := by
      have hcard : ({zero, infinity, name s} : Set P).ncard = 3 :=
        Set.ncard_eq_three.mpr ⟨zero, infinity, name s, by simp, by simp, by simp, rfl⟩
      intro hi
      rcases (matroidOfLines_indep.mp hi) with hi | hi
      · omega
      · apply hi.2 commonLine (.inl rfl)
        intro x h
        simp at h
        rcases h with rfl | rfl | rfl <;> trivial
    obtain ⟨hb, hu, hv, hl, -⟩ := H g
    obtain ⟨hb', hu', hv', hl', -⟩ := H g₀
    obtain ⟨he, -, -, hf⟩ := hl s hs
    obtain ⟨he', -, -, hf'⟩ := hl' s hs
    obtain ⟨h₁, h₂⟩ := line_apply_eq hV hM hn (by simp) hb' hb (hu'.trans hu.symm)
      (hv'.trans hv.symm) (he'.trans he.symm) hf' hf
    unfold c
    rw [h₁, h₂]
  refine ⟨c g₀, fun s hs => ?_, fun g => ?_⟩
  · obtain ⟨-, h₁, h₂, -⟩ := (H g₀).2.2.2.1 s hs
    exact div_ne_zero h₂ h₁
  · rw [he g _ (hz g), he g _ (hx g), he g _ (hy g)]
    exact (H g).2.2.2.2

theorem not_dvd_of_isFlock_reciprocal {n p : ℕ} [CharP K p]
    [Fintype (ReciprocalPoint n)] [DecidableEq (ReciprocalPoint n)]
    {W : (ReciprocalPoint n → ℤ) → Submodule K (ReciprocalPoint n → K)}
    (hW : IsFlock K r W)
    (hN : ∀ B : Set (ReciprocalPoint n),
      ((reciprocalSystem n).matroid (reciprocalSystem_isAdmissible n)).IsBase B ↔
        ∃ a, Function.Bijective (restrictTo (W a) B)) : ¬ p ∣ n + 1 := by
  let d : ReciprocalPoint n := addition .final 0
  have hd : ¬ IsLinePoint d := fun h => h
  let e := lineDifference (flockValuation W r) d (.inl .one)
  have he := lineDifference_reciprocal (isMatroidValuation_flockValuation hW hN) hd
  obtain ⟨c, hc, h⟩ := GateSystem.exists_additive_of_isFlock hW hN hd e .final
    (fun g => he g.summand₁) (fun g => he g.summand₂) (fun g => he g.sum)
  have h1 := hc (.inl .one) rfl
  intro hp
  have H := reciprocalEquation (fun s => c (.inl s)) h
  rw [nsmul_eq_mul, (CharP.cast_eq_zero_iff K p _).mpr hp, zero_mul] at H
  exact h1 H.symm

end B0181
