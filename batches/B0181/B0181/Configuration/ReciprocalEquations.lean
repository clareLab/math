module

public import B0181.Configuration.Reciprocal
public import B0181.Representation.GateRows

@[expose] public section

open B0178

namespace B0181

open ReciprocalName

variable {n : ℕ}

theorem reciprocalEquation {G : Type} [AddCommGroup G] (v : ReciprocalName n → G)
    (h : ∀ g : ReciprocalGate n, v g.sum = v g.summand₁ + v g.summand₂) :
    (n + 1) • (v (.shifted 0) - v (.parameter 0)) = v .one := by
  let d := v (.shifted 0) - v (.parameter 0)
  have he (j : Fin n) : v (.shifted j.succ) - v (.parameter j.succ) = d := by
    have H := (h (.star₁ j)).symm.trans (h (.star₂ j))
    exact sub_eq_sub_iff_add_eq_add.mpr H
  have hi (i : Fin (n + 1)) :
      v (prefixName i) + v (suffixName i) - v (.parameter i) =
        v (suffixName 0) + (i.val + 1) • d := by
    induction i using Fin.induction with
    | zero =>
      simp only [prefixName, Fin.cases_zero, Fin.val_zero, zero_add, one_smul, d]
      abel
    | succ j ih =>
      have hp : v (prefixName j.succ) = v (prefixName j.castSucc) + v (.shifted j.succ) := by
        rw [show prefixName j.succ = .initial j by simp [prefixName]]
        exact h (.initial j)
      have hs : v (suffixName j.castSucc) = v (suffixName j.succ) + v (.parameter j.castSucc) := by
        rw [show suffixName j.castSucc = .terminal j by simp [suffixName]]
        exact h (.terminal j)
      rw [hs] at ih
      rw [hp, Fin.val_succ, add_smul, one_smul, ← add_assoc, ← Fin.val_castSucc j, ← ih,
        ← he j]
      abel
  have hlast := hi (Fin.last n)
  have hf : v (prefixName (Fin.last n)) = v .one + v (suffixName 0) := h .final
  rw [hf, show suffixName (Fin.last n) = .parameter (Fin.last n) by simp [suffixName],
    add_sub_cancel_right, Fin.val_last, add_comm (v .one)] at hlast
  exact (add_left_cancel hlast).symm

theorem not_dvd_of_reciprocalEquation {K : Type} [Field K] {p : ℕ} [CharP K p]
    (v : ReciprocalName n → K) (h1 : v .one = 1)
    (h : ∀ g : ReciprocalGate n, v g.sum = v g.summand₁ + v g.summand₂) : ¬ p ∣ n + 1 := by
  intro hd
  have he := reciprocalEquation v h
  rw [nsmul_eq_mul, (CharP.cast_eq_zero_iff K p _).mpr hd, zero_mul, h1] at he
  exact zero_ne_one he

theorem reciprocalWeight_eq_zero {G : Type} [AddCommGroup G]
    (w : ReciprocalName n ⊕ (ReciprocalOrdinary n × Fin 4) → G)
    (h1 : w (reciprocalSystem n).one = 0)
    (h : ∀ g, w ((reciprocalSystem n).product g) =
      w ((reciprocalSystem n).factor₁ g) + w ((reciprocalSystem n).factor₂ g))
    (r : ReciprocalName n) : w (.inl r) = 0 := by
  by_cases hr : r = .one
  · subst r
    exact h1
  let a : ReciprocalOrdinary n := ⟨r, hr⟩
  have h₀ := h (a, 0)
  have h₁ := h (a, 1)
  have h₂ := h (a, 2)
  simp [reciprocalSystem] at h₀ h₁ h₂
  rw [h₀, h₁, add_comm (w (.inr (a, 0)))] at h₂
  exact (add_right_cancel (h₂.symm.trans (zero_add _).symm))

theorem not_isGateValuation_reciprocalSystem {K : Type} [Field K]
    (v : ReciprocalName n ⊕ (ReciprocalOrdinary n × Fin 4) → K) :
    ¬ IsGateValuation (reciprocalSystem n) v := by
  intro h
  let r : ReciprocalOrdinary n := ⟨.parameter 0, by simp⟩
  have h₀ := h.product (r, 0)
  have h₁ := h.product (r, 1)
  simp [reciprocalSystem] at h₀ h₁
  have he := h.injective (h₀.trans ((mul_comm _ _).trans h₁.symm))
  simp at he

end B0181
