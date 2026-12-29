module

public import B0181.Flock.GateEquations

@[expose] public section

open B0178

namespace B0181.GateSystem

open GatePoint

variable {Λ A M K : Type} [Field K]

structure SatisfiesHomogeneousEquations (S : GateSystem Λ A M) (σ : K ≃+* K)
    (w : Λ → ℤ) (c : Λ → K) : Prop extends S.SatisfiesEquations σ w c where
  homogeneous_sum : ∀ g, w (S.summand₁ g) = w (S.sum g) → w (S.summand₂ g) = w (S.sum g) →
    c (S.sum g) = c (S.summand₁ g) + c (S.summand₂ g)

variable [Finite Λ] [Finite A] [Finite M] {S : GateSystem Λ A M} {hS : S.IsAdmissible}

local notation "P" => GatePoint Λ A M

theorem exists_homogeneousEquations_of_isFlock [Fintype P] [DecidableEq P]
    {V : (P → ℤ) → Submodule K (P → K)} {r : ℕ} {σ : K ≃+* K}
    (hV : IsFlock K r V)
    (hM : ∀ B : Set P, (S.matroid hS).IsBase B ↔
      ∃ a, Function.Bijective (restrictTo (V a) B))
    (hσ : ∀ a w, w ∈ V a ↔ σ ∘ w ∈ V (a + 1)) {d : P} (hd : ¬ IsLinePoint d) :
    ∃ (w : Λ → ℤ) (c : Λ → K), S.SatisfiesHomogeneousEquations σ w c := by
  let ν := flockValuation V r
  let e := lineDifference ν d
  let w (x : Λ) := e S.one - e x
  have dep (x : Λ) : ¬ (S.matroid hS).Indep {zero, infinity, name x} :=
    not_indep_triple (by simp) (by simp) (by simp) (ℓ := commonLine)
      (.inl rfl) trivial trivial trivial
  choose f hf using fun x => exists_isFlockSlope hV hM hσ (dep x) (by simp)
    (e x) (ν {name x, d, infinity} - ν {d, zero, infinity})
  have hν := isMatroidValuation_flockValuation hV hM
  let c (x : Λ) := f x / f S.one
  have hadd (g : A) (hx : w (S.summand₁ g) = w (S.sum g))
      (hy : w (S.summand₂ g) = w (S.sum g)) :
      c (S.sum g) = c (S.summand₁ g) + c (S.summand₂ g) := by
    have H (s : Λ) (h : w s = w (S.sum g)) : e s = e (S.sum g) := by
      unfold w at h
      omega
    obtain ⟨a, F, hb, hu, hv, hl, hs⟩ := exists_additionFrame hV hM hd (e (S.sum g)) g
      (H _ hx) (H _ hy) rfl
    have hF (x : Λ) (h : w x = w (S.sum g)) :
        F (name x) 2 / F (name x) 1 = (σ ^ e (S.sum g)) (f x) := by
      obtain ⟨hc, h₁, h₂, he⟩ := hl x (H _ h)
      rw [← hu]
      exact (hf x).2 a _ hb (by rw [hu, hv, sub_zero, H _ h])
        (by rw [hc, hu, add_sub_cancel_right]) _ _ h₁ h₂ he
    rw [hF _ rfl, hF _ hx, hF _ hy, ← map_add] at hs
    unfold c
    rw [(σ ^ e (S.sum g)).injective hs, add_div]
  refine ⟨w, c, ⟨fun x => div_ne_zero (hf x).1 (hf _).1, div_self (hf _).1, sub_self _,
    fun g => ?_, slope_product hV hM hσ hd ν rfl hf,
    fun g hx hy hz => hadd g (hx.trans hz.symm) (hy.trans hz.symm)⟩, hadd⟩
  have H := lineDifference_product hν hd g
  unfold w e ν
  omega

theorem exists_homogeneousEquations {β : Type} [Fintype β] [DecidableEq β] {p : ℕ}
    (e : P ≃ β) (h : p ∈ flockCharacteristicSet ((S.matroid hS).mapEquiv e))
    {d : P} (hd : ¬ IsLinePoint d) :
    ∃ (L : Type) (_ : Field L) (_ : Finite L) (_ : CharP L p) (σ : L ≃+* L)
      (w : Λ → ℤ) (c : Λ → L), S.SatisfiesHomogeneousEquations σ w c := by
  classical
  let : Fintype P := Fintype.ofFinite _
  obtain ⟨L, _, _, _, σ, r, V, hV, hσ, hM⟩ := exists_finite_isFlock_of_mapEquiv e h
  exact ⟨L, inferInstance, inferInstance, inferInstance, σ,
    exists_homogeneousEquations_of_isFlock hV hM hσ hd⟩

end B0181.GateSystem
