module

public import B0199.Cohomology.StableCount
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

noncomputable section

namespace B0199.Cyclic

open B0198.Arithmetic B0198.Twists NumberField Filter Topology Matrix IntegralRepresentation

variable {p : ℕ} [Fact p.Prime] {F L : Type} [Field F] [Field L] [Algebra F L] {m : ℕ}
  {σ : IntegralRepresentation p Gal(L/F) m} (hσ : ContinuousIntegral σ)
  [NumberField F] {S : Finset (PrimeIdeal F)}
  {R : ∀ v : Place F, Submodule ℚ_[p] (H1P p (σ.restrictTo (decomposition L v)))}

theorem card_levelSelmer_le_iterate (hun : ∀ q ∉ S, ∀ g ∈ (primeAbove L q).inertia Gal(L/F),
    σ.toFun g = 1) (hfin : ∀ n, (levelSelmer hσ S R n).Finite) {N l₀ E : ℕ} (hN : 0 < N)
    (hstep : ∀ n (h : N ≤ n), l₀ ≤ n → Nat.card (castH1 hσ h ⊤ '' levelSelmer hσ S R n) ≤ p ^ E) :
    ∃ M : ℕ, ∀ n, Nat.card (levelSelmer hσ S R n) ≤ M * p ^ (n / N * E) := by
  classical
  refine ⟨(Finset.range (l₀ + N)).sup fun r => Nat.card (levelSelmer hσ S R r), fun n => ?_⟩
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn : n < l₀ + N
    · have h1 : Nat.card (levelSelmer hσ S R n) ≤
          (Finset.range (l₀ + N)).sup fun r => Nat.card (levelSelmer hσ S R r) :=
        Finset.le_sup (f := fun r => Nat.card (levelSelmer hσ S R r)) (Finset.mem_range.mpr hn)
      exact h1.trans (Nat.le_mul_of_pos_right _ (pow_pos (Fact.out : p.Prime).pos _))
    · push Not at hn
      have hNn : N ≤ n := by omega
      have h1 := card_levelSelmer_le hσ hun hfin hNn
      have h2 := hstep n hNn (by omega)
      have h3 := ih (n - N) (by omega)
      have hdiv : n / N = (n - N) / N + 1 := by
        conv_lhs => rw [show n = n - N + N by omega]
        exact Nat.add_div_right _ hN
      calc Nat.card (levelSelmer hσ S R n) ≤
            Nat.card (castH1 hσ hNn ⊤ '' levelSelmer hσ S R n) *
              Nat.card (levelSelmer hσ S R (n - N)) := h1
        _ ≤ p ^ E * (((Finset.range (l₀ + N)).sup fun r => Nat.card (levelSelmer hσ S R r)) *
              p ^ ((n - N) / N * E)) := Nat.mul_le_mul h2 h3
        _ = ((Finset.range (l₀ + N)).sup fun r => Nat.card (levelSelmer hσ S R r)) *
              p ^ (n / N * E) := by
          rw [hdiv, add_mul, one_mul, pow_add]
          ring

theorem exists_card_levelSelmer_le [CompactSpace Gal(L/F)]
    (hinv : ∀ x, (∀ g, σ.toFun g x = x) → x = 0)
    (hun : ∀ q ∉ S, ∀ g ∈ (primeAbove L q).inertia Gal(L/F), σ.toFun g = 1)
    (hinvS : ∀ q ∈ S, ∀ x, (∀ g : decomposition L (.inl q), σ.toFun g x = x) → x = 0)
    (hfdS : ∀ q ∈ S, FiniteDimensional ℚ_[p] (R (.inl q)))
    (hinf : ∀ (v : InfinitePlace F) (z : cocyclesP p (σ.restrictTo (decomposition L (.inr v)))),
      (Submodule.Quotient.mk z : H1P p (σ.restrictTo (decomposition L (.inr v)))) = 0)
    (hfrob : ∀ q ∉ S, ∀ z : cocyclesP p (σ.restrictTo (decomposition L (.inl q))),
      (∀ g : decomposition L (.inl q), g.1 ∈ (primeAbove L q).inertia Gal(L/F) → z.1 g = 0) →
        (Submodule.Quotient.mk z : H1P p (σ.restrictTo (decomposition L (.inl q)))) = 0)
    [∀ v : Place F, CompactSpace (decomposition L v)]
    [FiniteDimensional ℚ_[p] (rationalSelmer σ R)]
    (hfin : ∀ n, (levelSelmer hσ S R n).Finite) (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℝ, ∀ n : ℕ, (Nat.card (levelSelmer hσ S R n) : ℝ) ≤
      K * (p : ℝ) ^ ((n : ℝ) * (Module.finrank ℚ_[p] (rationalSelmer σ R) + ε)) := by
  set s := Module.finrank ℚ_[p] (rationalSelmer σ R)
  obtain ⟨c, hc⟩ := exists_card_stableImage_le hσ hinv hun hinvS hfdS hinf hfrob hfin
  obtain ⟨N, hN⟩ := exists_nat_gt ((c : ℝ) / ε)
  have hN0 : 0 < N := by
    have : (0 : ℝ) ≤ (c : ℝ) / ε := by positivity
    exact_mod_cast this.trans_lt hN
  obtain ⟨l₀, hl₀, hst⟩ := exists_stable hσ hfin N
  obtain ⟨M, hM⟩ := card_levelSelmer_le_iterate hσ hun hfin (E := N * s + c) hN0
    fun n h hn => by rw [hst n h hn]; exact hc N
  refine ⟨M, fun n => ?_⟩
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  calc (Nat.card (levelSelmer hσ S R n) : ℝ) ≤ (M * p ^ (n / N * (N * s + c)) : ℕ) := by
        exact_mod_cast hM n
    _ = M * (p : ℝ) ^ (((n / N * (N * s + c) : ℕ) : ℝ)) := by
        rw [Real.rpow_natCast]
        push_cast
        ring
    _ ≤ M * (p : ℝ) ^ ((n : ℝ) * (s + ε)) := by
        refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hp1 ?_)
          (Nat.cast_nonneg _)
        have hq : ((n / N : ℕ) : ℝ) * N ≤ n := by
          exact_mod_cast Nat.div_mul_le_self n N
        have hq' : ((n / N : ℕ) : ℝ) ≤ (n : ℝ) / N := by
          rw [le_div_iff₀ (by exact_mod_cast hN0)]
          exact hq
        have hcN : (c : ℝ) / N ≤ ε := by
          rw [div_le_iff₀ (by exact_mod_cast hN0)]
          rw [div_lt_iff₀ hε] at hN
          linarith
        push_cast
        have h1 : ((n / N : ℕ) : ℝ) * (N * s) ≤ n * s := by
          calc ((n / N : ℕ) : ℝ) * (N * s) = (((n / N : ℕ) : ℝ) * N) * s := by ring
            _ ≤ n * s := mul_le_mul_of_nonneg_right hq (Nat.cast_nonneg _)
        have h2 : ((n / N : ℕ) : ℝ) * c ≤ n * ε := by
          calc ((n / N : ℕ) : ℝ) * c ≤ ((n : ℝ) / N) * c :=
                mul_le_mul_of_nonneg_right hq' (Nat.cast_nonneg _)
            _ = n * ((c : ℝ) / N) := by ring
            _ ≤ n * ε := mul_le_mul_of_nonneg_left hcN (Nat.cast_nonneg _)
        nlinarith

end B0199.Cyclic
