module

public import B0181.Spectra.Frobenius
public import Mathlib.Algebra.BigOperators.Group.Finset.Pi

@[expose] public section

open B0178

namespace B0181.DifferencePolynomial

variable {m k l : ℕ}

theorem exists_iterate (i : Fin k) (n : ℕ) (f : DifferencePolynomial m k) :
    ∃ g : DifferencePolynomial m k, ∀ (K : Type) [Field K] (σ : K ≃+* K)
      (z : Fin k → ℤ) (x : Fin m → K),
      g.eval (fun j => σ ^ z j) x =
        (σ ^ (z i * (n : ℤ))) (f.eval (fun j => σ ^ z j) x) := by
  induction n with
  | zero => exact ⟨f, by intros; simp⟩
  | succ n ih =>
    obtain ⟨g, hg⟩ := ih
    refine ⟨apply i g, fun K _ σ z x => ?_⟩
    rw [eval, hg, Nat.cast_succ, mul_add, mul_one, add_comm, zpow_add, RingAut.mul_apply]

theorem exists_nonneg_shift (u : Fin k → ℤ) (hu : 0 ≤ u) (f : DifferencePolynomial m k)
    (s : Finset (Fin k)) :
    ∃ g : DifferencePolynomial m k, ∀ (K : Type) [Field K] (σ : K ≃+* K)
      (z : Fin k → ℤ) (x : Fin m → K),
      g.eval (fun j => σ ^ z j) x =
        (σ ^ (∑ i ∈ s, z i * u i)) (f.eval (fun j => σ ^ z j) x) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨f, by intros; simp⟩
  | @insert i s hi ih =>
    obtain ⟨g, hg⟩ := ih
    obtain ⟨h, hh⟩ := exists_iterate i (u i).toNat g
    refine ⟨h, fun K _ σ z x => ?_⟩
    rw [hh, hg, Int.toNat_of_nonneg (hu i), Finset.sum_insert hi, zpow_add, RingAut.mul_apply]

theorem exists_linear_shift (w : Fin l → Fin k → ℤ) (f : DifferencePolynomial m l) :
    ∃ t : Fin k → ℤ, ∀ u ≥ t, ∃ g : DifferencePolynomial m k,
      ∀ (K : Type) [Field K] (σ : K ≃+* K) (z : Fin k → ℤ) (x : Fin m → K),
        g.eval (fun j => σ ^ z j) x =
          (σ ^ (∑ i, z i * u i)) (f.eval (fun j => σ ^ (∑ i, z i * w j i)) x) := by
  induction f with
  | var i =>
    refine ⟨0, fun u hu => ?_⟩
    obtain ⟨g, hg⟩ := exists_nonneg_shift u hu (var (k := k) i) Finset.univ
    exact ⟨g, fun K _ σ z x => hg K σ z x⟩
  | const a => exact ⟨0, fun _ _ => ⟨const a, by intros; simp [eval]⟩⟩
  | add f g hf hg =>
    obtain ⟨s, hs⟩ := hf
    obtain ⟨t, ht⟩ := hg
    refine ⟨s ⊔ t, fun u hu => ?_⟩
    obtain ⟨f', hf'⟩ := hs u (le_sup_left.trans hu)
    obtain ⟨g', hg'⟩ := ht u (le_sup_right.trans hu)
    exact ⟨add f' g', fun _ _ _ _ _ => by rw [eval, eval, hf', hg', map_add]⟩
  | mul f g hf hg =>
    obtain ⟨s, hs⟩ := hf
    obtain ⟨t, ht⟩ := hg
    refine ⟨s ⊔ t, fun u hu => ?_⟩
    obtain ⟨f', hf'⟩ := hs u (le_sup_left.trans hu)
    obtain ⟨g', hg'⟩ := ht u (le_sup_right.trans hu)
    exact ⟨mul f' g', fun _ _ _ _ _ => by rw [eval, eval, hf', hg', map_mul]⟩
  | neg f hf =>
    obtain ⟨s, hs⟩ := hf
    refine ⟨s, fun u hu => ?_⟩
    obtain ⟨g, hg⟩ := hs u hu
    exact ⟨neg g, fun _ _ _ _ _ => by rw [eval, eval, hg, map_neg]⟩
  | apply j f hf =>
    obtain ⟨s, hs⟩ := hf
    refine ⟨s - w j, fun u hu => ?_⟩
    obtain ⟨g, hg⟩ := hs (u + w j) (sub_le_iff_le_add.mp hu)
    refine ⟨g, fun K _ σ z x => ?_⟩
    rw [hg, eval, ← RingAut.mul_apply, ← zpow_add, ← Finset.sum_add_distrib]
    simp only [Pi.add_apply, mul_add]

theorem exists_linear_powers (w : Fin l → Fin k → ℤ) (f : DifferencePolynomial m l) :
    ∃ g : DifferencePolynomial m k,
      ∀ (K : Type) [Field K] (σ : K ≃+* K) (z : Fin k → ℤ) (x : Fin m → K),
        g.eval (fun j => σ ^ z j) x = 0 ↔
          f.eval (fun j => σ ^ (∑ i, z i * w j i)) x = 0 := by
  obtain ⟨t, ht⟩ := exists_linear_shift w f
  obtain ⟨g, hg⟩ := ht t le_rfl
  refine ⟨g, fun K _ σ z x => ?_⟩
  rw [hg, map_eq_zero_iff _ (σ ^ _).injective]

end B0181.DifferencePolynomial
