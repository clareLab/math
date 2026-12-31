module

public import B0198.Cohomology.TameNormalization
import Mathlib.Tactic.Abel

public section

namespace B0198.Cohomology

variable {G A : Type} [Group G] [TopologicalSpace G] [AddCommGroup A]
  {φ τ : G} {q : ℕ} {c : G → G → A}

theorem odd_smul_eq (h2 : ∀ a : A, a + a = 0) (hq : Odd q) (a : A) : q • a = a := by
  obtain ⟨k, rfl⟩ := hq
  rw [add_smul, one_smul, mul_comm, mul_smul, two_smul, h2, smul_zero, zero_add]

omit [TopologicalSpace G] in
theorem tame_powers (eq : φ * τ = τ ^ q * φ) (a b : ℕ) :
    φ ^ b * τ ^ a = τ ^ (q ^ b * a) * φ ^ b := by
  induction b with
  | zero => simp
  | succ b ih =>
    have e : SemiconjBy φ τ (τ ^ q) := eq
    rw [pow_succ' φ, mul_assoc, ih, ← mul_assoc, (e.pow_right _).eq, ← pow_mul,
      pow_succ' q, mul_assoc, mul_assoc]

theorem tame_residual (hq : Odd q) (eq : φ * τ = τ ^ q * φ)
    (h2 : ∀ a : A, a + a = 0) (hc : CentralCocycle c)
    (ht : ∀ a b : ℕ, c (τ ^ a) (τ ^ b) = 0)
    (hf : ∀ a b : ℕ, c (φ ^ a) (φ ^ b) = 0)
    (hm : ∀ a b : ℕ, c (τ ^ a) (φ ^ b) = 0) (a b i j : ℕ) :
    c (τ ^ a * φ ^ b) (τ ^ i * φ ^ j) = b • i • relationError φ τ q c := by
  have left (r s t : ℕ) : c (τ ^ r) (τ ^ s * φ ^ t) = 0 := by
    have e := hc.2 (τ ^ r) (τ ^ s) (φ ^ t)
    simpa only [← pow_add, ht, hm, zero_add] using e.symm
  have right (r s t : ℕ) : c (τ ^ r * φ ^ s) (φ ^ t) = 0 := by
    have e := hc.2 (τ ^ r) (φ ^ s) (φ ^ t)
    simpa only [← pow_add, hf, hm, zero_add] using e
  have pure (r s t u : ℕ) : c (τ ^ r * φ ^ s) (τ ^ t * φ ^ u) = c (φ ^ s) (τ ^ t) := by
    have e := hc.2 (τ ^ r) (φ ^ s) (τ ^ t * φ ^ u)
    have f := hc.2 (φ ^ s) (τ ^ t) (φ ^ u)
    rw [hm, zero_add, ← mul_assoc, tame_powers eq, mul_assoc, ← pow_add, left, add_zero] at e
    rw [tame_powers eq, right, add_zero, hm, zero_add] at f
    exact e.trans f.symm
  have lp (s t u : ℕ) : c (φ ^ s) (τ ^ t * φ ^ u) = c (φ ^ s) (τ ^ t) := by
    simpa using pure 0 s t u
  have rp (r s t : ℕ) : c (τ ^ r * φ ^ s) (τ ^ t) = c (φ ^ s) (τ ^ t) := by
    simpa using pure r s t 0
  have first (s t : ℕ) : c (φ ^ s) (τ ^ t) = t • c (φ ^ s) τ := by
    induction t with
    | zero => simpa using hf s 0
    | succ t ih =>
      have e := hc.2 (φ ^ s) (τ ^ t) (τ ^ 1)
      rw [tame_powers eq, rp, ht, zero_add, pow_one, ← pow_succ, ih, ← succ_nsmul] at e
      exact e.symm
  have second (s : ℕ) : c (φ ^ s) τ = s • c φ τ := by
    induction s with
    | zero => simpa using ht 0 1
    | succ s ih =>
      have e := hc.2 (φ ^ s) (φ ^ 1) τ
      have l := lp s q 1
      rw [pow_one] at l
      rw [hf, zero_add, pow_one, ← pow_succ, eq, l, first, odd_smul_eq h2 hq,
        ih, add_comm (c φ τ), ← succ_nsmul] at e
      exact e
  have z (r : ℕ) : c (τ ^ r) τ = 0 := by simpa using ht r 1
  have w : c (τ ^ q) φ = 0 := by simpa using hm q 1
  have y : c 1 τ = 0 := by simpa using ht 0 1
  rw [pure, first, second, smul_comm i b]
  simp [relationError, w, z, y]

end B0198.Cohomology
