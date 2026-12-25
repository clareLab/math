module

public import B0057.Statements.Main

@[expose] public section

namespace B0115

open B0057 B0057.Statements Finset
open scoped BigOperators ComplexConjugate Classical

namespace Statements

noncomputable def residueCircle (q : ℕ) (r : ZMod q) : UnitAddCircle :=
  ((r.val : ℝ) / (q : ℝ) : ℝ)

def secondDigitModP (p : ℕ) (r : ZMod (p ^ 2)) : ZMod p :=
  ((r.val / p : ℕ) : ZMod p)

noncomputable def tripleFunction {V : Type*} (p : ℕ)
    (T : (V → ZMod (p ^ 2)) × (V → ZMod p) × (V → ZMod (p ^ 2))) (x : V) : ℂ :=
  (AddCircle.toCircle (residueCircle (p ^ 2) (T.2.2 x) +
    residueCircle p (secondDigitModP p (T.1 x) * T.2.1 x)) : ℂ)

def translateTable {q n M : ℕ} (f : (Fin n → ZMod q) → ℂ) (h : Fin M → Fin n → ZMod q)
    (x : Fin n → ZMod q) : (Fin M → ZMod q) → ℂ :=
  fun a => f (x + ∑ i, a i • h i)

def TranslateApproximation {q n M : ℕ} [NeZero q] (k : ℕ) (C ε : ℝ)
    (f : (Fin n → ZMod q) → ℂ) (h : Fin M → Fin n → ZMod q) : Prop :=
  ∀ P : (Fin n → ZMod q) → UnitAddCircle, IsNonclassicalPoly k P →
    ∀ F : ((Fin M → ZMod q) → ℂ) → ℂ,
      ‖𝔼 x, f x * conj (AddCircle.toCircle (P x) : ℂ)‖ ≤
        C * 𝔼 x, ‖(AddCircle.toCircle (P x) : ℂ) - F (translateTable f h x)‖ + ε

def TranslateRecovery {q n M : ℕ} (f : (Fin n → ZMod q) → ℂ) (h : Fin M → Fin n → ZMod q) :
    Prop :=
  ∀ P : (Fin n → ZMod q) → UnitAddCircle, ∃ F : ((Fin M → ZMod q) → ℂ) → ℂ,
    ∀ x, F (translateTable f h x) = (AddCircle.toCircle (P x) : ℂ)

noncomputable def primeFieldTriples (p k n : ℕ) [Fact p.Prime] :
    Finset (((Fin n → ZMod p) → ZMod (p ^ 2)) × ((Fin n → ZMod p) → ZMod p) ×
      ((Fin n → ZMod p) → ZMod (p ^ 2))) :=
  univ.filter fun T =>
    IsNonclassicalPoly (p + 1) (fun x => residueCircle (p ^ 2) (T.1 x)) ∧
    T.2.1 ∈ AddSubgroup.closure {g | ∃ e ≤ k - p - 1,
      ∃ A : Fin e → ((Fin n → ZMod p) →+ ZMod p), ∃ c : Fin e → ZMod p,
        g = fun x => ∏ l, (A l x + c l)} ∧
    IsNonclassicalPoly k (fun x => residueCircle (p ^ 2) (T.2.2 x))

noncomputable def primeSquareTriples (p k n : ℕ) [Fact p.Prime] :
    Finset (((Fin n → ZMod (p ^ 2)) → ZMod (p ^ 2)) × ((Fin n → ZMod (p ^ 2)) → ZMod p) ×
      ((Fin n → ZMod (p ^ 2)) → ZMod (p ^ 2))) :=
  univ.filter fun T =>
    IsNonclassicalPoly 1 T.1 ∧
    (∃ ℓ : (Fin n → ZMod (p ^ 2)) → ZMod (p ^ 2), IsNonclassicalPoly (k - 1) ℓ ∧
      ∀ x, ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p) (ℓ x) = T.2.1 x) ∧
    IsNonclassicalPoly k T.2.2

/-- R0271 The strong inverse conjecture for the Gowers U^{k+1} norm fails over F_p for every
  k ≥ p + 3 in every dimension n ≥ D(M+1)^(k−1) + log_p(1/η): for every prime p and every k ≥ p + 3
  there are c > 0 and a natural number D such that for every M, every η > 0 and every n with
  p^(D(M+1)^(k−1)) ≤ η·p^n there are f : F_p^n → ℂ with |f| = 1, a non-classical polynomial
  P₀ : F_p^n → ℝ/ℤ of degree at most k with |E_x f(x)·e(−P₀(x))| ≥ p^(−3/2), so that
  ‖f‖_{U^{k+1}} ≥ p^(−3/2), and a set H of at least (1 − η)·p^(nM) tuples h ∈ (F_p^n)^M such that
  for every h ∈ H, every m with 1 ≤ m ≤ M, every non-classical polynomial P : F_p^n → ℝ/ℤ of degree
  at most k with |E_x f(x)·e(−P(x))| ≥ 1/m and every F : ℂ^(F_p^M) → ℂ, E_x
  |e(P(x)) − F((f(x + a·h))_{a ∈ F_p^M})| ≥ c/m, where e(θ) = exp(2πiθ) and
  a·h = a_1h_1 + ⋯ + a_Mh_M -/
def QuantitativeStrongInverseFailsPrimeField : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : ℕ), p + 3 ≤ k → ∃ c : ℝ, 0 < c ∧ ∃ D : ℕ,
    ∀ (M : ℕ) (η : ℝ), 0 < η → ∀ n : ℕ, (p : ℝ) ^ (D * (M + 1) ^ (k - 1)) ≤ η * (p : ℝ) ^ n →
      ∃ f : (Fin n → ZMod p) → ℂ, (∀ x, ‖f x‖ = 1) ∧
        (∃ P₀ : (Fin n → ZMod p) → UnitAddCircle, IsNonclassicalPoly k P₀ ∧
          (p : ℝ) ^ (-(3 / 2 : ℝ)) ≤ ‖𝔼 x, f x * conj (AddCircle.toCircle (P₀ x) : ℂ)‖) ∧
        (p : ℝ) ^ (-(3 / 2 : ℝ)) ≤ gowersNorm (k + 1) f ∧
        ∃ H : Finset (Fin M → Fin n → ZMod p), (1 - η) * (p : ℝ) ^ (n * M) ≤ H.card ∧
          ∀ h ∈ H, ∀ m : ℕ, 1 ≤ m → m ≤ M →
            ∀ P : (Fin n → ZMod p) → UnitAddCircle, IsNonclassicalPoly k P →
              1 / (m : ℝ) ≤ ‖𝔼 x, f x * conj (AddCircle.toCircle (P x) : ℂ)‖ →
              ∀ F : ((Fin M → ZMod p) → ℂ) → ℂ, c / m ≤
                𝔼 x, ‖(AddCircle.toCircle (P x) : ℂ) - F (fun a => f (x + ∑ i, a i • h i))‖

/-- R0272 The analogue over (Z/p²)^n of the strong inverse conjecture for the Gowers U^{k+1} norm
  fails for every k ≥ 2 in every dimension n ≥ D(M+1)^(k−1) + log_p(1/η): for every prime p and
  every k ≥ 2 there are c > 0 and a natural number D such that for every M, every η > 0 and every n
  with p^(D(M+1)^(k−1)) ≤ η·p^n there are f : (Z/p²)^n → ℂ with |f| = 1, a non-classical polynomial
  P₀ : (Z/p²)^n → ℝ/ℤ of degree at most k with |E_x f(x)·e(−P₀(x))| ≥ p^(−3/2), so that
  ‖f‖_{U^{k+1}} ≥ p^(−3/2), and a set H of at least (1 − η)·p^(2nM) tuples h ∈ ((Z/p²)^n)^M such
  that for every h ∈ H, every m with 1 ≤ m ≤ M, every non-classical polynomial P : (Z/p²)^n → ℝ/ℤ of
  degree at most k with |E_x f(x)·e(−P(x))| ≥ 1/m and every F : ℂ^((Z/p²)^M) → ℂ, E_x
  |e(P(x)) − F((f(x + a·h))_{a ∈ (Z/p²)^M})| ≥ c/m, where e(θ) = exp(2πiθ) and
  a·h = a_1h_1 + ⋯ + a_Mh_M -/
def QuantitativeStrongInverseFailsPrimeSquare : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : ℕ), 2 ≤ k → ∃ c : ℝ, 0 < c ∧ ∃ D : ℕ,
    ∀ (M : ℕ) (η : ℝ), 0 < η → ∀ n : ℕ, (p : ℝ) ^ (D * (M + 1) ^ (k - 1)) ≤ η * (p : ℝ) ^ n →
      ∃ f : (Fin n → ZMod (p ^ 2)) → ℂ, (∀ x, ‖f x‖ = 1) ∧
        (∃ P₀ : (Fin n → ZMod (p ^ 2)) → UnitAddCircle, IsNonclassicalPoly k P₀ ∧
          (p : ℝ) ^ (-(3 / 2 : ℝ)) ≤ ‖𝔼 x, f x * conj (AddCircle.toCircle (P₀ x) : ℂ)‖) ∧
        (p : ℝ) ^ (-(3 / 2 : ℝ)) ≤ gowersNorm (k + 1) f ∧
        ∃ H : Finset (Fin M → Fin n → ZMod (p ^ 2)), (1 - η) * (p : ℝ) ^ (2 * n * M) ≤ H.card ∧
          ∀ h ∈ H, ∀ m : ℕ, 1 ≤ m → m ≤ M →
            ∀ P : (Fin n → ZMod (p ^ 2)) → UnitAddCircle, IsNonclassicalPoly k P →
              1 / (m : ℝ) ≤ ‖𝔼 x, f x * conj (AddCircle.toCircle (P x) : ℂ)‖ →
              ∀ F : ((Fin M → ZMod (p ^ 2)) → ℂ) → ℂ, c / m ≤
                𝔼 x, ‖(AddCircle.toCircle (P x) : ℂ) - F (fun a => f (x + ∑ i, a i • h i))‖

/-- R0273 Correlation bound and recovery of every phase from M random translates on the random
  counterexample family over F_p: for every prime p and every k ≥ p + 3 there are C > 0 and a
  natural number D such that for all M and n, if (R, Y, W) is uniform among the triples with
  R : F_p^n → Z/p² such that R/p² is a non-classical polynomial of degree at most p + 1,
  Y : F_p^n → F_p a polynomial of degree at most k − p − 1, and W : F_p^n → Z/p² such that W/p² is
  a non-classical polynomial of degree at most k, f(x) = e(W(x)/p² + d(R(x))·Y(x)/p) with d(r) the
  second base-p digit of r, and h is uniform in (F_p^n)^M independent of (R, Y, W), then with
  probability at least 1 − p^(D(M+1)^(k−1))·p^(−n/2) every non-classical polynomial
  P : F_p^n → ℝ/ℤ of degree at most k and every F : ℂ^(F_p^M) → ℂ satisfy |E_x f(x)·e(−P(x))| ≤
  C·E_x |e(P(x)) − F((f(x + a·h))_{a ∈ F_p^M})| + p^(−n/4); and for all M₀, M, n with 1 ≤ M₀ ≤ M,
  with the same f and h, with probability at least 1 − M₀·p^(M₀)/p^n − p^(2n)/p^binom(M₀ − 1, k − 1)
  for every P : F_p^n → ℝ/ℤ there is F : ℂ^(F_p^M) → ℂ with F((f(x + a·h))_{a ∈ F_p^M}) = e(P(x))
  for every x, where e(θ) = exp(2πiθ) and a·h = a_1h_1 + ⋯ + a_Mh_M -/
def RandomTranslatesPrimeField : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : ℕ), p + 3 ≤ k →
    (∃ C : ℝ, 0 < C ∧ ∃ D : ℕ, ∀ M n : ℕ,
      (((primeFieldTriples p k n ×ˢ (univ : Finset (Fin M → Fin n → ZMod p))).filter
        fun Th => ¬ TranslateApproximation k C ((p : ℝ) ^ (-(n : ℝ) / 4))
          (tripleFunction p Th.1) Th.2).card : ℝ) ≤
      (p : ℝ) ^ (D * (M + 1) ^ (k - 1)) * (p : ℝ) ^ (-(n : ℝ) / 2) *
        ((primeFieldTriples p k n).card * (p : ℝ) ^ (n * M))) ∧
    ∀ M₀ M n : ℕ, 1 ≤ M₀ → M₀ ≤ M →
      (((primeFieldTriples p k n ×ˢ (univ : Finset (Fin M → Fin n → ZMod p))).filter
        fun Th => ¬ TranslateRecovery (tripleFunction p Th.1) Th.2).card : ℝ) ≤
      ((M₀ : ℝ) * (p : ℝ) ^ M₀ / (p : ℝ) ^ n +
          (p : ℝ) ^ (2 * n) / (p : ℝ) ^ ((M₀ - 1).choose (k - 1))) *
        ((primeFieldTriples p k n).card * (p : ℝ) ^ (n * M))

/-- R0274 Correlation bound and recovery of every phase from M random translates on the random
  counterexample family over (Z/p²)^n: for every prime p and every k ≥ 2 there are C > 0 and a
  natural number D such that for all M and n, if (R, Y, W) is uniform among the triples with
  R : (Z/p²)^n → Z/p² an affine map, Y : (Z/p²)^n → F_p the reduction mod p of some
  ℓ : (Z/p²)^n → Z/p² such that ℓ/p² is a non-classical polynomial of degree at most k − 1, and
  W : (Z/p²)^n → Z/p² such that W/p² is a non-classical polynomial of degree at most k,
  f(x) = e(W(x)/p² + d(R(x))·Y(x)/p) with d(r) the second base-p digit of r, and h is uniform in
  ((Z/p²)^n)^M independent of (R, Y, W), then with probability at least
  1 − p^(D(M+1)^(k−1))·p^(−n/2) every non-classical polynomial P : (Z/p²)^n → ℝ/ℤ of degree at most
  k and every F : ℂ^((Z/p²)^M) → ℂ satisfy |E_x f(x)·e(−P(x))| ≤ C·E_x
  |e(P(x)) − F((f(x + a·h))_{a ∈ (Z/p²)^M})| + p^(−n/4); and for all M₀, M, n with 1 ≤ M₀ ≤ M, with
  the same f and h, with probability at least 1 − M₀·p^(M₀)/p^n − p^(4n)/p^binom(M₀ − 1, k − 1) for
  every P : (Z/p²)^n → ℝ/ℤ there is F : ℂ^((Z/p²)^M) → ℂ with
  F((f(x + a·h))_{a ∈ (Z/p²)^M}) = e(P(x)) for every x, where e(θ) = exp(2πiθ) and
  a·h = a_1h_1 + ⋯ + a_Mh_M -/
def RandomTranslatesPrimeSquare : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : ℕ), 2 ≤ k →
    (∃ C : ℝ, 0 < C ∧ ∃ D : ℕ, ∀ M n : ℕ,
      (((primeSquareTriples p k n ×ˢ (univ : Finset (Fin M → Fin n → ZMod (p ^ 2)))).filter
        fun Th => ¬ TranslateApproximation k C ((p : ℝ) ^ (-(n : ℝ) / 4))
          (tripleFunction p Th.1) Th.2).card : ℝ) ≤
      (p : ℝ) ^ (D * (M + 1) ^ (k - 1)) * (p : ℝ) ^ (-(n : ℝ) / 2) *
        ((primeSquareTriples p k n).card * (p : ℝ) ^ (2 * n * M))) ∧
    ∀ M₀ M n : ℕ, 1 ≤ M₀ → M₀ ≤ M →
      (((primeSquareTriples p k n ×ˢ (univ : Finset (Fin M → Fin n → ZMod (p ^ 2)))).filter
        fun Th => ¬ TranslateRecovery (tripleFunction p Th.1) Th.2).card : ℝ) ≤
      ((M₀ : ℝ) * (p : ℝ) ^ M₀ / (p : ℝ) ^ n +
          (p : ℝ) ^ (4 * n) / (p : ℝ) ^ ((M₀ - 1).choose (k - 1))) *
        ((primeSquareTriples p k n).card * (p : ℝ) ^ (2 * n * M))

end Statements

end B0115
