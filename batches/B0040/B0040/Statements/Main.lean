module

public import B0040.Statements.Lin

@[expose] public section

namespace B0040.Statements

open B0040

/-- R0091 Linear systems over ℤ/p, for every odd prime p, whose operator solutions detect the
  nontrivial words of finitely presented groups: for every odd prime p, the map reduce p defined in
  the batch's Statements directory sends a finite presentation of a group Π with n generators and a
  list R of relators, together with a word w, to a system of at most 2^{4p+6}·N² linear equations in
  at most 2^{4p+6}·N² variables over ℤ/p, where N = 1 + n + |R| + ℓ and ℓ is the total length of the
  relators and of w, such that, for the central generator J of the solution group Γ of the system, w
  ≠ 1 in Π if and only if J ≠ 1 in Γ, if and only if the system has an operator solution; and w has
  nontrivial image in some finite quotient of Π if and only if J has nontrivial image in some finite
  quotient of Γ, if and only if J has nontrivial image in some finite-dimensional unitary
  representation of Γ, if and only if the system has a finite-dimensional operator solution -/
def ReductionModP : Prop :=
  ∀ p : ℕ, p.Prime → 3 ≤ p → ∀ (P : FinPres) (w : Word P.n),
    (P.word w ≠ 1 ↔ (reduce p P w).J ≠ 1) ∧
    ((reduce p P w).J ≠ 1 ↔ (reduce p P w).HasOpSol) ∧
    (SurvivesFin (P.word w) ↔ SurvivesFin (reduce p P w).J) ∧
    (SurvivesFin (reduce p P w).J ↔
      ∃ (d : ℕ) (φ : (reduce p P w).Γ →* Matrix.unitaryGroup (Fin d) ℂ),
        φ (reduce p P w).J ≠ 1) ∧
    (SurvivesFin (reduce p P w).J ↔ (reduce p P w).HasFinOpSol) ∧
    Fintype.card (reduce p P w).V ≤ 2 ^ (4 * p + 6) * P.size w ^ 2 ∧
    Fintype.card (reduce p P w).R ≤ 2 ^ (4 * p + 6) * P.size w ^ 2

/-- R0092 Lists of constraints x = 0 and x + y + z = c modulo m, for every odd m ≥ 3, whose operator
  solutions detect the nontrivial words of finitely presented groups: for every odd m ≥ 3, the map
  toLin m defined in the batch's Statements directory sends a finite presentation of a group Π with
  n generators and a list R of relators, together with a word w, to a list of at most 2^{8m+8}·N²
  constraints over ℤ/m in at most 2^{8m+8}·N² variables, each of the form x = 0 or x + y + z = c
  with variables x, y, z, not necessarily distinct, and c in ℤ/m, where N = 1 + n + |R| + ℓ and ℓ is
  the total length of the relators and of w, such that the list, read as a linear system over ℤ/m,
  has an operator solution if and only if w ≠ 1 in Π, and a finite-dimensional operator solution if
  and only if w has nontrivial image in some finite quotient of Π -/
def ReductionLinM : Prop :=
  ∀ m : ℕ, Odd m → 3 ≤ m → ∀ (P : FinPres) (w : Word P.n),
    ((toLin m P w).HasOpSol ↔ P.word w ≠ 1) ∧
    ((toLin m P w).HasFinOpSol ↔ SurvivesFin (P.word w)) ∧
    Fintype.card (toLin m P w).V ≤ 2 ^ (8 * m + 8) * P.size w ^ 2 ∧
    (toLin m P w).cons.length ≤ 2 ^ (8 * m + 8) * P.size w ^ 2

/-- R0093 Linear systems over ℤ whose central generator J has order m in the solution group and in
  none of its finite-dimensional unitary representations, for every odd m ≥ 3: for every odd m ≥ 3
  there are an integer matrix A and an integer vector b such that the central generator J of the
  solution group Γ_m(A, b) of the system Ax = b modulo m has order m in Γ_m(A, b), while φ(J) does
  not have order m for any finite-dimensional unitary representation φ of Γ_m(A, b); one such system
  is the list of constraints that the map toLin m defined in the batch's Statements directory
  assigns to the presentation ⟨a, t | t a a t⁻¹ a⁻¹ a⁻¹ a⁻¹⟩ of the Baumslag–Solitar group BS(2, 3)
  and the word w = t a t⁻¹ a t a⁻¹ t⁻¹ a⁻¹, read as a system over ℤ with one row for each
  constraint, the numbers of occurrences of the variables as coefficients and right-hand sides in
  {0, …, m − 1}; and for prime m the same holds, with φ(J) = 1 for every finite-dimensional unitary
  representation φ, for the system over ℤ/m that the map reduce m assigns to the same input, both in
  its own solution group and in Γ_m(A, b) for its coefficients and right-hand sides read in {0, …, m
  − 1} -/
def SeparatingSystems : Prop :=
  (∀ m : ℕ, Odd m → 3 ≤ m → ∃ (k n : ℕ) (A : Matrix (Fin k) (Fin n) ℤ) (b : Fin k → ℤ),
      orderOf (IntSys.J m A b) = m ∧
      ∀ (d : ℕ) (φ : IntSys.Γ m A b →* Matrix.unitaryGroup (Fin d) ℂ),
        orderOf (φ (IntSys.J m A b)) ≠ m) ∧
  (∀ m : ℕ, Odd m → 3 ≤ m →
      orderOf (IntSys.J m (toLin m bs bsWord).denseA (toLin m bs bsWord).denseB) = m ∧
      ∀ (d : ℕ) (φ : IntSys.Γ m (toLin m bs bsWord).denseA (toLin m bs bsWord).denseB →*
          Matrix.unitaryGroup (Fin d) ℂ),
        orderOf (φ (IntSys.J m (toLin m bs bsWord).denseA (toLin m bs bsWord).denseB)) ≠ m) ∧
  (∀ p : ℕ, p.Prime → 3 ≤ p →
      orderOf (reduce p bs bsWord).J = p ∧
      (∀ (d : ℕ) (φ : (reduce p bs bsWord).Γ →* Matrix.unitaryGroup (Fin d) ℂ),
        φ (reduce p bs bsWord).J = 1) ∧
      orderOf (IntSys.J p (reduce p bs bsWord).denseA (reduce p bs bsWord).denseB) = p ∧
      ∀ (d : ℕ) (φ : IntSys.Γ p (reduce p bs bsWord).denseA (reduce p bs bsWord).denseB →*
          Matrix.unitaryGroup (Fin d) ℂ),
        φ (IntSys.J p (reduce p bs bsWord).denseA (reduce p bs bsWord).denseB) = 1)

end B0040.Statements
