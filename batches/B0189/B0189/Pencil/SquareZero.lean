module

public import B0189.Pencil.Toeplitz
public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations

@[expose] public section

namespace B0189.Pencil

open MvPolynomial LinearPencil

variable {s : ℕ}

abbrev DualNumbers (s : ℕ) : Type := TrivSqZeroExt ℂ (Fin s → ℂ)

noncomputable def generator (a : Fin s) : SquareZeroAlgebra s :=
  Ideal.Quotient.mk _ (X a)

noncomputable def toDualAux (s : ℕ) : MvPolynomial (Fin s) ℂ →ₐ[ℂ] DualNumbers s :=
  aeval fun a => TrivSqZeroExt.inr (Pi.single a 1)

theorem fst_toDualAux_of_mem {p : MvPolynomial (Fin s) ℂ}
    (hp : p ∈ Ideal.span (Set.range (X : Fin s → MvPolynomial (Fin s) ℂ))) :
    (toDualAux s p).fst = 0 := by
  induction hp using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, rfl⟩ := hx
    simp [toDualAux]
  | zero => simp
  | add x y _ _ hx hy => simp [hx, hy]
  | smul r x _ hx => simp [hx]

theorem toDualAux_eq_zero_of_mem {p : MvPolynomial (Fin s) ℂ}
    (hp : p ∈ Ideal.span (Set.range (X : Fin s → MvPolynomial (Fin s) ℂ)) ^ 2) :
    toDualAux s p = 0 := by
  rw [pow_two] at hp
  refine Submodule.mul_induction_on hp (fun m hm n hn => ?_) (fun x y hx hy => ?_)
  · rw [map_mul]
    have h₁ := fst_toDualAux_of_mem hm
    have h₂ := fst_toDualAux_of_mem hn
    ext
    · simp [h₁]
    · simp [TrivSqZeroExt.snd_mul, h₁, h₂]
  · rw [map_add, hx, hy, add_zero]

noncomputable def toDual (s : ℕ) : SquareZeroAlgebra s →ₐ[ℂ] DualNumbers s :=
  Ideal.Quotient.liftₐ _ (toDualAux s) fun _ hp => toDualAux_eq_zero_of_mem hp

noncomputable def constPart (s : ℕ) : SquareZeroAlgebra s →+* ℂ :=
  ((TrivSqZeroExt.fstHom ℂ ℂ (Fin s → ℂ)).comp (toDual s)).toRingHom

noncomputable def linPart (a : Fin s) (x : SquareZeroAlgebra s) : ℂ :=
  (toDual s x).snd a

theorem toDual_mk (p : MvPolynomial (Fin s) ℂ) :
    toDual s (Ideal.Quotient.mk _ p) = toDualAux s p := by
  rfl

theorem constPart_apply (x : SquareZeroAlgebra s) : constPart s x = (toDual s x).fst := rfl

theorem linPart_mul (a : Fin s) (x y : SquareZeroAlgebra s) :
    linPart a (x * y) = constPart s x * linPart a y + linPart a x * constPart s y := by
  simp only [linPart, constPart_apply, map_mul, TrivSqZeroExt.snd_mul, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, op_smul_eq_mul]

theorem linPart_add (a : Fin s) (x y : SquareZeroAlgebra s) :
    linPart a (x + y) = linPart a x + linPart a y := by
  simp [linPart]

theorem linPart_sum {ι : Type*} (a : Fin s) (t : Finset ι) (f : ι → SquareZeroAlgebra s) :
    linPart a (∑ i ∈ t, f i) = ∑ i ∈ t, linPart a (f i) := by
  simp [linPart, TrivSqZeroExt.snd_sum, Finset.sum_apply]

theorem linPart_algebraMap (a : Fin s) (c : ℂ) :
    linPart a (algebraMap ℂ (SquareZeroAlgebra s) c) = 0 := by
  simp [linPart, AlgHom.commutes, TrivSqZeroExt.algebraMap_eq_inl]

theorem constPart_algebraMap (c : ℂ) :
    constPart s (algebraMap ℂ (SquareZeroAlgebra s) c) = c := by
  simp [constPart_apply, AlgHom.commutes, TrivSqZeroExt.algebraMap_eq_inl]

theorem toDual_generator (a : Fin s) :
    toDual s (generator a) = TrivSqZeroExt.inr (Pi.single a 1) := by
  rw [generator, toDual_mk, toDualAux, aeval_X]

theorem constPart_generator (a : Fin s) : constPart s (generator a) = 0 := by
  rw [constPart_apply, toDual_generator, TrivSqZeroExt.fst_inr]

theorem linPart_generator (a b : Fin s) : linPart a (generator b) = if a = b then 1 else 0 := by
  rw [linPart, toDual_generator, TrivSqZeroExt.snd_inr, Pi.single_apply]

theorem pencilMatrix_eq_ev {m n : Type*} (P : Fin s → Matrix m n ℂ) :
    pencilMatrix P = ev generator P := by
  ext i j
  simp only [pencilMatrix, ev, generator, map_sum, map_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← MvPolynomial.algebraMap_eq, Ideal.Quotient.mk_algebraMap]

theorem constPart_ev {m n : Type*} (P : Fin s → Matrix m n ℂ) (i : m) (j : n) :
    constPart s (ev generator P i j) = 0 := by
  simp [ev, constPart_generator, constPart_algebraMap]

theorem linPart_ev {m n : Type*} (a : Fin s) (P : Fin s → Matrix m n ℂ) (i : m) (j : n) :
    linPart a (ev generator P i j) = P a i j := by
  simp only [ev, linPart_sum, linPart_mul, linPart_algebraMap, linPart_generator,
    constPart_algebraMap, constPart_generator]
  simp

noncomputable def constMatrix {m n : Type*} (A : Matrix m n (SquareZeroAlgebra s)) : Matrix m n ℂ :=
  A.map (constPart s)

noncomputable def linMatrix {m n : Type*} (A : Matrix m n (SquareZeroAlgebra s)) :
    Fin s → Matrix m n ℂ :=
  fun a => A.map (linPart a)

variable {l m n : Type*} [Fintype m]

theorem constMatrix_mul (A : Matrix l m (SquareZeroAlgebra s))
    (B : Matrix m n (SquareZeroAlgebra s)) :
    constMatrix (A * B) = constMatrix A * constMatrix B :=
  Matrix.map_mul

theorem linMatrix_mul (A : Matrix l m (SquareZeroAlgebra s))
    (B : Matrix m n (SquareZeroAlgebra s))
    (a : Fin s) :
    linMatrix (A * B) a = constMatrix A * linMatrix B a + linMatrix A a * constMatrix B := by
  ext i k
  simp only [linMatrix, constMatrix, Matrix.map_apply, Matrix.mul_apply, Matrix.add_apply,
    linPart_sum, linPart_mul, Finset.sum_add_distrib]

theorem constMatrix_pencilMatrix (P : Fin s → Matrix l n ℂ) :
    constMatrix (pencilMatrix P) = 0 := by
  ext i j
  simp [constMatrix, pencilMatrix_eq_ev, constPart_ev]

theorem linMatrix_pencilMatrix (P : Fin s → Matrix l n ℂ) : linMatrix (pencilMatrix P) = P := by
  funext a
  ext i j
  simp [linMatrix, pencilMatrix_eq_ev, linPart_ev]

end B0189.Pencil
