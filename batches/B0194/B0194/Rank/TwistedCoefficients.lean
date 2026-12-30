module

public import B0194.Rank.TwistedConjugation
public import B0194.Rank.OrbitCoefficients

@[expose] public noncomputable section

namespace B0194

open Matrix MonoidAlgebra
open scoped Classical

variable {G : Type*} [Group G] {d : ℕ} (π : G →* Matrix.GeneralLinearGroup (Fin d) ℂ)

theorem coeff_twistEntry (x : MonoidAlgebra ℂ G) (a b : Fin d) (g : G) :
    (twistEntry π x a b).coeff g = x.coeff g * (π g).val a b := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp [twistEntry_zero]
  | add x y hx hy => rw [twistEntry_add, coeff_add, coeff_add, Finsupp.add_apply,
      Finsupp.add_apply, hx, hy, add_mul]
  | single s r =>
    rw [twistEntry_single, coeff_single, coeff_single, Finsupp.single_apply, Finsupp.single_apply]
    split_ifs with h
    · rw [h]
    · rw [zero_mul]

namespace OrbitCoordinates

variable {V V' ι ρ : Type*} [MulAction G V] [MulAction G V']
  {label : ι → V} {row : ρ → V'} (C : OrbitCoordinates G label) (R : OrbitCoordinates G row)
  [Fintype ι] [Fintype ρ] (M : Matrix ρ ι (MonoidAlgebra ℂ G))
  (a : C.A) (b : R.A) (u : G)
  (N : Matrix (R.J b) (C.J a) (MonoidAlgebra ℂ (R.H b)))
  (he : C.block R (convolveCLM M) a b u = convolveCLM N)
  (P : Matrix (R.J b × Fin d) (C.J a × Fin d) (MonoidAlgebra ℂ (R.H b)))
  (hp : (C.prod d).block (R.prod d) (convolveCLM (twistOf π M)) a b u = convolveCLM P)

include he hp

theorem coeff_twistedBlock (i : R.J b) (j : C.J a) (s t : Fin d) (k : R.H b) :
    (P (i, s) (j, t)).coeff k = (N i j).coeff k *
      (π (R.t b i * (k.val * u⁻¹ * (C.t a j)⁻¹))).val s t := by
  have ht := (C.prod d).coeff_orbitMatrix (R.prod d) (twistOf π M) a b u P hp (i, s) (j, t) k
  rw [orbitMatrix, mul_diagonal, diagonal_mul, Matrix.submatrix_apply,
    coeff_mul_single_apply, mul_one, coeff_single_mul, inv_inv] at ht
  refine ht.trans ?_
  rw [C.coeff_orbitMatrix R M a b u N he, orbitMatrix, mul_diagonal, diagonal_mul,
    Matrix.submatrix_apply, coeff_mul_single_apply, mul_one, coeff_single_mul, inv_inv]
  exact coeff_twistEntry π _ s t _

theorem twistedBlock_mul :
    P * scalarBlocks (R.H b) (fun j => (π (C.t a j * u)).val) =
      scalarBlocks (R.H b) (fun i => (π (R.t b i)).val) * twistOf (π.comp (R.H b).subtype) N := by
  ext ⟨i, s⟩ ⟨j, t⟩ k
  rw [mul_scalarBlocks_apply, scalarBlocks_mul_apply, coeff_sum, coeff_sum,
    Finsupp.finsetSum_apply, Finsupp.finsetSum_apply]
  simp only [coeff_smul, Finsupp.smul_apply, smul_eq_mul, twistOf,
    C.coeff_twistedBlock π R M a b u N he P hp, coeff_twistEntry]
  let g := R.t b i * (k.val * u⁻¹ * (C.t a j)⁻¹)
  have heq : (π g).val * (π (C.t a j * u)).val =
      (π (R.t b i)).val * ((π.comp (R.H b).subtype) k).val := by
    change _ = (π (R.t b i)).val * (π k.val).val
    rw [← Units.val_mul, ← Units.val_mul, ← map_mul, ← map_mul]
    unfold g
    simp [mul_assoc]
  have hs := congrArg (fun A : Mat ℂ d d => (N i j).coeff k * A s t) heq
  simp only [Matrix.mul_apply, Finset.mul_sum] at hs
  convert hs using 1
  · exact Finset.sum_congr rfl fun l _ => by dsimp [g]; ring
  · exact Finset.sum_congr rfl fun l _ => by ring

theorem block_diagonalAction (x : L2 ((C.J a × Fin d) × R.H b)) :
    convolveCLM P (diagonalAction (fun j => π (C.t a j * u)) (R.H b) x) =
      diagonalAction (fun i => π (R.t b i)) (R.H b)
        (convolveCLM (twistOf (π.comp (R.H b).subtype) N) x) := by
  have heq := congrArg (fun A => convolveCLM A x) (C.twistedBlock_mul π R M a b u N he P hp)
  rw [convolveCLM_mul, convolveCLM_mul] at heq
  exact heq

end OrbitCoordinates

end B0194
