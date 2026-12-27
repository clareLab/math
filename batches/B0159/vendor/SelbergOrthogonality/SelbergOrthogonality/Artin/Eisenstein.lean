module

public import SelbergDefinitions.Artin.Eisenstein
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Three
public import Mathlib.NumberTheory.NumberField.Cyclotomic.PID
public import Mathlib.RingTheory.Norm.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm

@[expose] public section

noncomputable section

open NumberField

namespace Selberg.Artin

lemma hζ : IsPrimitiveRoot (IsCyclotomicExtension.zeta 3 ℚ Eis) 3 :=
  IsCyclotomicExtension.zeta_spec 3 ℚ Eis

lemma η_sq : η ^ 2 = -η - 1 := by
  have := IsCyclotomicExtension.Rat.Three.eta_sq hζ
  simpa [η, IsCyclotomicExtension.Rat.Three.coe_eta] using this

lemma η_cube : η ^ 3 = 1 := hζ.toInteger_cube_eq_one

lemma η_mul_η : η * η = -η - 1 := by rw [← sq, η_sq]

def pb : PowerBasis ℤ O := hζ.integralPowerBasis

lemma pb_gen : pb.gen = η := hζ.integralPowerBasis_gen

lemma pb_dim : pb.dim = 2 := by
  simp [pb, IsPrimitiveRoot.integralPowerBasis_dim, Nat.totient_prime Nat.prime_three]

lemma exists_coord (a : O) : ∃ x y : ℤ, a = x + y * η := by
  have ha : a ∈ Algebra.adjoin ℤ {η} := by
    rw [← pb_gen, pb.adjoin_gen_eq_top]; trivial
  induction ha using Algebra.adjoin_induction with
  | mem x hx =>
    rw [Set.mem_singleton_iff.mp hx]; exact ⟨0, 1, by simp⟩
  | algebraMap r => exact ⟨r, 0, by simp⟩
  | add a b _ _ ha hb =>
    obtain ⟨x, y, rfl⟩ := ha
    obtain ⟨x', y', rfl⟩ := hb
    exact ⟨x + x', y + y', by push_cast; ring⟩
  | mul a b _ _ ha hb =>
    obtain ⟨x, y, rfl⟩ := ha
    obtain ⟨x', y', rfl⟩ := hb
    refine ⟨x * x' - y * y', x * y' + x' * y - y * y', ?_⟩
    have h := η_mul_η
    push_cast
    linear_combination (y * y' : O) * h

lemma coord_eq_zero {x y : ℤ} (h : (x : O) + y * η = 0) : x = 0 ∧ y = 0 := by
  have h1 : (y : O) * η = -x := by linear_combination h
  have h2 : ((x ^ 2 - x * y + y ^ 2 : ℤ) : O) = 0 := by
    have e := η_mul_η
    push_cast
    linear_combination (↑x - ↑y * η - ↑y) * h1 + (y : O) ^ 2 * e
  have h3 : x ^ 2 - x * y + y ^ 2 = 0 := by exact_mod_cast h2
  constructor <;> nlinarith [sq_nonneg (x - y), sq_nonneg x, sq_nonneg y]

lemma coord_inj {x y x' y' : ℤ} (h : (x : O) + y * η = x' + y' * η) : x = x' ∧ y = y' := by
  have := coord_eq_zero (x := x - x') (y := y - y') (by push_cast; linear_combination h)
  omega

lemma coord_spec (a : O) : a = cx a + cy a * η := Classical.epsilon_spec (Classical.epsilon_spec (exists_coord a))

lemma coord_of {a : O} (x y : ℤ) (h : a = x + y * η) : cx a = x ∧ cy a = y :=
  coord_inj ((coord_spec a).symm.trans h)

lemma cx_add (a b : O) : cx (a + b) = cx a + cx b :=
  (coord_of (cx a + cx b) (cy a + cy b)
    (by conv_lhs => rw [coord_spec a, coord_spec b]
        push_cast; ring)).1

lemma cy_add (a b : O) : cy (a + b) = cy a + cy b :=
  (coord_of (cx a + cx b) (cy a + cy b)
    (by conv_lhs => rw [coord_spec a, coord_spec b]
        push_cast; ring)).2

lemma mul_coord (a b : O) : a * b = ((cx a * cx b - cy a * cy b : ℤ) : O) +
    ((cx a * cy b + cx b * cy a - cy a * cy b : ℤ) : O) * η := by
  conv_lhs => rw [coord_spec a, coord_spec b]
  push_cast; linear_combination (↑(cy a) * ↑(cy b) : O) * η_mul_η

lemma cx_mul (a b : O) : cx (a * b) = cx a * cx b - cy a * cy b :=
  (coord_of _ _ (mul_coord a b)).1

lemma cy_mul (a b : O) : cy (a * b) = cx a * cy b + cx b * cy a - cy a * cy b :=
  (coord_of _ _ (mul_coord a b)).2

lemma cx_intCast (n : ℤ) : cx (n : O) = n := (coord_of n 0 (by simp)).1

lemma cy_intCast (n : ℤ) : cy (n : O) = 0 := (coord_of n 0 (by simp)).2

lemma cx_one : cx (1 : O) = 1 := (coord_of 1 0 (by simp)).1

lemma cy_one : cy (1 : O) = 0 := (coord_of 1 0 (by simp)).2

lemma cx_zero : cx (0 : O) = 0 := (coord_of 0 0 (by simp)).1

lemma cy_zero : cy (0 : O) = 0 := (coord_of 0 0 (by simp)).2

lemma cx_η : cx η = 0 := (coord_of 0 1 (by simp)).1

lemma cy_η : cy η = 1 := (coord_of 0 1 (by simp)).2

lemma cx_neg (a : O) : cx (-a) = -cx a :=
  (coord_of (-cx a) (-cy a) (by conv_lhs => rw [coord_spec a]
                                push_cast; ring)).1

lemma cy_neg (a : O) : cy (-a) = -cy a :=
  (coord_of (-cx a) (-cy a) (by conv_lhs => rw [coord_spec a]
                                push_cast; ring)).2

lemma cx_sub (a b : O) : cx (a - b) = cx a - cx b := by
  rw [sub_eq_add_neg, cx_add, cx_neg]; ring

lemma cy_sub (a b : O) : cy (a - b) = cy a - cy b := by
  rw [sub_eq_add_neg, cy_add, cy_neg]; ring

lemma cx_intCast_mul (n : ℤ) (a : O) : cx (n * a) = n * cx a := by
  rw [cx_mul, cx_intCast, cy_intCast]; ring

lemma cy_intCast_mul (n : ℤ) (a : O) : cy (n * a) = n * cy a := by
  rw [cy_mul, cx_intCast, cy_intCast]; ring

lemma nf_mul (a b : O) : nf (a * b) = nf a * nf b := by
  simp only [nf, cx_mul, cy_mul]; ring

lemma nf_nonneg (a : O) : 0 ≤ nf a := by
  unfold nf; nlinarith [sq_nonneg (cx a - cy a), sq_nonneg (cx a), sq_nonneg (cy a)]

lemma nf_eq_zero {a : O} : nf a = 0 ↔ a = 0 := by
  constructor
  · intro h
    unfold nf at h
    have hx : cx a = 0 := by nlinarith [sq_nonneg (cx a - cy a), sq_nonneg (cx a), sq_nonneg (cy a)]
    have hy : cy a = 0 := by nlinarith [sq_nonneg (cx a - cy a), sq_nonneg (cx a), sq_nonneg (cy a)]
    rw [coord_spec a, hx, hy]; simp
  · rintro rfl
    have h1 : cx (0 : O) = 0 := (coord_of 0 0 (by simp)).1
    have h2 : cy (0 : O) = 0 := (coord_of 0 0 (by simp)).2
    simp [nf, h1, h2]

lemma nf_intCast (n : ℤ) : nf (n : O) = n ^ 2 := by simp [nf, cx_intCast, cy_intCast]

def bas : Module.Basis (Fin 2) ℤ O := pb.basis.reindex (finCongr pb_dim)

lemma bas_zero : bas 0 = 1 := by
  simp [bas, Module.Basis.reindex_apply, PowerBasis.coe_basis]

lemma bas_one : bas 1 = η := by
  simp [bas, Module.Basis.reindex_apply, PowerBasis.coe_basis, pb_gen]

lemma bas_repr (a : O) : bas.repr a = ![cx a, cy a] := by
  have h : bas.repr a = Finsupp.equivFunOnFinite.symm ![cx a, cy a] := by
    apply bas.repr.symm.injective
    rw [LinearEquiv.symm_apply_apply, Module.Basis.repr_symm_apply,
      Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (by simp)]
    conv_lhs => rw [coord_spec a]
    simp [Fin.sum_univ_two, bas_zero, bas_one, zsmul_eq_mul]
  rw [h]; rfl

lemma norm_eq_nf (a : O) : Algebra.norm ℤ a = nf a := by
  rw [Algebra.norm_eq_matrix_det bas, Matrix.det_fin_two]
  simp only [Algebra.leftMulMatrix_eq_repr_mul, bas_zero, bas_one, mul_one, bas_repr]
  simp [cx_mul, cy_mul, cx_η, cy_η, nf]
  ring

lemma absNorm_span (a : O) : Ideal.absNorm (Ideal.span {a}) = (nf a).natAbs := by
  rw [Ideal.absNorm_span_singleton, norm_eq_nf]

def σf (a : O) : O := ((cx a - cy a : ℤ) : O) + ((-cy a : ℤ) : O) * η

lemma cx_σf (a : O) : cx (σf a) = cx a - cy a := (coord_of _ _ rfl).1

lemma cy_σf (a : O) : cy (σf a) = -cy a := (coord_of _ _ rfl).2

lemma ext_coord {a b : O} (h1 : cx a = cx b) (h2 : cy a = cy b) : a = b := by
  rw [coord_spec a, coord_spec b, h1, h2]

def σ : O →+* O where
  toFun := σf
  map_one' := by
    apply ext_coord <;> simp only [cx_σf, cy_σf, cx_one, cy_one] <;> ring
  map_mul' a b := by
    apply ext_coord <;> simp only [cx_σf, cy_σf, cx_mul, cy_mul] <;> ring
  map_zero' := by
    apply ext_coord <;> simp only [cx_σf, cy_σf, cx_zero, cy_zero] <;> ring
  map_add' a b := by
    apply ext_coord <;> simp only [cx_σf, cy_σf, cx_add, cy_add] <;> ring

lemma cx_σ (a : O) : cx (σ a) = cx a - cy a := cx_σf a

lemma cy_σ (a : O) : cy (σ a) = -cy a := cy_σf a

lemma σ_σ (a : O) : σ (σ a) = a := by
  apply ext_coord <;> simp only [cx_σ, cy_σ] <;> ring

lemma σ_η : σ η = -η - 1 := by
  apply ext_coord
  · rw [cx_σ, cx_η, cy_η, cx_sub, cx_neg, cx_η, show (1 : O) = ((1 : ℤ) : O) by simp, cx_intCast]
    ring
  · rw [cy_σ, cy_η, cy_sub, cy_neg, cy_η, show (1 : O) = ((1 : ℤ) : O) by simp, cy_intCast]
    ring

lemma σ_intCast (n : ℤ) : σ (n : O) = n := map_intCast σ n

lemma mul_σ (a : O) : a * σ a = ((nf a : ℤ) : O) := by
  apply ext_coord
  · rw [cx_mul, cx_σ, cy_σ, cx_intCast, nf]; ring
  · rw [cy_mul, cx_σ, cy_σ, cy_intCast]; ring

lemma nf_σ (a : O) : nf (σ a) = nf a := by
  simp only [nf, cx_σ, cy_σ]; ring

end Selberg.Artin
