module

public import B0163.Projective.Conjugate
public import B0163.Projective.TwistedAlgebra

@[expose] public section

namespace B0163

open Matrix Statements

variable {G : Type*} [Group G] (α : NormalisedCocycle G)

theorem CentralExtension.central_mul_scalar (z : ℂˣ) (x : CentralExtension α) :
    (CentralExtension.central α z * x).scalar = z * x.scalar := by
  rw [CentralExtension.mul_scalar]
  change z * x.scalar * α.α 1 x.element = z * x.scalar
  rw [α.one_left, mul_one]

theorem conjugateScalar_one_left (n : G) : conjugateScalar α 1 n = 1 := by
  change ((1 : CentralExtension α) * ⟨1, n⟩ * (1 : CentralExtension α)⁻¹).scalar = 1
  rw [one_mul, inv_one, mul_one]

theorem conjugateScalar_one_right (g : G) : conjugateScalar α g 1 = 1 := by
  change ((⟨1, g⟩ : CentralExtension α) * 1 * (⟨1, g⟩ : CentralExtension α)⁻¹).scalar = 1
  rw [mul_one, mul_inv_cancel]
  rfl

theorem conj_central_mul (z : ℂˣ) (y w : CentralExtension α) :
    (CentralExtension.central α z * y) * w * (CentralExtension.central α z * y)⁻¹ =
      y * w * y⁻¹ := by
  have h : (CentralExtension.central α z * y) * w * (CentralExtension.central α z * y)⁻¹ =
      CentralExtension.central α z * (y * w * y⁻¹) * (CentralExtension.central α z)⁻¹ := by
    group
  rw [h, CentralExtension.central_mul_comm, mul_inv_cancel_right]

theorem conjugateScalar_mul_left (g l n : G) :
    conjugateScalar α (g * l) n = conjugateScalar α g (l * n * l⁻¹) * conjugateScalar α l n := by
  have h1 : (⟨1, g * l⟩ : CentralExtension α) =
      CentralExtension.central α (α.α g l)⁻¹ * ((⟨1, g⟩ : CentralExtension α) * ⟨1, l⟩) := by
    refine CentralExtension.ext ?_ ?_
    · rw [CentralExtension.central_mul_scalar, CentralExtension.mul_scalar]
      change (1 : ℂˣ) = (α.α g l)⁻¹ * (1 * 1 * α.α g l)
      rw [one_mul, one_mul, inv_mul_cancel]
    · change g * l = 1 * (g * l)
      rw [one_mul]
  have hc : ∀ (z : ℂˣ) (y w : CentralExtension α),
      y * (CentralExtension.central α z * w) * y⁻¹ =
        CentralExtension.central α z * (y * w * y⁻¹) := by
    intro z y w
    rw [← mul_assoc y, ← CentralExtension.central_mul_comm]
    simp only [mul_assoc]
  have hp : ∀ y₁ y₂ w : CentralExtension α,
      y₁ * y₂ * w * (y₁ * y₂)⁻¹ = y₁ * (y₂ * w * y₂⁻¹) * y₁⁻¹ := by
    intro y₁ y₂ w
    group
  have hm : ∀ (c : ℂˣ) (x : G),
      (⟨c, x⟩ : CentralExtension α) = CentralExtension.central α c * ⟨1, x⟩ :=
    fun c x => CentralExtension.eq_central_mul α _
  have key : (⟨1, g * l⟩ : CentralExtension α) * ⟨1, n⟩ * (⟨1, g * l⟩ : CentralExtension α)⁻¹ =
      CentralExtension.central α (conjugateScalar α l n) *
        ⟨conjugateScalar α g (l * n * l⁻¹), g * (l * n * l⁻¹) * g⁻¹⟩ := by
    rw [h1, conj_central_mul, hp, conjugate_eq, hm (conjugateScalar α l n) (l * n * l⁻¹), hc,
      conjugate_eq]
  change ((⟨1, g * l⟩ : CentralExtension α) * ⟨1, n⟩ *
    (⟨1, g * l⟩ : CentralExtension α)⁻¹).scalar = _
  rw [key, CentralExtension.central_mul_scalar, mul_comm]

variable {N : Subgroup G} [N.Normal]

def conjElement (g : G) (n : N) : N := ⟨g * n * g⁻¹, ‹N.Normal›.conj_mem n n.2 g⟩

theorem conjElement_val (g : G) (n : N) : (conjElement g n : G) = g * n * g⁻¹ :=
  rfl

theorem conjElement_mul (g : G) (n m : N) :
    conjElement g n * conjElement g m = conjElement g (n * m) := by
  apply Subtype.ext
  change g * n * g⁻¹ * (g * m * g⁻¹) = g * (n * m) * g⁻¹
  group

theorem conjElement_one_right (g : G) : conjElement g (1 : N) = 1 := by
  apply Subtype.ext
  change g * 1 * g⁻¹ = 1
  group

theorem conjElement_one_left (n : N) : conjElement (1 : G) n = n := by
  apply Subtype.ext
  change 1 * n * 1⁻¹ = (n : G)
  group

theorem conjElement_mul_left (g l : G) (n : N) :
    conjElement (g * l) n = conjElement g (conjElement l n) := by
  apply Subtype.ext
  change g * l * n * (g * l)⁻¹ = g * (l * n * l⁻¹) * g⁻¹
  group

theorem conjElement_of_mem (n m : N) : conjElement (n : G) m = n * m * n⁻¹ :=
  Subtype.ext rfl

variable [Fintype N] [DecidableEq N]

noncomputable def conjugationFamily (g : G) (n : N) : Matrix N N ℂ :=
  ((conjugateScalar α g n : ℂˣ) : ℂ) • regular (α.restrict N) (conjElement g n)

theorem conjugationFamily_mul (g : G) (n m : N) :
    conjugationFamily α g n * conjugationFamily α g m =
      (((α.restrict N).α n m : ℂˣ) : ℂ) • conjugationFamily α g (n * m) := by
  unfold conjugationFamily
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, regular_mul, smul_smul, smul_smul,
    conjElement_mul]
  congr 1
  have h := conjugateScalar_mul α g n m
  change ((conjugateScalar α g n : ℂˣ) : ℂ) * (conjugateScalar α g m : ℂˣ) *
      (α.α (g * n * g⁻¹) (g * m * g⁻¹) : ℂˣ) = (α.α n m : ℂˣ) * (conjugateScalar α g (n * m) : ℂˣ)
  rw [← Units.val_mul, ← Units.val_mul, ← Units.val_mul, h]

omit [Fintype ↥N] in
theorem conjugationFamily_one (g : G) : conjugationFamily α g (1 : N) = 1 := by
  unfold conjugationFamily
  rw [conjElement_one_right, regular_one]
  change ((conjugateScalar α g 1 : ℂˣ) : ℂ) • (1 : Matrix N N ℂ) = 1
  rw [conjugateScalar_one_right, Units.val_one, one_smul]

theorem conjugationFamily_mem (g : G) (a : twistedAlgebra (α.restrict N)) :
    twistedHom (α.restrict N) (conjugationFamily α g) (conjugationFamily_mul α g)
      (conjugationFamily_one α g) a ∈ twistedAlgebra (α.restrict N) := by
  rw [twistedHom_apply, twistedLift_apply]
  refine Subalgebra.sum_mem _ fun n _ => Subalgebra.smul_mem _ ?_ _
  exact Subalgebra.smul_mem (twistedAlgebra (α.restrict N)) (regular_mem (α.restrict N) _) _

noncomputable def twistedConjugation (g : G) :
    twistedAlgebra (α.restrict N) →ₐ[ℂ] twistedAlgebra (α.restrict N) :=
  (twistedHom (α.restrict N) (conjugationFamily α g) (conjugationFamily_mul α g)
    (conjugationFamily_one α g)).codRestrict _ (conjugationFamily_mem α g)

theorem twistedConjugation_regularElement (g : G) (n : N) :
    twistedConjugation α g (regularElement (α.restrict N) n) =
      ((conjugateScalar α g n : ℂˣ) : ℂ) • regularElement (α.restrict N) (conjElement g n) :=
  Subtype.ext (twistedHom_regularElement (α.restrict N) (conjugationFamily α g)
    (conjugationFamily_mul α g) (conjugationFamily_one α g) n)

omit [N.Normal] in
theorem twistedAlgebra_linearMap_ext {A : Type*} [AddCommGroup A] [Module ℂ A]
    (f f' : twistedAlgebra (α.restrict N) →ₗ[ℂ] A)
    (h : ∀ n, f (regularElement (α.restrict N) n) = f' (regularElement (α.restrict N) n)) :
    f = f' := by
  refine LinearMap.ext fun a => ?_
  rw [eq_sum_regularElement (α.restrict N) a, map_sum, map_sum]
  simp only [map_smul, h]

theorem twistedConjugation_mul (g l : G) :
    twistedConjugation α (g * l) =
      (twistedConjugation α g).comp (twistedConjugation (N := N) α l) := by
  apply AlgHom.toLinearMap_injective
  refine twistedAlgebra_linearMap_ext α _ _ fun n => ?_
  change twistedConjugation α (g * l) (regularElement _ n) =
    twistedConjugation α g (twistedConjugation α l (regularElement _ n))
  rw [twistedConjugation_regularElement, twistedConjugation_regularElement, map_smul,
    twistedConjugation_regularElement, smul_smul, conjugateScalar_mul_left, Units.val_mul,
    mul_comm, conjElement_mul_left]
  rfl

theorem twistedConjugation_one : twistedConjugation (N := N) α (1 : G) = AlgHom.id ℂ _ := by
  apply AlgHom.toLinearMap_injective
  refine twistedAlgebra_linearMap_ext α _ _ fun n => ?_
  change twistedConjugation α 1 (regularElement _ n) = regularElement _ n
  rw [twistedConjugation_regularElement, conjugateScalar_one_left, Units.val_one, one_smul,
    conjElement_one_left]

noncomputable def twistedConjugationEquiv (g : G) :
    twistedAlgebra (α.restrict N) ≃ₐ[ℂ] twistedAlgebra (α.restrict N) :=
  AlgEquiv.ofAlgHom (twistedConjugation α g) (twistedConjugation α g⁻¹)
    (by rw [← twistedConjugation_mul, mul_inv_cancel, twistedConjugation_one])
    (by rw [← twistedConjugation_mul, inv_mul_cancel, twistedConjugation_one])

theorem twistedConjugationEquiv_apply (g : G) (a : twistedAlgebra (α.restrict N)) :
    twistedConjugationEquiv α g a = twistedConjugation α g a :=
  rfl

theorem regularElement_conj (n m : N) :
    regularElement (α.restrict N) n * regularElement (α.restrict N) m *
      regularInverse (α.restrict N) n =
      ((conjugateScalar α n m : ℂˣ) : ℂ) •
        regularElement (α.restrict N) (conjElement (n : G) m) := by
  have h1 : regularElement (α.restrict N) n * regularElement (α.restrict N) m =
      ((conjugateScalar α n m : ℂˣ) : ℂ) • (regularElement (α.restrict N) (n * m * n⁻¹) *
        regularElement (α.restrict N) n) := by
    rw [regularElement_mul, regularElement_mul, smul_smul, inv_mul_cancel_right]
    congr 1
    have h := conjugateScalar_mul_cocycle α n m
    rw [← Units.val_mul]
    exact congrArg Units.val h.symm
  rw [h1, conjElement_of_mem, smul_mul_assoc, mul_assoc, mul_regularInverse, mul_one]

theorem twistedConjugation_of_mem (n : N) (a : twistedAlgebra (α.restrict N)) :
    twistedConjugation α n a =
      regularElement (α.restrict N) n * a * regularInverse (α.restrict N) n := by
  let f : twistedAlgebra (α.restrict N) →ₗ[ℂ] twistedAlgebra (α.restrict N) :=
    (LinearMap.mulRight ℂ (regularInverse (α.restrict N) n)).comp
      (LinearMap.mulLeft ℂ (regularElement (α.restrict N) n))
  have := twistedAlgebra_linearMap_ext α (twistedConjugation α n).toLinearMap f (fun m => by
    change twistedConjugation α n (regularElement (α.restrict N) m) =
      regularElement (α.restrict N) n * regularElement (α.restrict N) m *
        regularInverse (α.restrict N) n
    rw [twistedConjugation_regularElement, regularElement_conj])
  exact LinearMap.congr_fun this a

omit [N.Normal] in
theorem twistedAlgebra_mul_comm (h : ∀ n m : N, n * m = m * n ∧ α.α n m = α.α m n)
    (a b : twistedAlgebra (α.restrict N)) : a * b = b * a := by
  have hr : ∀ n m : N, regularElement (α.restrict N) n * regularElement (α.restrict N) m =
      regularElement (α.restrict N) m * regularElement (α.restrict N) n := by
    intro n m
    rw [regularElement_mul, regularElement_mul, (h n m).1]
    congr 2
    exact (h n m).2
  rw [eq_sum_regularElement (α.restrict N) a, eq_sum_regularElement (α.restrict N) b]
  simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [hr, mul_comm]

end B0163
