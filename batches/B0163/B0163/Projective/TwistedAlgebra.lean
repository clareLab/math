module

public import B0163.Projective.CentralExtension
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.RingTheory.SimpleModule.Basic
public import Mathlib.Data.Matrix.Basis

@[expose] public section

namespace B0163

open Matrix Statements

variable {K : Type*} [Group K] [Fintype K] [DecidableEq K] (β : NormalisedCocycle K)

def regular (n : K) : Matrix K K ℂ :=
  fun x m => if x = n * m then ((β.α n m : ℂˣ) : ℂ) else 0

omit [Fintype K] in
theorem regular_apply_one (n x : K) : regular β n x 1 = if x = n then 1 else 0 := by
  simp only [regular, mul_one, β.one_right, Units.val_one]

omit [Fintype K] in
theorem regular_one : regular β 1 = 1 := by
  ext x m
  simp only [regular, one_mul, β.one_left, Units.val_one, Matrix.one_apply]

theorem regular_mul (n m : K) :
    regular β n * regular β m = ((β.α n m : ℂˣ) : ℂ) • regular β (n * m) := by
  ext x l
  rw [Matrix.mul_apply, Finset.sum_eq_single (m * l)]
  · simp only [regular, Matrix.smul_apply, smul_eq_mul, ite_true]
    by_cases h : x = n * (m * l)
    · rw [ite_eq_left h, ite_eq_left (by rw [h, mul_assoc])]
      have := β.cocycle n m l
      rw [← Units.val_mul, ← Units.val_mul, this, mul_comm]
    · rw [ite_eq_right h, ite_eq_right (by rwa [mul_assoc]), zero_mul, mul_zero]
  · intro y _ hy
    simp only [regular, ite_eq_right hy, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

def twistedSpan : Submodule ℂ (Matrix K K ℂ) := Submodule.span ℂ (Set.range (regular β))

omit [Fintype K] in
theorem regular_mem (n : K) : regular β n ∈ twistedSpan β := Submodule.subset_span ⟨n, rfl⟩

theorem mul_mem_twistedSpan {a b : Matrix K K ℂ} (ha : a ∈ twistedSpan β)
    (hb : b ∈ twistedSpan β) : a * b ∈ twistedSpan β := by
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨n, rfl⟩ := hx
    induction hb using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨m, rfl⟩ := hy
      rw [regular_mul]
      exact Submodule.smul_mem _ _ (regular_mem β _)
    | zero => rw [Matrix.mul_zero]; exact Submodule.zero_mem _
    | add y z _ _ hy hz => rw [Matrix.mul_add]; exact Submodule.add_mem _ hy hz
    | smul c y _ hy => rw [Matrix.mul_smul]; exact Submodule.smul_mem _ c hy
  | zero => rw [Matrix.zero_mul]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [Matrix.add_mul]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [Matrix.smul_mul]; exact Submodule.smul_mem _ c hx

omit [Fintype K] in
theorem one_mem_twistedSpan : (1 : Matrix K K ℂ) ∈ twistedSpan β := by
  rw [← regular_one β]
  exact regular_mem β 1

def twistedAlgebra : Subalgebra ℂ (Matrix K K ℂ) :=
  (twistedSpan β).toSubalgebra (one_mem_twistedSpan β) fun _ _ ha hb => mul_mem_twistedSpan β ha hb

theorem mem_twistedAlgebra {a : Matrix K K ℂ} : a ∈ twistedAlgebra β ↔ a ∈ twistedSpan β :=
  Iff.rfl

instance : FiniteDimensional ℂ (twistedAlgebra β) :=
  FiniteDimensional.finiteDimensional_subalgebra _

theorem eq_sum_of_mem {a : Matrix K K ℂ} (ha : a ∈ twistedSpan β) :
    a = ∑ n, a n 1 • regular β n := by
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨m, rfl⟩ := hx
    simp only [regular_apply_one, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
  | zero => simp
  | add x y _ _ hx hy =>
    conv_lhs => rw [hx, hy]
    simp only [Matrix.add_apply, add_smul, Finset.sum_add_distrib]
  | smul c x _ hx =>
    conv_lhs => rw [hx]
    simp only [Matrix.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def twistedLift (σ : K → Matrix ι ι ℂ) : Matrix K K ℂ →ₗ[ℂ] Matrix ι ι ℂ where
  toFun a := ∑ n, a n 1 • σ n
  map_add' a b := by simp only [Matrix.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c a := by
    simp only [Matrix.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul, RingHom.id_apply]

omit [DecidableEq K] [Fintype ι] [DecidableEq ι] in
theorem twistedLift_apply (σ : K → Matrix ι ι ℂ) (a : Matrix K K ℂ) :
    twistedLift σ a = ∑ n, a n 1 • σ n :=
  rfl

omit [Fintype ι] [DecidableEq ι] in
theorem twistedLift_regular (σ : K → Matrix ι ι ℂ) (m : K) :
    twistedLift σ (regular β m) = σ m := by
  simp only [twistedLift_apply, regular_apply_one, ite_smul, one_smul, zero_smul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

omit [DecidableEq ι] in
theorem twistedLift_mul (σ : K → Matrix ι ι ℂ)
    (hσ : ∀ n m, σ n * σ m = ((β.α n m : ℂˣ) : ℂ) • σ (n * m)) {a b : Matrix K K ℂ}
    (ha : a ∈ twistedSpan β) (hb : b ∈ twistedSpan β) :
    twistedLift σ (a * b) = twistedLift σ a * twistedLift σ b := by
  have e : a * b = ∑ n, ∑ m, (a n 1 * b m 1) • (regular β n * regular β m) := by
    conv_lhs => rw [eq_sum_of_mem β ha, eq_sum_of_mem β hb]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [e, map_sum]
  simp only [map_sum, map_smul, regular_mul, twistedLift_regular, ← hσ]
  rw [twistedLift_apply, twistedLift_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]

def twistedHom (σ : K → Matrix ι ι ℂ)
    (hσ : ∀ n m, σ n * σ m = ((β.α n m : ℂˣ) : ℂ) • σ (n * m)) (h1 : σ 1 = 1) :
    twistedAlgebra β →ₐ[ℂ] Matrix ι ι ℂ where
  toFun a := twistedLift σ a
  map_one' := by
    change twistedLift σ 1 = 1
    rw [← regular_one β, twistedLift_regular, h1]
  map_mul' a b := twistedLift_mul β σ hσ a.2 b.2
  map_zero' := map_zero _
  map_add' a b := map_add _ _ _
  commutes' c := by
    change twistedLift σ (algebraMap ℂ (Matrix K K ℂ) c) = algebraMap ℂ (Matrix ι ι ℂ) c
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, map_smul,
      ← regular_one β, twistedLift_regular, h1]

theorem twistedHom_apply (σ : K → Matrix ι ι ℂ)
    (hσ : ∀ n m, σ n * σ m = ((β.α n m : ℂˣ) : ℂ) • σ (n * m)) (h1 : σ 1 = 1)
    (a : twistedAlgebra β) : twistedHom β σ hσ h1 a = twistedLift σ a :=
  rfl

def regularElement (n : K) : twistedAlgebra β := ⟨regular β n, regular_mem β n⟩

theorem twistedHom_regularElement (σ : K → Matrix ι ι ℂ)
    (hσ : ∀ n m, σ n * σ m = ((β.α n m : ℂˣ) : ℂ) • σ (n * m)) (h1 : σ 1 = 1) (n : K) :
    twistedHom β σ hσ h1 (regularElement β n) = σ n :=
  twistedLift_regular β σ n

theorem eq_sum_regularElement (a : twistedAlgebra β) :
    a = ∑ n, (a : Matrix K K ℂ) n 1 • regularElement β n := by
  apply Subtype.ext
  refine (eq_sum_of_mem β a.2).trans ?_
  have h := map_sum (twistedAlgebra β).val
    (fun n => (a : Matrix K K ℂ) n 1 • regularElement β n) Finset.univ
  simp only [map_smul] at h
  exact h.symm

theorem regularElement_mul (n m : K) :
    regularElement β n * regularElement β m =
      ((β.α n m : ℂˣ) : ℂ) • regularElement β (n * m) :=
  Subtype.ext (regular_mul β n m)

theorem regularElement_one : regularElement β 1 = 1 := Subtype.ext (regular_one β)

def regularInverse (n : K) : twistedAlgebra β :=
  (((β.α n n⁻¹)⁻¹ : ℂˣ) : ℂ) • regularElement β n⁻¹

theorem regularInverse_mul (n : K) : regularInverse β n * regularElement β n = 1 := by
  rw [regularInverse, smul_mul_assoc, regularElement_mul, inv_mul_cancel, regularElement_one,
    smul_smul, NormalisedCocycle.inv_left_eq, ← Units.val_mul, inv_mul_cancel, Units.val_one,
    one_smul]

theorem mul_regularInverse (n : K) : regularElement β n * regularInverse β n = 1 := by
  rw [regularInverse, mul_smul_comm, regularElement_mul, mul_inv_cancel, regularElement_one,
    smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]

theorem regularInverse_mul_eq (n m : K) :
    ((β.α n m : ℂˣ) : ℂ) • regularInverse β n =
      regularElement β m * regularInverse β (n * m) := by
  have h := regularElement_mul β n m
  calc ((β.α n m : ℂˣ) : ℂ) • regularInverse β n
      = regularInverse β n * (((β.α n m : ℂˣ) : ℂ) • regularElement β (n * m)) *
          regularInverse β (n * m) := by
        rw [mul_smul_comm, smul_mul_assoc, mul_assoc, mul_regularInverse, mul_one]
    _ = regularInverse β n * (regularElement β n * regularElement β m) *
          regularInverse β (n * m) := by rw [h]
    _ = regularElement β m * regularInverse β (n * m) := by
        rw [← mul_assoc (regularInverse β n), regularInverse_mul, one_mul]

section Semisimple

variable (I : Submodule (twistedAlgebra β) (twistedAlgebra β))

theorem exists_averaged_projection :
    ∃ q : twistedAlgebra β →ₗ[ℂ] twistedAlgebra β, (∀ x, q x ∈ I) ∧
      (∀ y ∈ I, q y = (Fintype.card K : ℂ) • y) ∧ ∀ a x, q (a * x) = a * q x := by
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl (I.restrictScalars ℂ)
  set p := (I.restrictScalars ℂ).projectionOnto W hW with hp
  let q : twistedAlgebra β →ₗ[ℂ] twistedAlgebra β :=
    { toFun := fun x => ∑ n, regularInverse β n * (p (regularElement β n * x) : _)
      map_add' := fun x y => by
        simp only [mul_add, map_add, Submodule.coe_add, Finset.sum_add_distrib]
      map_smul' := fun c x => by
        simp only [mul_smul_comm, map_smul, Submodule.coe_smul, Finset.smul_sum,
          RingHom.id_apply] }
  have hq : ∀ x, q x = ∑ n, regularInverse β n * (p (regularElement β n * x) : _) :=
    fun _ => rfl
  refine ⟨q, fun x => ?_, fun y hy => ?_, fun a x => ?_⟩
  · rw [hq]
    exact Submodule.sum_mem _ fun n _ => I.smul_mem _ (p _).2
  · rw [hq]
    have : ∀ n, (p (regularElement β n * y) : twistedAlgebra β) = regularElement β n * y :=
      fun n => by
        have h := Submodule.projectionOnto_apply_left hW
          ⟨regularElement β n * y, I.smul_mem _ hy⟩
        exact congrArg Subtype.val h
    simp only [this, ← mul_assoc, regularInverse_mul, one_mul, Finset.sum_const,
      Finset.card_univ]
    exact (Nat.cast_smul_eq_nsmul ℂ _ _).symm
  · have hgen : ∀ m x, q (regularElement β m * x) = regularElement β m * q x := by
      intro m x
      rw [hq, hq, Finset.mul_sum]
      have h1 : ∀ n, regularInverse β n * (p (regularElement β n * (regularElement β m * x)) :
          twistedAlgebra β) = regularElement β m * (regularInverse β (n * m) *
            (p (regularElement β (n * m) * x) : twistedAlgebra β)) := by
        intro n
        rw [← mul_assoc, regularElement_mul, smul_mul_assoc, map_smul, Submodule.coe_smul,
          mul_smul_comm, ← smul_mul_assoc, regularInverse_mul_eq, mul_assoc]
      simp only [h1]
      exact Fintype.sum_equiv (Equiv.mulRight m) _ _ fun _ => rfl
    rw [eq_sum_regularElement β a]
    simp only [Finset.sum_mul, map_sum, smul_mul_assoc, map_smul, hgen]

theorem exists_isCompl_twistedAlgebra :
    ∃ J : Submodule (twistedAlgebra β) (twistedAlgebra β), IsCompl I J := by
  obtain ⟨q, hqI, hqid, hqmul⟩ := exists_averaged_projection β I
  have hc : (Fintype.card K : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  let f : twistedAlgebra β →ₗ[twistedAlgebra β] I :=
    { toFun := fun x => ⟨((Fintype.card K : ℂ)⁻¹) • q x, I.smul_of_tower_mem _ (hqI x)⟩
      map_add' := fun x y => Subtype.ext (by simp only [map_add, smul_add, Submodule.coe_add])
      map_smul' := fun a x => Subtype.ext (by
        simp only [smul_eq_mul, hqmul, RingHom.id_apply, Submodule.coe_smul, mul_smul_comm]) }
  refine ⟨LinearMap.ker f, LinearMap.isCompl_of_proj fun y => Subtype.ext ?_⟩
  change ((Fintype.card K : ℂ)⁻¹) • q y = y
  rw [hqid y y.2, smul_smul, inv_mul_cancel₀ hc, one_smul]

end Semisimple

instance isSemisimpleRing_twistedAlgebra : IsSemisimpleRing (twistedAlgebra β) := by
  have : ComplementedLattice (Submodule (twistedAlgebra β) (twistedAlgebra β)) :=
    ⟨fun I => exists_isCompl_twistedAlgebra β I⟩
  exact ⟨⟩

end B0163
