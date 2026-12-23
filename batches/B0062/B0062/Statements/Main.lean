module

public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.Group.MinimalAxioms
public import Mathlib.Algebra.MonoidAlgebra.Defs
public import Mathlib.Algebra.Ring.Subring.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Data.Int.Cast.Lemmas
public import Mathlib.Data.Matrix.Basis
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.ZMod.Defs
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum.Basic

@[expose] public section

namespace B0062.Statements

open Matrix

noncomputable section

universe u

def dyadic : Subring ℚ := Subring.closure {(2 : ℚ)⁻¹}

abbrev D : Type := dyadic

def half : D := ⟨2⁻¹, Subring.subset_closure (Set.mem_singleton _)⟩

theorem half_mul_two : half * 2 = 1 :=
  Subtype.ext (by
    show (2 : ℚ)⁻¹ * ((2 : ℕ) : ℚ) = 1
    norm_num)

theorem two_mul_half : 2 * half = 1 := by
  rw [mul_comm, half_mul_two]

def e₀ : Fin 3 → D := Pi.single 0 1

abbrev Z : Type := (Fin 3 → D) ⧸ AddSubgroup.zmultiples e₀

@[ext]
structure Heis where
  v : Fin 3 → D
  t : D
  z : Z

instance : Mul Heis :=
  ⟨fun a b => ⟨a.v + b.v, a.t + b.t, a.z + b.z + ((b.t • a.v : Fin 3 → D) : Z)⟩⟩

instance : One Heis := ⟨⟨0, 0, 0⟩⟩

instance : Inv Heis := ⟨fun a => ⟨-a.v, -a.t, -a.z + ((a.t • a.v : Fin 3 → D) : Z)⟩⟩

instance : Group Heis :=
  Group.ofLeftAxioms
    (fun a b c => by
      apply Heis.ext
      · show a.v + b.v + c.v = a.v + (b.v + c.v)
        exact add_assoc _ _ _
      · show a.t + b.t + c.t = a.t + (b.t + c.t)
        exact add_assoc _ _ _
      · show a.z + b.z + ((b.t • a.v : Fin 3 → D) : Z) + c.z +
            ((c.t • (a.v + b.v) : Fin 3 → D) : Z) =
          a.z + (b.z + c.z + ((c.t • b.v : Fin 3 → D) : Z)) +
            (((b.t + c.t) • a.v : Fin 3 → D) : Z)
        simp only [smul_add, add_smul, QuotientAddGroup.mk_add]
        abel)
    (fun a => by
      apply Heis.ext
      · show 0 + a.v = a.v
        exact zero_add _
      · show 0 + a.t = a.t
        exact zero_add _
      · show 0 + a.z + ((a.t • (0 : Fin 3 → D) : Fin 3 → D) : Z) = a.z
        simp)
    (fun a => by
      apply Heis.ext
      · show -a.v + a.v = 0
        exact neg_add_cancel _
      · show -a.t + a.t = 0
        exact neg_add_cancel _
      · show -a.z + ((a.t • a.v : Fin 3 → D) : Z) + a.z + ((a.t • -a.v : Fin 3 → D) : Z) = 0
        simp only [smul_neg, QuotientAddGroup.mk_neg]
        abel)

def dilation : MulAut Heis where
  toFun x := ⟨(2 : D) • x.v, half * x.t, x.z⟩
  invFun x := ⟨half • x.v, 2 * x.t, x.z⟩
  left_inv x := by
    apply Heis.ext
    · show half • (2 : D) • x.v = x.v
      rw [smul_smul, half_mul_two, one_smul]
    · show 2 * (half * x.t) = x.t
      rw [← mul_assoc, two_mul_half, one_mul]
    · rfl
  right_inv x := by
    apply Heis.ext
    · show (2 : D) • half • x.v = x.v
      rw [smul_smul, two_mul_half, one_smul]
    · show half * (2 * x.t) = x.t
      rw [← mul_assoc, half_mul_two, one_mul]
    · rfl
  map_mul' x y := by
    apply Heis.ext
    · show (2 : D) • (x.v + y.v) = (2 : D) • x.v + (2 : D) • y.v
      exact smul_add _ _ _
    · show half * (x.t + y.t) = half * x.t + half * y.t
      exact mul_add _ _ _
    · show x.z + y.z + ((y.t • x.v : Fin 3 → D) : Z) =
        x.z + y.z + (((half * y.t) • (2 : D) • x.v : Fin 3 → D) : Z)
      rw [smul_smul, mul_comm half y.t, mul_assoc, half_mul_two, mul_one]

abbrev U : Type := Heis ⋊[zpowersHom (MulAut Heis) dilation] Multiplicative ℤ

def zmap (A : Matrix (Fin 3) (Fin 3) D) (hA : A *ᵥ e₀ = e₀) : Z →+ Z :=
  QuotientAddGroup.map _ _ (Matrix.mulVecLin A).toAddMonoidHom
    (AddSubgroup.zmultiples_le.mpr (by
      rw [AddSubgroup.mem_comap]
      show A *ᵥ e₀ ∈ AddSubgroup.zmultiples e₀
      rw [hA]
      exact AddSubgroup.mem_zmultiples e₀))

theorem zmap_mk (A : Matrix (Fin 3) (Fin 3) D) (hA : A *ᵥ e₀ = e₀) (w : Fin 3 → D) :
    zmap A hA (w : Z) = ((A *ᵥ w : Fin 3 → D) : Z) :=
  rfl

def heisAut (A B : Matrix (Fin 3) (Fin 3) D) (hBA : B * A = 1) (hAB : A * B = 1)
    (hA : A *ᵥ e₀ = e₀) (hB : B *ᵥ e₀ = e₀) : MulAut Heis where
  toFun x := ⟨A *ᵥ x.v, x.t, zmap A hA x.z⟩
  invFun x := ⟨B *ᵥ x.v, x.t, zmap B hB x.z⟩
  left_inv x := by
    obtain ⟨v, t, z⟩ := x
    obtain ⟨w, rfl⟩ := QuotientAddGroup.mk_surjective z
    apply Heis.ext
    · show B *ᵥ A *ᵥ v = v
      rw [Matrix.mulVec_mulVec, hBA, Matrix.one_mulVec]
    · rfl
    · show zmap B hB (zmap A hA (w : Z)) = (w : Z)
      rw [zmap_mk, zmap_mk, Matrix.mulVec_mulVec, hBA, Matrix.one_mulVec]
  right_inv x := by
    obtain ⟨v, t, z⟩ := x
    obtain ⟨w, rfl⟩ := QuotientAddGroup.mk_surjective z
    apply Heis.ext
    · show A *ᵥ B *ᵥ v = v
      rw [Matrix.mulVec_mulVec, hAB, Matrix.one_mulVec]
    · rfl
    · show zmap A hA (zmap B hB (w : Z)) = (w : Z)
      rw [zmap_mk, zmap_mk, Matrix.mulVec_mulVec, hAB, Matrix.one_mulVec]
  map_mul' x y := by
    apply Heis.ext
    · show A *ᵥ (x.v + y.v) = A *ᵥ x.v + A *ᵥ y.v
      exact Matrix.mulVec_add _ _ _
    · rfl
    · show zmap A hA (x.z + y.z + ((y.t • x.v : Fin 3 → D) : Z)) =
        zmap A hA x.z + zmap A hA y.z + ((y.t • (A *ᵥ x.v) : Fin 3 → D) : Z)
      rw [map_add, map_add, zmap_mk, Matrix.mulVec_smul]

def mA : Fin 4 → Matrix (Fin 3) (Fin 3) D :=
  ![!![1, 0, 0; 0, 1, 0; 0, -1, 1], !![1, 0, 0; 0, 1, -1; 0, 0, 1],
    !![1, 0, 0; 0, half, 0; 0, 0, 2], !![1, half, 0; 0, 1, 0; 0, 0, 1]]

def mB : Fin 4 → Matrix (Fin 3) (Fin 3) D :=
  ![!![1, 0, 0; 0, 1, 0; 0, 1, 1], !![1, 0, 0; 0, 1, 1; 0, 0, 1],
    !![1, 0, 0; 0, 2, 0; 0, 0, half], !![1, -half, 0; 0, 1, 0; 0, 0, 1]]

theorem mB_mul_mA (i : Fin 4) : mB i * mA i = 1 := by
  fin_cases i <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    simp [mA, mB, Matrix.mul_apply, Fin.sum_univ_three, half_mul_two, two_mul_half]

theorem mA_mul_mB (i : Fin 4) : mA i * mB i = 1 := by
  fin_cases i <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    simp [mA, mB, Matrix.mul_apply, Fin.sum_univ_three, half_mul_two, two_mul_half]

theorem mA_e₀ (i : Fin 4) : mA i *ᵥ e₀ = e₀ := by
  fin_cases i <;> ext a <;> fin_cases a <;>
    simp [mA, e₀, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

theorem mB_e₀ (i : Fin 4) : mB i *ᵥ e₀ = e₀ := by
  fin_cases i <;> ext a <;> fin_cases a <;>
    simp [mB, e₀, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

def act (i : Fin 4) : MulAut Heis :=
  heisAut (mA i) (mB i) (mB_mul_mA i) (mA_mul_mB i) (mA_e₀ i) (mB_e₀ i)

def actU (i : Fin 4) : MulAut U :=
  SemidirectProduct.congr (act i) (MulEquiv.refl _) (fun n => by
    have hc : Commute dilation (act i) := by
      show dilation * act i = act i * dilation
      refine MulEquiv.ext fun x => Heis.ext ?_ rfl rfl
      show (2 : D) • (mA i *ᵥ x.v) = mA i *ᵥ ((2 : D) • x.v)
      rw [Matrix.mulVec_smul]
    refine MulEquiv.ext fun x => ?_
    show act i ((dilation ^ n.toAdd) x) = (dilation ^ n.toAdd) (act i x)
    exact congrArg (fun f : MulAut Heis => f x) (hc.zpow_left n.toAdd).eq.symm)

abbrev V : Type := U ⋊[FreeGroup.lift actU] FreeGroup (Fin 4)

def EL (n : ℕ) (R : Type*) [Ring R] : Subgroup (GL (Fin n) R) :=
  Subgroup.closure {g | ∃ (i j : Fin n) (r : R), i ≠ j ∧
    (g : Matrix (Fin n) (Fin n) R) = 1 + Matrix.single i j r}

def IsSofic (G : Type*) [Group G] : Prop :=
  ∀ (F : Finset G) (ε : ℝ), 0 < ε → ∃ (m : ℕ) (σ : G → Equiv.Perm (Fin m)), 0 < m ∧ σ 1 = 1 ∧
    (∀ g ∈ F, ∀ h ∈ F,
      ((Finset.univ.filter fun x => σ (g * h) x ≠ σ g (σ h x)).card : ℝ) ≤ ε * m) ∧
    ∀ g ∈ F, g ≠ 1 → ((Finset.univ.filter fun x => σ g x = x).card : ℝ) ≤ ε * m

def IsLinearSofic (k : Type*) [Field k] (G : Type*) [Group G] : Prop :=
  ∃ c : G → ℝ, (∀ g, g ≠ 1 → 0 < c g) ∧
    ∀ (F : Finset G) (ε : ℝ), 0 < ε → ∃ (n : ℕ) (θ : G → GL (Fin n) k), 0 < n ∧ θ 1 = 1 ∧
      (∀ g ∈ F, ∀ h ∈ F, (((θ (g * h) : Matrix (Fin n) (Fin n) k) -
        (θ g : Matrix (Fin n) (Fin n) k) * (θ h : Matrix (Fin n) (Fin n) k)).rank : ℝ) ≤ ε * n) ∧
      ∀ g ∈ F, g ≠ 1 → c g * n ≤ (((θ g : Matrix (Fin n) (Fin n) k) - 1).rank : ℝ)

def HasPropertyT (G : Type*) [Group G] : Prop :=
  ∃ (Q : Finset G) (κ : ℝ), 0 < κ ∧
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (π : G →* (H ≃ₗᵢ[ℂ] H)) (ξ : H), ‖ξ‖ = 1 → (∀ q ∈ Q, ‖π q ξ - ξ‖ < κ) →
        ∃ η : H, η ≠ 0 ∧ ∀ g, π g η = η

/-- R0131 Linear sofic groups need not be sofic: let D = ℤ[1/2], e_0, e_1, e_2 the standard basis of
  D³ and H the group of triples (v, t, z) with v in D³, t in D and z in D³/ℤe_0, with product
  (v, t, z)(v′, t′, z′) = (v + v′, t + t′, z + z′ + [t′v]), [w] being the class of w; let U = H ⋊ ℤ,
  the generator of ℤ acting by (v, t, z) ↦ (2v, t/2, z), and V = U ⋊ F_4, the i-th free generator
  fixing ℤ and acting on H by (v, t, z) ↦ (A_i v, t, A_i z), where A_1, …, A_4 are the matrices that
  fix e_0 and send (e_1, e_2) to (e_1 − e_2, e_2), (e_1, e_2 − e_1), (e_1/2, 2e_2) and
  (e_1 + e_0/2, e_2); then V is finitely generated and sofic, and EL_4(ℤ[V]) is finitely generated,
  has property (T), is linear sofic over every field of characteristic zero and is not sofic -/
def LinearSoficNotSofic : Prop :=
  Group.FG V ∧ IsSofic V ∧ Group.FG (EL 4 (MonoidAlgebra ℤ V)) ∧
    HasPropertyT (EL 4 (MonoidAlgebra ℤ V)) ∧
    (∀ (k : Type u) [Field k] [CharZero k], IsLinearSofic k (EL 4 (MonoidAlgebra ℤ V))) ∧
    ¬ IsSofic (EL 4 (MonoidAlgebra ℤ V))

/-- R0132 Groups linear sofic over a finite field need not be sofic: for every prime ℓ, with V as in
  R0131, EL_4(F_ℓ[V]) is finitely generated, has property (T), is linear sofic over every field of
  characteristic ℓ and is not sofic -/
def LinearSoficNotSoficFiniteField : Prop :=
  ∀ ℓ : ℕ, ℓ.Prime →
    Group.FG (EL 4 (MonoidAlgebra (ZMod ℓ) V)) ∧ HasPropertyT (EL 4 (MonoidAlgebra (ZMod ℓ) V)) ∧
      (∀ (k : Type u) [Field k] [CharP k ℓ], IsLinearSofic k (EL 4 (MonoidAlgebra (ZMod ℓ) V))) ∧
      ¬ IsSofic (EL 4 (MonoidAlgebra (ZMod ℓ) V))

end

end B0062.Statements
