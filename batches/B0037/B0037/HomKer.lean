module

public import B0037.RankBounds

@[expose] public section

namespace B0037

open Module Statements

noncomputable section

universe u v w w₂

variable {K : Type u} {R : Type v} [Field K] [Ring R] [Algebra K R]

section Consts

variable {ιR : Type*} (bR : Basis ιR K R)
variable {A : Type w} [AddCommGroup A] [Module R A] [Module K A] [IsScalarTower K R A]
variable {ιA : Type*} [Fintype ιA] [DecidableEq ιA]
variable {Y : Type w₂} [AddCommGroup Y] [Module R Y] [Module K Y] [IsScalarTower K R Y]

def structConsts (e : Basis ιA K A) : ιR → Matrix ιA ιA K :=
  fun s k l => e.repr (bR s • e k) l

def homMat (C : ιR → Matrix ιA ιA K) : Matrix (ιR × ιA) ιA R :=
  fun sk l => (if sk.2 = l then bR sk.1 else 0) - algebraMap K R (C sk.1 sk.2 l)

theorem matAct_homMat_apply (C : ιR → Matrix ιA ιA K) (y : ιA → Y) (s : ιR) (k : ιA) :
    matAct (K := K) Y (homMat bR C) y (s, k) = bR s • y k - ∑ l, C s k l • y l := by
  simp only [matAct_apply, homMat, sub_smul, Finset.sum_sub_distrib, ite_smul, zero_smul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, algebraMap_smul]

variable (Y) in
def evalBasis (e : Basis ιA K A) : (A →ₗ[R] Y) →ₗ[K] (ιA → Y) where
  toFun f l := f (e l)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [IsScalarTower K R A] [Fintype ιA] [DecidableEq ιA] in
theorem evalBasis_apply (e : Basis ιA K A) (f : A →ₗ[R] Y) (l : ιA) :
    evalBasis Y e f l = f (e l) :=
  rfl

omit [Fintype ιA] [DecidableEq ιA] in
theorem evalBasis_injective (e : Basis ιA K A) : Function.Injective (evalBasis (R := R) Y e) := by
  intro f g h
  have : f.restrictScalars K = g.restrictScalars K :=
    e.ext fun l => congrFun h l
  exact LinearMap.ext fun x => LinearMap.congr_fun this x

omit [DecidableEq ιA] in
theorem hom_apply_eq_sum (e : Basis ιA K A) (f : A →ₗ[R] Y) (x : A) :
    f x = ∑ l, e.repr x l • f (e l) := by
  conv_lhs => rw [← e.sum_repr x]
  rw [map_sum]
  simp only [LinearMap.map_smul_of_tower]

theorem evalBasis_mem_ker (e : Basis ιA K A) (f : A →ₗ[R] Y) :
    evalBasis Y e f ∈ LinearMap.ker (matAct (K := K) Y (homMat bR (structConsts bR e))) := by
  rw [LinearMap.mem_ker]
  funext sk
  obtain ⟨s, k⟩ := sk
  rw [matAct_homMat_apply, Pi.zero_apply]
  simp only [evalBasis_apply, structConsts]
  rw [← hom_apply_eq_sum e f, map_smul, sub_self]

theorem exists_hom_of_mem_ker (e : Basis ιA K A) (y : ιA → Y)
    (hy : y ∈ LinearMap.ker (matAct (K := K) Y (homMat bR (structConsts bR e)))) :
    ∃ f : A →ₗ[R] Y, evalBasis Y e f = y := by
  rw [LinearMap.mem_ker] at hy
  let g : A →ₗ[K] Y := e.constr K y
  have hg : ∀ l, g (e l) = y l := fun l => e.constr_basis K y l
  have h1 : ∀ s k, g (bR s • e k) = bR s • g (e k) := by
    intro s k
    have h := congrFun hy (s, k)
    rw [matAct_homMat_apply, Pi.zero_apply] at h
    rw [hg k, sub_eq_zero.mp h]
    conv_lhs => rw [← e.sum_repr (bR s • e k)]
    rw [map_sum]
    simp only [map_smul, hg, structConsts]
  have h2 : ∀ s x, g (bR s • x) = bR s • g x := by
    intro s
    have : g ∘ₗ DistribSMul.toLinearMap K A (bR s) = DistribSMul.toLinearMap K Y (bR s) ∘ₗ g :=
      e.ext fun k => by simp [h1]
    intro x
    exact LinearMap.congr_fun this x
  have h3 : ∀ (r : R) x, g (r • x) = r • g x := by
    intro r x
    have : g ∘ₗ (LinearMap.id : R →ₗ[K] R).smulRight x =
        (LinearMap.id : R →ₗ[K] R).smulRight (g x) :=
      bR.ext fun s => by simp [h2]
    exact LinearMap.congr_fun this r
  refine ⟨{ toFun := g, map_add' := g.map_add, map_smul' := h3 }, ?_⟩
  funext l
  exact hg l

theorem range_evalBasis (e : Basis ιA K A) :
    LinearMap.range (evalBasis (R := R) Y e) =
      LinearMap.ker (matAct (K := K) Y (homMat bR (structConsts bR e))) := by
  ext y
  constructor
  · rintro ⟨f, rfl⟩
    exact evalBasis_mem_ker bR e f
  · intro hy
    obtain ⟨f, rfl⟩ := exists_hom_of_mem_ker bR e y hy
    exact LinearMap.mem_range_self _ f

theorem finrank_hom_add_rankOn [FiniteDimensional K Y] (e : Basis ιA K A) :
    finrank K (A →ₗ[R] Y) + rankOn K Y (homMat bR (structConsts bR e)) =
      Fintype.card ιA * finrank K Y := by
  have h1 : finrank K (A →ₗ[R] Y) =
      finrank K (LinearMap.ker (matAct (K := K) Y (homMat bR (structConsts bR e)))) := by
    rw [← range_evalBasis bR e, LinearMap.finrank_range_of_inj (evalBasis_injective e)]
  have h2 := LinearMap.finrank_range_add_finrank_ker
    (matAct (K := K) Y (homMat bR (structConsts bR e)))
  rw [Module.finrank_pi_fintype] at h2
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at h2
  unfold rankOn
  omega

variable (R) in
def coordRow (e : Basis ιA K A) (x : A) : Matrix (Fin 1) ιA R :=
  fun _ l => algebraMap K R (e.repr x l)

variable (K R Y) in
def evalAt (x : A) : (A →ₗ[R] Y) →ₗ[K] Y where
  toFun f := f x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Module K A] [IsScalarTower K R A] in
theorem evalAt_apply (x : A) (f : A →ₗ[R] Y) : evalAt K R Y x f = f x :=
  rfl

omit [DecidableEq ιA] in
theorem matAct_coordRow_evalBasis (e : Basis ιA K A) (x : A) (f : A →ₗ[R] Y) (i : Fin 1) :
    matAct (K := K) Y (coordRow R e x) (evalBasis Y e f) i = f x := by
  rw [matAct_apply, hom_apply_eq_sum e f x]
  simp only [coordRow, algebraMap_smul, evalBasis_apply]

variable (K) in
def constOne (Y : Type w₂) [AddCommGroup Y] [Module K Y] : Y ≃ₗ[K] (Fin 1 → Y) where
  toFun y _ := y
  invFun z := z 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv z := funext fun i => by rw [Fin.fin_one_eq_zero i]

theorem finrank_range_evalAt [FiniteDimensional K Y] (e : Basis ιA K A) (x : A) :
    finrank K (LinearMap.range (evalAt K R Y x)) + rankOn K Y (homMat bR (structConsts bR e)) =
      rankOn K Y (Matrix.fromRows (homMat bR (structConsts bR e)) (coordRow R e x)) := by
  have hmap : (LinearMap.ker (matAct (K := K) Y (homMat bR (structConsts bR e)))).map
      (matAct (K := K) Y (coordRow R e x)) =
      (LinearMap.range (evalAt K R Y x)).map (constOne K Y : Y →ₗ[K] (Fin 1 → Y)) := by
    ext z
    simp only [Submodule.mem_map, LinearMap.mem_range]
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨f, rfl⟩ := exists_hom_of_mem_ker bR e y hy
      refine ⟨f x, ⟨f, rfl⟩, ?_⟩
      funext i
      rw [matAct_coordRow_evalBasis]
      rfl
    · rintro ⟨_, ⟨f, rfl⟩, rfl⟩
      refine ⟨evalBasis Y e f, evalBasis_mem_ker bR e f, ?_⟩
      funext i
      rw [matAct_coordRow_evalBasis]
      rfl
  have h := finrank_map_ker (matAct (K := K) Y (homMat bR (structConsts bR e)))
    (matAct (K := K) Y (coordRow R e x))
  rw [hmap, LinearEquiv.finrank_map_eq] at h
  rw [rankOn_fromRows]
  unfold rankOn
  exact h

end Consts

end

end B0037
