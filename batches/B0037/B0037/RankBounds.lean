module

public import B0037.Act
public import Mathlib.Algebra.Module.Projective
public import Mathlib.Data.Matrix.Basis
public import Mathlib.LinearAlgebra.Basis.VectorSpace

@[expose] public section

namespace B0037

open Module Statements

noncomputable section

universe u v w

section Linear

variable {K : Type*} [Field K]

def piSubmoduleEquiv {ι : Type*} {φ : ι → Type*} [∀ i, AddCommGroup (φ i)]
    [∀ i, Module K (φ i)] (p : ∀ i, Submodule K (φ i)) :
    Submodule.pi Set.univ p ≃ₗ[K] ∀ i, p i where
  toFun x i := ⟨x.1 i, x.2 i trivial⟩
  invFun y := ⟨fun i => (y i).1, fun i _ => (y i).2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

theorem finrank_pi_submodule {ι : Type*} [Fintype ι] {φ : ι → Type*} [∀ i, AddCommGroup (φ i)]
    [∀ i, Module K (φ i)] [∀ i, FiniteDimensional K (φ i)] (p : ∀ i, Submodule K (φ i)) :
    finrank K (Submodule.pi Set.univ p) = ∑ i, finrank K (p i) := by
  rw [(piSubmoduleEquiv p).finrank_eq, Module.finrank_pi_fintype]

theorem range_piMap {ι : Type*} {φ ψ : ι → Type*} [∀ i, AddCommGroup (φ i)]
    [∀ i, Module K (φ i)] [∀ i, AddCommGroup (ψ i)] [∀ i, Module K (ψ i)]
    (f : ∀ i, φ i →ₗ[K] ψ i) :
    LinearMap.range (LinearMap.piMap f) =
      Submodule.pi Set.univ (fun i => LinearMap.range (f i)) := by
  ext y
  simp only [LinearMap.mem_range, Submodule.mem_pi, Set.mem_univ, true_implies]
  constructor
  · rintro ⟨x, rfl⟩ i
    exact ⟨x i, rfl⟩
  · intro h
    choose x hx using h
    exact ⟨x, funext hx⟩

theorem End.exists_regular {V : Type*} [AddCommGroup V] [Module K V] (f : Module.End K V) :
    ∃ g : Module.End K V, f * g * f = f := by
  obtain ⟨s, hs⟩ := f.rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_rangeRestrict f)
  obtain ⟨p, hp⟩ := (LinearMap.range f).subtype.exists_leftInverse_of_injective
    (Submodule.ker_subtype _)
  refine ⟨s ∘ₗ p, LinearMap.ext fun x => ?_⟩
  have h1 : p (f x) = f.rangeRestrict x := by
    have := LinearMap.congr_fun hp (f.rangeRestrict x)
    simpa using this
  have h2 : f (s (f.rangeRestrict x)) = f x := by
    have := congrArg Subtype.val (LinearMap.congr_fun hs (f.rangeRestrict x))
    simpa using this
  change f (s (p (f x))) = f x
  rw [h1, h2]

end Linear

section Act

variable {K : Type u} {R : Type v} [Field K] [Ring R] [Algebra K R]

def swapEquiv {κ J : Type*} {X : J → Type*} [∀ j, AddCommGroup (X j)] [∀ j, Module K (X j)] :
    (κ → ∀ j, X j) ≃ₗ[K] (∀ j, κ → X j) where
  toFun x j k := x k j
  invFun z k j := z j k
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

theorem rankOn_pi {J : Type*} [Fintype J] (X : J → Type*) [∀ j, AddCommGroup (X j)]
    [∀ j, Module R (X j)] [∀ j, Module K (X j)] [∀ j, IsScalarTower K R (X j)]
    [∀ j, FiniteDimensional K (X j)] {ι κ : Type*} [Fintype ι] [Fintype κ] (A : Matrix ι κ R) :
    rankOn K (∀ j, X j) A = ∑ j, rankOn K (X j) A := by
  have h : matAct (K := K) (∀ j, X j) A =
      ((swapEquiv (K := K) (κ := ι) (X := X)).symm : (∀ j, ι → X j) →ₗ[K] (ι → ∀ j, X j)) ∘ₗ
        LinearMap.piMap (fun j => matAct (K := K) (X j) A) ∘ₗ
        (swapEquiv (K := K) (κ := κ) (X := X) : (κ → ∀ j, X j) →ₗ[K] (∀ j, κ → X j)) := by
    refine LinearMap.ext fun x => funext fun i => funext fun j => ?_
    simp [matAct_apply, swapEquiv, Finset.sum_apply]
  unfold rankOn
  rw [h, finrank_range_equiv_comp_comp, range_piMap, finrank_pi_submodule]

theorem rankOn_pow (X : Type*) [AddCommGroup X] [Module R X] [Module K X] [IsScalarTower K R X]
    [FiniteDimensional K X] (c : ℕ) {ι κ : Type*} [Fintype ι] [Fintype κ] (A : Matrix ι κ R) :
    rankOn K (Fin c → X) A = c * rankOn K X A := by
  rw [rankOn_pi (fun _ : Fin c => X)]
  simp

theorem rankOn_congr {X Y : Type*} [AddCommGroup X] [Module R X] [Module K X]
    [IsScalarTower K R X] [AddCommGroup Y] [Module R Y] [Module K Y] [IsScalarTower K R Y]
    (e : X ≃ₗ[R] Y) {ι κ : Type*} [Fintype κ] (A : Matrix ι κ R) :
    rankOn K X A = rankOn K Y A := by
  have h : matAct (K := K) Y A =
      (LinearEquiv.piCongrRight (fun _ : ι => e.restrictScalars K) : (ι → X) →ₗ[K] (ι → Y)) ∘ₗ
        matAct (K := K) X A ∘ₗ
        (LinearEquiv.piCongrRight (fun _ : κ => (e.restrictScalars K).symm) :
          (κ → Y) →ₗ[K] (κ → X)) := by
    refine LinearMap.ext fun x => funext fun i => ?_
    simp [matAct_apply, map_sum]
  unfold rankOn
  rw [h, finrank_range_equiv_comp_comp]

theorem normRank_pow (N : FinMod.{u, v, w} K R) {c : ℕ} (hc : 0 < c) :
    normRank (N.pow c) = normRank N := by
  funext A
  rw [normRank_eq, normRank_eq]
  change (rankOn K (Fin c → N.carrier) A.2.2 : ℝ) / (finrank K (Fin c → N.carrier) : ℕ) = _
  rw [rankOn_pow, Module.finrank_pi_fintype]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, Nat.cast_mul]
  have hc' : (c : ℝ) ≠ 0 := by exact_mod_cast hc.ne'
  rw [mul_div_mul_left _ _ hc']
  rfl

section Sub

variable {M : Type w} [AddCommGroup M] [Module R M] [Module K M] [IsScalarTower K R M]
  [FiniteDimensional K M]

variable (K) in
def inclPi (C : Submodule R M) (ι : Type*) : (ι → C) →ₗ[K] (ι → M) :=
  LinearMap.compLeft (C.subtype.restrictScalars K) ι

omit [FiniteDimensional K M] in
theorem inclPi_injective (C : Submodule R M) (ι : Type*) :
    Function.Injective (inclPi K C ι) := by
  intro x y h
  funext i
  exact Subtype.ext (congrFun h i)

omit [FiniteDimensional K M] in
theorem matAct_inclPi (C : Submodule R M) {ι κ : Type*} [Fintype κ] (A : Matrix ι κ R) :
    matAct (K := K) M A ∘ₗ inclPi K C κ = inclPi K C ι ∘ₗ matAct (K := K) C A := by
  refine LinearMap.ext fun x => funext fun i => ?_
  simp [inclPi, matAct_apply]

theorem rankOn_submodule_le (C : Submodule R M) {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ R) : rankOn K C A ≤ rankOn K M A := by
  unfold rankOn
  rw [(Submodule.equivMapOfInjective _ (inclPi_injective (K := K) C ι)
    (LinearMap.range (matAct (K := K) C A))).finrank_eq, ← LinearMap.range_comp,
    ← matAct_inclPi]
  exact Submodule.finrank_mono (LinearMap.range_comp_le_range _ _)

theorem rankOn_le_submodule (C : Submodule R M) {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ R) :
    rankOn K M A ≤ rankOn K C A + Fintype.card κ * (finrank K M - finrank K C) := by
  obtain ⟨Z, hZ⟩ := (C.restrictScalars K).exists_isCompl
  have hdim : finrank K C + finrank K Z = finrank K M := Submodule.finrank_add_eq_of_isCompl hZ
  have hsplit : ∀ x : M, ∃ c ∈ C, ∃ z ∈ Z, c + z = x := by
    intro x
    have hx : x ∈ C.restrictScalars K ⊔ Z := by rw [hZ.sup_eq_top]; trivial
    obtain ⟨c, hc, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
    exact ⟨c, hc, z, hz, rfl⟩
  let inclZ : (κ → Z) →ₗ[K] (κ → M) := LinearMap.compLeft Z.subtype κ
  have hle : LinearMap.range (matAct (K := K) M A) ≤
      LinearMap.range (matAct (K := K) M A ∘ₗ inclPi K C κ) ⊔
        LinearMap.range (matAct (K := K) M A ∘ₗ inclZ) := by
    intro y hy
    obtain ⟨x, rfl⟩ := LinearMap.mem_range.mp hy
    choose c hc z hz hcz using hsplit
    have hx : x = inclPi K C κ (fun k => ⟨c (x k), hc (x k)⟩) +
        inclZ (fun k => ⟨z (x k), hz (x k)⟩) :=
      funext fun k => by simp [inclPi, inclZ, hcz]
    rw [hx, map_add]
    exact Submodule.add_mem_sup (LinearMap.mem_range_self _ _) (LinearMap.mem_range_self _ _)
  have h1 : finrank K (LinearMap.range (matAct (K := K) M A ∘ₗ inclPi K C κ)) =
      rankOn K C A := by
    unfold rankOn
    rw [matAct_inclPi, LinearMap.range_comp]
    exact (Submodule.equivMapOfInjective _ (inclPi_injective (K := K) C ι) _).finrank_eq.symm
  have h2 : finrank K (LinearMap.range (matAct (K := K) M A ∘ₗ inclZ)) ≤
      Fintype.card κ * (finrank K M - finrank K C) := by
    refine (LinearMap.finrank_range_le _).trans ?_
    rw [Module.finrank_pi_fintype]
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    exact Nat.mul_le_mul_left _ (by omega)
  calc rankOn K M A
      ≤ finrank K ↥(LinearMap.range (matAct (K := K) M A ∘ₗ inclPi K C κ) ⊔
          LinearMap.range (matAct (K := K) M A ∘ₗ inclZ)) := Submodule.finrank_mono hle
    _ ≤ _ := Submodule.finrank_add_le_finrank_add_finrank _ _
    _ ≤ _ := by rw [h1]; exact Nat.add_le_add_left h2 _

end Sub

theorem normRank_submodule_sub (N : FinMod.{u, v, w} K R) (C : Submodule R N.carrier)
    (hC : 0 < finrank K C) (A : Mat R) :
    |normRank N A - normRank (N.ofSubmodule C) A| ≤
      (A.2.1 + 1) * (N.dim - finrank K C) / N.dim := by
  rw [normRank_eq, normRank_eq]
  change |(rankOn K N.carrier A.2.2 : ℝ) / N.dim - (rankOn K C A.2.2 : ℝ) / (finrank K C : ℕ)| ≤ _
  have hcm : finrank K C ≤ N.dim := Submodule.finrank_le (C.restrictScalars K)
  have hxl := rankOn_le_cols (K := K) (M := C) A.2.2
  have hxy := rankOn_submodule_le (K := K) C A.2.2
  have hyx := rankOn_le_submodule (K := K) C A.2.2
  rw [Fintype.card_fin] at hxl hyx
  have hc0 : (0 : ℝ) < (finrank K C : ℝ) := by exact_mod_cast hC
  have hcm' : (finrank K C : ℝ) ≤ (N.dim : ℝ) := by exact_mod_cast hcm
  have hm0 : (0 : ℝ) < (N.dim : ℝ) := lt_of_lt_of_le hc0 hcm'
  have hx0 : (0 : ℝ) ≤ (rankOn K C A.2.2 : ℝ) := by positivity
  have hxl' : (rankOn K C A.2.2 : ℝ) ≤ ((A.2.1 : ℝ) + 1) * (finrank K C : ℝ) := by
    exact_mod_cast hxl
  have hxy' : (rankOn K C A.2.2 : ℝ) ≤ (rankOn K N.carrier A.2.2 : ℝ) := by exact_mod_cast hxy
  have hyx' : (rankOn K N.carrier A.2.2 : ℝ) ≤ (rankOn K C A.2.2 : ℝ) +
      ((A.2.1 : ℝ) + 1) * ((N.dim : ℝ) - (finrank K C : ℝ)) := by
    have h' : (rankOn K N.carrier A.2.2 : ℝ) ≤ (rankOn K C A.2.2 : ℝ) +
        ((A.2.1 + 1 : ℕ) : ℝ) * ((N.dim - finrank K C : ℕ) : ℝ) := by exact_mod_cast hyx
    rw [Nat.cast_sub hcm] at h'
    simpa using h'
  generalize (rankOn K C A.2.2 : ℝ) = x at *
  generalize (rankOn K N.carrier A.2.2 : ℝ) = y at *
  generalize (finrank K C : ℝ) = c at *
  generalize (N.dim : ℝ) = m at *
  generalize (A.2.1 : ℝ) + 1 = l at *
  rw [abs_sub_le_iff]
  constructor
  · rw [div_sub_div _ _ hm0.ne' hc0.ne', div_le_div_iff₀ (mul_pos hm0 hc0) hm0]
    nlinarith [mul_le_mul_of_nonneg_right hyx' (mul_nonneg hc0.le hm0.le),
      mul_nonneg (mul_nonneg hx0 (sub_nonneg.mpr hcm')) hm0.le]
  · rw [div_sub_div _ _ hc0.ne' hm0.ne', div_le_div_iff₀ (mul_pos hc0 hm0) hm0]
    nlinarith [mul_le_mul_of_nonneg_left hxy' (mul_nonneg hc0.le hm0.le),
      mul_le_mul_of_nonneg_right hxl' (mul_nonneg (sub_nonneg.mpr hcm') hm0.le)]

section Entries

variable {M : Type w} [AddCommGroup M] [Module R M] [Module K M] [IsScalarTower K R M]
  [FiniteDimensional K M]

omit [FiniteDimensional K M] in
theorem matAct_add {ι κ : Type*} [Fintype κ] (A A' : Matrix ι κ R) :
    matAct (K := K) M (A + A') = matAct (K := K) M A + matAct (K := K) M A' := by
  refine LinearMap.ext fun x => funext fun i => ?_
  simp [matAct_apply, add_smul, Finset.sum_add_distrib]

omit [FiniteDimensional K M] in
theorem matAct_neg {ι κ : Type*} [Fintype κ] (A : Matrix ι κ R) :
    matAct (K := K) M (-A) = -matAct (K := K) M A := by
  refine LinearMap.ext fun x => funext fun i => ?_
  simp [matAct_apply, neg_smul]

theorem rankOn_add_le {ι κ : Type*} [Fintype ι] [Fintype κ] (A A' : Matrix ι κ R) :
    rankOn K M (A + A') ≤ rankOn K M A + rankOn K M A' := by
  unfold rankOn
  rw [matAct_add]
  exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)

omit [FiniteDimensional K M] in
theorem rankOn_neg {ι κ : Type*} [Fintype κ] (A : Matrix ι κ R) :
    rankOn K M (-A) = rankOn K M A := by
  unfold rankOn
  rw [matAct_neg, LinearMap.range_neg]

def entryMat {ι κ : Type*} (A : Matrix ι κ R) (i : ι) (j : κ) : Matrix (Fin 1) (Fin 1) R :=
  Matrix.of fun _ _ => A i j

theorem rankOn_entry_le {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (A : Matrix ι κ R) (i : ι) (j : κ) : rankOn K M (entryMat A i j) ≤ rankOn K M A := by
  have h : entryMat A i j =
      (Matrix.of fun _ i' => if i' = i then (1 : R) else 0 : Matrix (Fin 1) ι R) * A *
        (Matrix.of fun j' _ => if j' = j then (1 : R) else 0 : Matrix κ (Fin 1) R) := by
    ext a b
    simp [entryMat, Matrix.mul_apply]
  rw [h]
  exact (rankOn_mul_le_left _ _).trans (rankOn_mul_le_right _ _)

theorem rankOn_le_sum_entries {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] (A : Matrix ι κ R) :
    rankOn K M A ≤ ∑ i, ∑ j, rankOn K M (entryMat A i j) := by
  have hsum : ∀ (s : Finset (ι × κ)), rankOn K M (∑ p ∈ s, Matrix.single p.1 p.2 (A p.1 p.2)) ≤
      ∑ p ∈ s, rankOn K M (entryMat A p.1 p.2) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [rankOn_zero]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      refine (rankOn_add_le _ _).trans (Nat.add_le_add ?_ ih)
      have h : Matrix.single a.1 a.2 (A a.1 a.2) =
          (Matrix.of fun i' _ => if i' = a.1 then (1 : R) else 0 : Matrix ι (Fin 1) R) *
            entryMat A a.1 a.2 *
            (Matrix.of fun _ j' => if j' = a.2 then (1 : R) else 0 : Matrix (Fin 1) κ R) := by
        ext a' b'
        simp [entryMat, Matrix.mul_apply, Matrix.single_apply]
        split_ifs <;> simp_all
      rw [h]
      exact (rankOn_mul_le_left _ _).trans (rankOn_mul_le_right _ _)
  have hA : A = ∑ p : ι × κ, Matrix.single p.1 p.2 (A p.1 p.2) := by
    rw [Fintype.sum_prod_type' (fun i j => Matrix.single i j (A i j))]
    exact Matrix.matrix_eq_sum_single A
  calc rankOn K M A = rankOn K M (∑ p : ι × κ, Matrix.single p.1 p.2 (A p.1 p.2)) := by
        rw [← hA]
    _ ≤ ∑ p : ι × κ, rankOn K M (entryMat A p.1 p.2) := hsum _
    _ = _ := Fintype.sum_prod_type' (fun i j => rankOn K M (entryMat A i j))

end Entries

end Act

end

end B0037
