module

public import B0183.LinearAlgebra.SeparatingVector
public import B0183.ProP.FiniteRepresentation
public import B0183.Series.TriangularExtension

@[expose] public section

open B0176 B0176.Series

noncomputable section

namespace B0183.Series

open LinearMap Module

universe u v w

variable {k : Type u} [Field k] {X : Type w} [Fintype X] {V : Type v} [AddCommGroup V]
  [Module k V] {a c l t : ℕ} (ψ : Series k X →+* Module.End k V)
  (hψ : ∀ s z, ψ (C s) z = s • z)
  (A : Mat (Series k X) a c) (j : Fin l → Fin c)

def constantMap : (Fin l → k) →ₗ[k] (Fin a → k) :=
  LinearMap.pi fun i => ∑ r, (A i (j r)).coeff [] • LinearMap.proj r

omit [Fintype X] in
theorem constantMap_apply (d : Fin l → k) (i : Fin a) :
    constantMap A j d i = ∑ r, (A i (j r)).coeff [] * d r := by
  simp [constantMap]

def quotientAction : (X → V) →ₗ[k] (Fin l → k) →ₗ[k] (Fin a → V) where
  toFun z := LinearMap.pi fun i => ∑ r, LinearMap.smulRight (LinearMap.proj r)
    (∑ x, ψ (rightQuotient x (A i (j r))) (z x))
  map_add' y z := by
    refine LinearMap.ext fun d => funext fun i => ?_
    simp [Finset.sum_add_distrib, smul_add]
  map_smul' s z := by
    refine LinearMap.ext fun d => funext fun i => ?_
    simp [Finset.smul_sum, smul_comm s]

theorem quotientAction_apply (z : X → V) (d : Fin l → k) (i : Fin a) :
    quotientAction ψ A j z d i =
      ∑ r, d r • ∑ x, ψ (rightQuotient x (A i (j r))) (z x) := by
  simp [quotientAction]

def quotientActionMod :
    (X → V) →ₗ[k] (ker (constantMap A j)) →ₗ[k]
      ((Fin a → V) ⧸ range (operatorMatrixMap (A.map ψ))) :=
  let W := range (operatorMatrixMap (A.map ψ))
  let D := ker (constantMap A j)
  { toFun := fun z => W.mkQ ∘ₗ quotientAction ψ A j z ∘ₗ D.subtype
    map_add' := fun x y => by ext; simp
    map_smul' := fun s x => by ext; simp }

def extensionColumns (z : Fin t → X → V) (x : X) : (Fin t → k) →ₗ[k] V :=
  ∑ b, LinearMap.smulRight (LinearMap.proj b) (z b x)

omit [Fintype X] in
theorem extensionColumns_apply (z : Fin t → X → V) (x : X) (d : Fin t → k) :
    extensionColumns z x d = ∑ b, d b • z b x := by simp [extensionColumns]

theorem triangularExtension_range (z : Fin t → X → V) (y : Fin a → V)
    (hy : y ∈ range (operatorMatrixMap (A.map ψ))) :
    (fun i => (y i, 0)) ∈ range (operatorMatrixMap
      (A.map (triangularExtension ψ hψ (extensionColumns z)))) := by
  obtain ⟨v, rfl⟩ := hy
  refine ⟨fun i => (v i, 0), funext fun i => ?_⟩
  apply Prod.ext <;>
    simp [operatorMatrixMap_apply, triangularExtension_apply, Prod.fst_sum, Prod.snd_sum]

theorem triangularExtension_column (z : Fin t → X → V) (b : Fin t) (r : Fin l) (d : k) :
    (fun i => (d • ∑ x, ψ (rightQuotient x (A i (j r))) (z b x),
      (A i (j r)).coeff [] • Pi.single b d)) ∈ range (operatorMatrixMap
      (A.map (triangularExtension ψ hψ (extensionColumns z)))) := by
  refine ⟨Pi.single (j r) (0, Pi.single b d), funext fun i => ?_⟩
  rw [operatorMatrixMap_apply, Finset.sum_eq_single_of_mem (j r) (Finset.mem_univ _)]
  · rw [Pi.single_eq_same, Matrix.map_apply, triangularExtension_apply]
    have he : ∀ x, extensionColumns z x (Pi.single b d) = d • z b x := by
      intro x
      rw [extensionColumns_apply, Finset.sum_eq_single_of_mem b (Finset.mem_univ _)]
      · rw [Pi.single_eq_same]
      · intro t _ ht
        rw [Pi.single_eq_of_ne ht, zero_smul]
    simp [he, Finset.smul_sum]
  · intro j' _ hj
    rw [Pi.single_eq_of_ne hj, map_zero]

theorem triangularExtension_vector (z : Fin t → X → V) (b : Fin t) (d : Fin l → k) :
    (fun i => (quotientAction ψ A j (z b) d i, Pi.single b (constantMap A j d i))) ∈
      range (operatorMatrixMap (A.map (triangularExtension ψ hψ (extensionColumns z)))) := by
  have he := Submodule.sum_mem _ (t := Finset.univ) fun r _ =>
    triangularExtension_column ψ hψ A j z b r (d r)
  convert he using 1
  funext i
  rw [Finset.sum_apply]
  apply Prod.ext
  · simp [quotientAction_apply, Prod.fst_sum]
  · funext p
    rw [Prod.snd_sum, Finset.sum_apply]
    by_cases h : p = b
    · simp [h, constantMap_apply]
    · simp [Pi.single_eq_of_ne h]

end B0183.Series

namespace B0183.Series

open LinearMap Module

universe u v w

variable {k : Type u} [Field k] {X : Type w} [Fintype X] {V : Type v} [AddCommGroup V]
  [Module k V] [FiniteDimensional k V] {a c l t : ℕ} (ψ : Series k X →+* Module.End k V)
  (hψ : ∀ s z, ψ (C s) z = s • z)
  (A : Mat (Series k X) a c) (j : Fin l → Fin c)

theorem finrank_triangularExtension (z : Fin t → X → V)
    (hz : ∀ d : Fin t → ker (constantMap A j),
      (∑ b, quotientActionMod ψ A j (z b) (d b)) = 0 → d = 0) :
    finrank k (range (operatorMatrixMap (A.map ψ))) + t * l ≤
      finrank k (range (operatorMatrixMap
        (A.map (triangularExtension ψ hψ (extensionColumns z))))) := by
  let W := range (operatorMatrixMap (A.map ψ))
  let W' := range (operatorMatrixMap (A.map (triangularExtension ψ hψ (extensionColumns z))))
  let L : (W × (Fin t → Fin l → k)) →ₗ[k] (Fin a → V × (Fin t → k)) :=
    { toFun := fun p i =>
        (p.1.val i + ∑ b, quotientAction ψ A j (z b) (p.2 b) i,
          fun b => constantMap A j (p.2 b) i)
      map_add' := by
        intro p q
        funext i
        simp [Finset.sum_add_distrib, add_add_add_comm]
        rfl
      map_smul' := by
        intro s p
        funext i
        simp [smul_add, Finset.smul_sum]
        rfl }
  have hm : ∀ p, L p ∈ W' := by
    intro p
    have hh := W'.add_mem (triangularExtension_range ψ hψ A z p.1.val p.1.property)
      (W'.sum_mem (t := Finset.univ) fun b _ => triangularExtension_vector ψ hψ A j z b (p.2 b))
    convert hh using 1
    funext i
    apply Prod.ext
    · simp [L, Prod.fst_sum]
    · funext b
      simp [L, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
  have hi : Function.Injective L := by
    refine (injective_iff_map_eq_zero _).mpr fun p hp => ?_
    have h0 : ∀ b, p.2 b ∈ ker (constantMap A j) :=
      fun b => mem_ker.mpr (funext fun i => congrFun (congrArg Prod.snd (congrFun hp i)) b)
    let d := fun b => (⟨p.2 b, h0 b⟩ : ker (constantMap A j))
    have he : p.1.val + ∑ b, quotientAction ψ A j (z b) (p.2 b) = 0 := by
      funext i
      rw [Pi.add_apply, Finset.sum_apply]
      exact congrArg Prod.fst (congrFun hp i)
    have h1 : d = 0 := by
      apply hz
      have hh := congrArg W.mkQ he
      rw [map_add, map_sum, map_zero, Submodule.mkQ_apply,
        (Submodule.Quotient.mk_eq_zero W).mpr p.1.property, zero_add] at hh
      exact hh
    have h2 : p.2 = 0 := funext fun b => congrArg
      (fun x : ker (constantMap A j) => x.val) (congrFun h1 b)
    simp only [h2, Pi.zero_apply, map_zero, Finset.sum_const_zero, add_zero] at he
    exact Prod.ext (Subtype.ext he) h2
  have hh := LinearMap.finrank_le_finrank_of_injective
    (f := L.codRestrict W' hm) (fun x y h => hi (congrArg (fun u : W' => u.val) h))
  simpa [Module.finrank_prod, Module.finrank_pi_fintype, Module.finrank_fin_fun] using hh

include hψ in
theorem exists_triangularExtension (t : ℕ)
    (h : ∀ d ≠ (0 : ker (constantMap A j)), l * l + t * l <
      finrank k (range ((quotientActionMod ψ A j).flip d))) :
    ∃ z : Fin t → X → V,
      finrank k (range (operatorMatrixMap (A.map ψ))) + t * l ≤
        finrank k (range (operatorMatrixMap
          (A.map (triangularExtension ψ hψ (extensionColumns z))))) := by
  have hd : finrank k (ker (constantMap A j)) ≤ l := by
    simpa using (ker (constantMap A j)).finrank_le
  obtain ⟨z, hz⟩ := exists_separating_family (quotientActionMod ψ A j) t fun d hne =>
    lt_of_le_of_lt (Nat.add_le_add (Nat.mul_le_mul hd hd) (Nat.mul_le_mul_left t hd)) (h d hne)
  exact ⟨z, finrank_triangularExtension ψ hψ A j z hz⟩

end B0183.Series
