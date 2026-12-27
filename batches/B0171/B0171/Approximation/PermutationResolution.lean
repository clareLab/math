module

public import B0171.Statements.Main
public import B0096.Homology.Carriers
public import B0096.Homology.Descent
public import B0096.GroupAction.Coordinate
public import Mathlib.RepresentationTheory.Basic
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.RingTheory.Finiteness.Finsupp

@[expose] public section

namespace B0171

open B0096

noncomputable section

open Finsupp TensorProduct

section Quotients

variable {K M N : Type*} [DivisionRing K] [AddCommGroup M] [Module K M] [AddCommGroup N]
  [Module K N] (f : M →ₗ[K] N) (hf : Function.Surjective f)
include hf

theorem finrank_quotient_comap (B : Submodule K N) :
    Module.finrank K (M ⧸ B.comap f) = Module.finrank K (N ⧸ B) := by
  have hs : Function.Surjective (B.mkQ.comp f) := (Submodule.mkQ_surjective B).comp hf
  have hk : LinearMap.ker (B.mkQ.comp f) = B.comap f := by
    rw [LinearMap.ker_comp, Submodule.ker_mkQ]
  exact ((Submodule.quotEquivOfEq _ _ hk.symm).trans
    ((B.mkQ.comp f).quotKerEquivOfSurjective hs)).finrank_eq

theorem finrank_quotient_comap_subtype (B C : Submodule K N) :
    Module.finrank K (C.comap f ⧸ (B.comap f).comap (C.comap f).subtype) =
      Module.finrank K (C.map B.mkQ) := by
  let g : C.comap f →ₗ[K] C.map B.mkQ :=
    (B.mkQ.comp (f.comp (C.comap f).subtype)).codRestrict _
      fun x => Submodule.mem_map_of_mem x.2
  have hs : Function.Surjective g := by
    rintro ⟨_, y, hy, rfl⟩
    obtain ⟨x, rfl⟩ := hf y
    exact ⟨⟨x, hy⟩, rfl⟩
  have hk : LinearMap.ker g = (B.comap f).comap (C.comap f).subtype := by
    ext x
    simp [g, Submodule.Quotient.mk_eq_zero]
  exact ((Submodule.quotEquivOfEq _ _ hk.symm).trans (g.quotKerEquivOfSurjective hs)).finrank_eq

end Quotients

variable {k : Type} [Field k] {G : Type} [Group G]

section PermutationModule

variable (k G) (X : Type) [MulAction G X]

def permutationRepresentation : Representation k G (X →₀ k) where
  toFun g := actionMap g
  map_one' := LinearMap.ext fun v => by
    induction v using Finsupp.induction_linear with
    | zero => simp only [map_zero]
    | add v w hv hw => simp only [map_add, hv, hw]
    | single x c =>
      rw [actionMap_single, one_smul]
      rfl
  map_mul' g h := LinearMap.ext fun v => actionMap_mul g h v

abbrev permutationModule : Module (MonoidAlgebra k G) (X →₀ k) :=
  Module.compHom (X →₀ k) (permutationRepresentation k G X).asAlgebraHom.toRingHom

end PermutationModule

attribute [local instance] permutationModule

section PermutationModule

variable {X Y : Type} [MulAction G X] [MulAction G Y]

theorem single_smul (g : G) (c : k) (v : X →₀ k) :
    MonoidAlgebra.single g c • v = c • actionMap g v := by
  change (permutationRepresentation k G X).asAlgebraHom (MonoidAlgebra.single g c) v = _
  rw [Representation.asAlgebraHom_single]
  rfl

def equivariantLinearMap (f : (X →₀ k) →ₗ[k] (Y →₀ k)) (hf : IsEquivariant (H := G) f) :
    (X →₀ k) →ₗ[MonoidAlgebra k G] (Y →₀ k) where
  toFun := f
  map_add' := f.map_add
  map_smul' a v := by
    change f (a • v) = a • f v
    induction a using MonoidAlgebra.induction_linear with
    | zero => rw [zero_smul, zero_smul, map_zero]
    | add a b ha hb => rw [add_smul, add_smul, map_add, ha, hb]
    | single g c => rw [single_smul, single_smul, map_smul, hf]

theorem equivariantLinearMap_apply (f : (X →₀ k) →ₗ[k] (Y →₀ k)) (hf : IsEquivariant (H := G) f)
    (v : X →₀ k) : equivariantLinearMap f hf v = f v :=
  rfl

variable (k G X) in
def augmentationMap : (X →₀ k) →ₗ[MonoidAlgebra k G] TrivialModule k G where
  toFun v := (augmentation (k := k) X v : k)
  map_add' v w := (augmentation (k := k) X).map_add v w
  map_smul' a v := by
    change augmentation X (a • v) = groupAugmentation k G a * augmentation X v
    induction a using MonoidAlgebra.induction_linear with
    | zero => simp only [zero_smul, map_zero, zero_mul]
    | add a b ha hb => simp only [add_smul, map_add, ha, hb, add_mul]
    | single g c =>
      rw [single_smul, map_smul, augmentation_actionMap, groupAugmentation,
        MonoidAlgebra.liftNCRingHom_single]
      simp

variable (k G X) in
def orbitSplitting : (X →₀ k) →ₗ[k] (MulAction.orbitRel.Quotient G X →₀ MonoidAlgebra k G) :=
  Finsupp.linearCombination k fun x =>
    Finsupp.single (Quotient.mk (MulAction.orbitRel G X) x)
      (MonoidAlgebra.single (orbitCoordinate (Γ := G) x) 1)

variable (k G X) in
def orbitSum : (MulAction.orbitRel.Quotient G X →₀ MonoidAlgebra k G) →ₗ[MonoidAlgebra k G]
    (X →₀ k) :=
  Finsupp.linearCombination (MonoidAlgebra k G) fun o => Finsupp.single o.out 1

theorem orbitSum_orbitSplitting (v : X →₀ k) : orbitSum k G X (orbitSplitting k G X v) = v := by
  induction v using Finsupp.induction_linear with
  | zero => rw [map_zero, map_zero]
  | add v w hv hw => rw [map_add, map_add, hv, hw]
  | single x c =>
    rw [orbitSplitting, linearCombination_single, Finsupp.smul_single,
      MonoidAlgebra.smul_single', mul_one, orbitSum, linearCombination_single, single_smul,
      actionMap_single, orbitCoordinate_smul_out, Finsupp.smul_single, smul_eq_mul, mul_one]

theorem orbitSplitting_smul (hfree : ∀ (g : G) (x : X), g • x = x → g = 1)
    (a : MonoidAlgebra k G) (v : X →₀ k) :
    orbitSplitting k G X (a • v) = a • orbitSplitting k G X v := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => rw [zero_smul, zero_smul, map_zero]
  | add a b ha hb => rw [add_smul, add_smul, map_add, ha, hb]
  | single g c =>
    rw [single_smul, map_smul]
    induction v using Finsupp.induction_linear with
    | zero => simp only [map_zero, smul_zero]
    | add v w hv hw => simp only [map_add, smul_add, hv, hw]
    | single x b =>
      simp only [actionMap_single, orbitSplitting, linearCombination_single,
        Finsupp.smul_single, MonoidAlgebra.smul_single', smul_eq_mul,
        MonoidAlgebra.single_mul_single, mul_one, orbitCoordinate_smul hfree, mk_smul_eq]

def orbitSplittingLinear (hfree : ∀ (g : G) (x : X), g • x = x → g = 1) :
    (X →₀ k) →ₗ[MonoidAlgebra k G] (MulAction.orbitRel.Quotient G X →₀ MonoidAlgebra k G) where
  toFun := orbitSplitting k G X
  map_add' := map_add _
  map_smul' := orbitSplitting_smul hfree

theorem projective_permutationModule (hfree : ∀ (g : G) (x : X), g • x = x → g = 1) :
    Module.Projective (MonoidAlgebra k G) (X →₀ k) :=
  Module.Projective.of_split (orbitSplittingLinear hfree) (orbitSum k G X)
    (LinearMap.ext fun v => orbitSum_orbitSplitting v)

theorem finite_permutationModule [Finite (MulAction.orbitRel.Quotient G X)] :
    Module.Finite (MonoidAlgebra k G) (X →₀ k) :=
  Module.Finite.of_surjective (orbitSum k G X) fun v =>
    ⟨orbitSplitting k G X v, orbitSum_orbitSplitting v⟩

end PermutationModule

section Resolution

variable (Ξ : ℕ → Type) [∀ n, MulAction G (Ξ n)]
  (hfree : ∀ n (g : G) (x : Ξ n), g • x = x → g = 1)
  (d : ∀ n, (Ξ (n + 1) →₀ k) →ₗ[k] (Ξ n →₀ k)) (hd : ∀ n, IsEquivariant (H := G) (d n))
  (hc : IsComplex (C := fun n => Ξ n →₀ k) d) (haug : ∀ v, augmentation (Ξ 0) (d 0 v) = 0)
  (x₀ : Ξ 0)
  (h0 : ∀ z, augmentation (Ξ 0) z = 0 → ∃ y, d 0 y = z)
  (hs : ∀ n z, d n z = 0 → ∃ y, d (n + 1) y = z)

def permutationResolution : TrivialModuleResolution k G where
  P n := Ξ n →₀ k
  addCommGroup _ := inferInstance
  module n := permutationModule k G (Ξ n)
  projective n := projective_permutationModule (hfree n)
  d n := equivariantLinearMap (d n) (hd n)
  ε := augmentationMap k G (Ξ 0)
  surjective_ε t := ⟨single x₀ t, augmentation_single (k := k) x₀ t⟩
  range_d_zero := by
    ext z
    simp only [LinearMap.mem_range, LinearMap.mem_ker]
    constructor
    · rintro ⟨y, rfl⟩
      exact haug y
    · intro hz
      exact h0 z hz
  range_d_succ n := by
    ext z
    simp only [LinearMap.mem_range, LinearMap.mem_ker]
    constructor
    · rintro ⟨y, rfl⟩
      exact hc.apply n y
    · intro hz
      exact hs n z hz

end Resolution

section Coinvariants

variable (H : Subgroup G) {X Y : Type} [MulAction G X] [MulAction G Y]

variable (X) in
def coinvariantMap : k ⊗[ℤ] (X →₀ k) →ₗ[k] (MulAction.orbitRel.Quotient H X →₀ k) where
  toFun := TensorProduct.lift (LinearMap.mk₂ ℤ
    (fun (c : k) (v : X →₀ k) => c • orbitProjection H v)
    (fun c c' v => add_smul c c' _) (fun n c v => smul_assoc n c _)
    (fun c v v' => by rw [map_add, smul_add])
    (fun n c v => by rw [map_zsmul, smul_comm]))
  map_add' := map_add _
  map_smul' c x := by
    change TensorProduct.lift _ (c • x) = c • TensorProduct.lift _ x
    induction x using TensorProduct.inductionOn with
    | tmul a v =>
      rw [TensorProduct.smul_tmul', TensorProduct.lift.tmul, TensorProduct.lift.tmul,
        LinearMap.mk₂_apply, LinearMap.mk₂_apply, smul_eq_mul, mul_smul]
    | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add]

theorem coinvariantMap_tmul (c : k) (v : X →₀ k) :
    coinvariantMap H X (c ⊗ₜ v) = c • orbitProjection H v := by
  change TensorProduct.lift _ (c ⊗ₜ v) = _
  rw [TensorProduct.lift.tmul, LinearMap.mk₂_apply]

theorem coinvariantMap_surjective : Function.Surjective (coinvariantMap (k := k) H X) := by
  intro w
  induction w using Finsupp.induction_linear with
  | zero => exact ⟨0, map_zero _⟩
  | add v w hv hw =>
    obtain ⟨x, rfl⟩ := hv
    obtain ⟨y, rfl⟩ := hw
    exact ⟨x + y, map_add _ _ _⟩
  | single o c =>
    refine ⟨c ⊗ₜ single o.out 1, ?_⟩
    rw [coinvariantMap_tmul, orbitProjection_single, Quotient.out_eq, Finsupp.smul_single,
      smul_eq_mul, mul_one]

theorem orbitProjection_subgroupInclusion_smul (s : MonoidAlgebra k H) (v : X →₀ k) :
    orbitProjection H (subgroupInclusion k H s • v) =
      groupAugmentation k H s • orbitProjection H v := by
  induction s using MonoidAlgebra.induction_linear with
  | zero => simp only [map_zero, zero_smul]
  | add s t hs ht => simp only [map_add, add_smul, hs, ht]
  | single h c =>
    have e : subgroupInclusion k H (MonoidAlgebra.single h c) =
        MonoidAlgebra.single (h : G) c := by
      simp [subgroupInclusion]
    rw [e, single_smul, map_smul, orbitProjection_actionMap H h.2, groupAugmentation,
      MonoidAlgebra.liftNCRingHom_single]
    simp

theorem balancingRelations_le_ker :
    balancingRelations (subgroupInclusion k H) (groupAugmentation k H) (X →₀ k) ≤
      LinearMap.ker (coinvariantMap H X) := by
  rw [balancingRelations, Submodule.span_le]
  rintro _ ⟨c, s, v, rfl⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, coinvariantMap_tmul, coinvariantMap_tmul,
    orbitProjection_subgroupInclusion_smul, mul_smul, sub_self]

variable (X) in
def coinvariantSection : (MulAction.orbitRel.Quotient H X →₀ k) →ₗ[k]
    (k ⊗[ℤ] (X →₀ k)) ⧸ balancingRelations (subgroupInclusion k H) (groupAugmentation k H)
      (X →₀ k) :=
  Finsupp.linearCombination k fun o => Submodule.mkQ _ ((1 : k) ⊗ₜ single o.out 1)

theorem coinvariantSection_coinvariantMap (x : k ⊗[ℤ] (X →₀ k)) :
    coinvariantSection H X (coinvariantMap H X x) = Submodule.mkQ _ x := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul c v =>
    induction v using Finsupp.induction_linear with
    | zero => simp only [TensorProduct.tmul_zero, map_zero]
    | add v w hv hw => simp only [TensorProduct.tmul_add, map_add, hv, hw]
    | single y b =>
      obtain ⟨h, hh⟩ := MulAction.orbitRel_apply.1
        (Quotient.exact (Quotient.out_eq (Quotient.mk (MulAction.orbitRel H X) y)))
      have hh' : (h : G) • y = (Quotient.mk (MulAction.orbitRel H X) y).out := hh
      rw [coinvariantMap_tmul, orbitProjection_single, Finsupp.smul_single, smul_eq_mul,
        coinvariantSection, linearCombination_single, ← map_smul, TensorProduct.smul_tmul',
        smul_eq_mul, mul_one, Submodule.mkQ_apply, Submodule.mkQ_apply,
        Submodule.Quotient.eq]
      have hψ : subgroupInclusion k H (MonoidAlgebra.single h⁻¹ b) •
          (single (Quotient.mk (MulAction.orbitRel H X) y).out 1 : X →₀ k) = single y b := by
        have e : subgroupInclusion k H (MonoidAlgebra.single h⁻¹ b) =
            MonoidAlgebra.single ((h : G)⁻¹) b := by
          simp [subgroupInclusion]
        rw [e, single_smul, actionMap_single, ← hh', inv_smul_smul, Finsupp.smul_single,
          smul_eq_mul, mul_one]
      have hφ : groupAugmentation k H (MonoidAlgebra.single h⁻¹ b) = b := by
        simp [groupAugmentation]
      refine Submodule.subset_span ⟨c, MonoidAlgebra.single h⁻¹ b,
        single (Quotient.mk (MulAction.orbitRel H X) y).out 1, ?_⟩
      rw [hφ, hψ]

theorem ker_coinvariantMap :
    LinearMap.ker (coinvariantMap H X) =
      balancingRelations (subgroupInclusion k H) (groupAugmentation k H) (X →₀ k) := by
  refine le_antisymm (fun x hx => ?_) (balancingRelations_le_ker H)
  rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply,
    ← coinvariantSection_coinvariantMap, LinearMap.mem_ker.1 hx, map_zero]

theorem coinvariantMap_tensorMap (f : (Y →₀ k) →ₗ[k] (X →₀ k)) (hf : IsEquivariant (H := G) f)
    (x : k ⊗[ℤ] (Y →₀ k)) :
    coinvariantMap H X (tensorMap (equivariantLinearMap f hf) x) =
      descend H f (coinvariantMap H Y x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul c v =>
    rw [tensorMap, TensorProduct.AlgebraTensorModule.lTensor_tmul]
    change coinvariantMap H X (c ⊗ₜ f v) = _
    rw [coinvariantMap_tmul, coinvariantMap_tmul, map_smul, descend_orbitProjection H hf]

theorem sup_balancingRelations (f : (Y →₀ k) →ₗ[k] (X →₀ k)) (hf : IsEquivariant (H := G) f) :
    LinearMap.range (tensorMap (equivariantLinearMap f hf)) ⊔
        balancingRelations (subgroupInclusion k H) (groupAugmentation k H) (X →₀ k) =
      (LinearMap.range (descend H f)).comap (coinvariantMap H X) := by
  refine le_antisymm (sup_le ?_ ?_) fun x hx => ?_
  · rintro _ ⟨y, rfl⟩
    rw [Submodule.mem_comap, coinvariantMap_tensorMap]
    exact LinearMap.mem_range_self _ _
  · rw [← ker_coinvariantMap]
    exact LinearMap.ker_le_comap _
  · obtain ⟨w, hw⟩ := LinearMap.mem_range.1 (Submodule.mem_comap.1 hx)
    obtain ⟨y, rfl⟩ := coinvariantMap_surjective H w
    have hker : x - tensorMap (equivariantLinearMap f hf) y ∈
        balancingRelations (subgroupInclusion k H) (groupAugmentation k H) (X →₀ k) := by
      rw [← ker_coinvariantMap, LinearMap.mem_ker, map_sub, coinvariantMap_tensorMap, hw,
        sub_self]
    rw [← add_sub_cancel (tensorMap (equivariantLinearMap f hf) y) x]
    exact Submodule.add_mem_sup (LinearMap.mem_range_self _ _) hker

theorem ker_mkQ_comp_tensorMap (f : (Y →₀ k) →ₗ[k] (X →₀ k)) (hf : IsEquivariant (H := G) f) :
    LinearMap.ker ((balancingRelations (subgroupInclusion k H) (groupAugmentation k H)
        (X →₀ k)).mkQ ∘ₗ tensorMap (equivariantLinearMap f hf)) =
      (LinearMap.ker (descend H f)).comap (coinvariantMap H Y) := by
  ext y
  rw [LinearMap.mem_ker, Submodule.mem_comap, LinearMap.mem_ker, LinearMap.comp_apply,
    Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, ← ker_coinvariantMap, LinearMap.mem_ker,
    coinvariantMap_tensorMap]

end Coinvariants

section Betti

variable (Ξ : ℕ → Type) [∀ n, MulAction G (Ξ n)]
  (hfree : ∀ n (g : G) (x : Ξ n), g • x = x → g = 1)
  (d : ∀ n, (Ξ (n + 1) →₀ k) →ₗ[k] (Ξ n →₀ k)) (hd : ∀ n, IsEquivariant (H := G) (d n))
  (hc : IsComplex (C := fun n => Ξ n →₀ k) d) (haug : ∀ v, augmentation (Ξ 0) (d 0 v) = 0)
  (x₀ : Ξ 0)
  (h0 : ∀ z, augmentation (Ξ 0) z = 0 → ∃ y, d 0 y = z)
  (hs : ∀ n z, d n z = 0 → ∃ y, d (n + 1) y = z)

theorem betti_permutationResolution (H : Subgroup G) (q : ℕ) :
    (permutationResolution Ξ hfree d hd hc haug x₀ h0 hs).betti (subgroupInclusion k H)
        (groupAugmentation k H) q =
      betti (C := fun n => MulAction.orbitRel.Quotient H (Ξ n) →₀ k)
        (fun n => descend H (d n)) q := by
  cases q with
  | zero =>
    change Module.finrank k (k ⊗[ℤ] (Ξ 0 →₀ k) ⧸
        (LinearMap.range (tensorMap (equivariantLinearMap (d 0) (hd 0))) ⊔
          balancingRelations (subgroupInclusion k H) (groupAugmentation k H) (Ξ 0 →₀ k))) = _
    rw [sup_balancingRelations, finrank_quotient_comap _ (coinvariantMap_surjective H)]
    change _ = Module.finrank k ((⊤ : Submodule k _).map (LinearMap.range (descend H (d 0))).mkQ)
    rw [Submodule.map_top, Submodule.range_mkQ, finrank_top]
  | succ m =>
    change Module.finrank k (LinearMap.ker ((balancingRelations (subgroupInclusion k H)
        (groupAugmentation k H) (Ξ m →₀ k)).mkQ ∘ₗ tensorMap (equivariantLinearMap (d m) (hd m))) ⧸
      (LinearMap.range (tensorMap (equivariantLinearMap (d (m + 1)) (hd (m + 1)))) ⊔
        balancingRelations (subgroupInclusion k H) (groupAugmentation k H)
          (Ξ (m + 1) →₀ k)).comap (LinearMap.ker ((balancingRelations (subgroupInclusion k H)
        (groupAugmentation k H) (Ξ m →₀ k)).mkQ ∘ₗ
          tensorMap (equivariantLinearMap (d m) (hd m)))).subtype) = _
    rw [ker_mkQ_comp_tensorMap, sup_balancingRelations,
      finrank_quotient_comap_subtype _ (coinvariantMap_surjective H)]
    rfl

end Betti

end

end B0171
