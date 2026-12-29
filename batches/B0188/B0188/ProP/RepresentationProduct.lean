module

public import B0188.ProP.PermutationRank

@[expose] public section

open B0176 B0183

noncomputable section

namespace B0188

open LinearMap Module

universe u v w z s y

variable {k : Type u} [Field k] {E : Type s} [AddCommGroup E] [Module k E]
  {V : Type z} [AddCommGroup V] [Module k V]

theorem mul_finrank_range_le_of_ker {Y : Type*} [AddCommGroup Y] [Module k Y]
    [FiniteDimensional k V] [FiniteDimensional k Y] {n : ℕ} (F : E →ₗ[k] V)
    (H : (Fin n → E) →ₗ[k] Y) (h : ∀ x, H x = 0 → ∀ i, F (x i) = 0) :
    n * finrank k (range F) ≤ finrank k (range H) := by
  let L : (Fin n → E) →ₗ[k] (Fin n → range F) :=
    LinearMap.pi fun i => F.rangeRestrict ∘ₗ LinearMap.proj i
  have hs : Function.Surjective L := by
    intro x
    choose y hy using fun i => (x i).property
    exact ⟨y, funext fun i => Subtype.ext (hy i)⟩
  have hk : ker H.rangeRestrict ≤ ker L := by
    intro x hx
    have hz : H x = 0 := congrArg Subtype.val (mem_ker.mp hx)
    exact mem_ker.mpr (funext fun i => Subtype.ext (h x hz i))
  obtain ⟨g, hg⟩ := exists_comp_eq_of_ker_le _ _ hk
  have he : range g = ⊤ := range_eq_top.mpr (fun x => by
    obtain ⟨y, rfl⟩ := hs x
    exact ⟨H.rangeRestrict y, LinearMap.congr_fun hg y⟩)
  have := g.finrank_range_le
  rw [he, finrank_top] at this
  simpa [finrank_pi_fintype] using this

variable {G : Type v} [Group G] {Q : Type w} [Group Q] (ρ : G →* Module.End k V)
  (c : E →ₗ[k] G → Q → V) (n : ℕ)

def productRepresentation : G →* Module.End k (Fin n → V) where
  toFun g :=
    { toFun := fun x i => ρ g (x i)
      map_add' x y := funext fun i => map_add _ _ _
      map_smul' a x := funext fun i => map_smul _ _ _ }
  map_one' := by rw [map_one]; rfl
  map_mul' g h := by rw [map_mul]; rfl

def productCocycle : (Fin n → E) →ₗ[k] G → Q → Fin n → V where
  toFun z g q i := c (z i) g q
  map_add' x y := by funext g q i; simp
  map_smul' a x := by funext g q i; simp

variable [Fintype G] [Fintype Q] {a b : ℕ} (M : Mat (MonoidAlgebra k G) a b)
  {D : Type y} [AddCommGroup D] [Module k D] (P : D →ₗ[k] Fin b → Q → k)

theorem modelMap_productRepresentation (x : Fin b → Fin n → V) (j : Fin a) (i : Fin n) :
    modelMap (productRepresentation ρ n) M x j i = modelMap ρ M (fun r => x r i) j := by
  simp only [modelMap_apply, Finset.sum_apply, Pi.smul_apply]
  rfl

omit [Group G] [Group Q] in
theorem cocycleAction_productCocycle (x : Fin n → E) (d : D) (j : Fin a) (i : Fin n) :
    cocycleAction (productCocycle c n) M P x d j i = cocycleAction c M P (x i) d j := by
  simp only [cocycleAction_apply, Finset.sum_apply, Pi.smul_apply]
  rfl

variable [FiniteDimensional k V]

theorem finrank_productRepresentation :
    n * finrank k (range (modelMap ρ M)) ≤
      finrank k (range (modelMap (productRepresentation ρ n) M)) := by
  let L : (Fin n → Fin b → V) →ₗ[k] (Fin b → Fin n → V) :=
    { toFun := fun x r i => x i r
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine le_trans (mul_finrank_range_le_of_ker (modelMap ρ M)
    (modelMap (productRepresentation ρ n) M ∘ₗ L) ?_)
    (Submodule.finrank_mono (range_comp_le_range _ _))
  intro x hx i
  funext j
  exact (modelMap_productRepresentation ρ n M (L x) j i).symm.trans
    (congrFun (congrFun hx j) i)

omit [Group Q] in
theorem finrank_productCocycle (d : D) :
    n * finrank k (range ((range (modelMap ρ M)).mkQ ∘ₗ (cocycleAction c M P).flip d)) ≤
      finrank k (range ((range (modelMap (productRepresentation ρ n) M)).mkQ ∘ₗ
        (cocycleAction (productCocycle c n) M P).flip d)) := by
  apply mul_finrank_range_le_of_ker
  intro x hx i
  obtain ⟨y, hy⟩ := (Submodule.Quotient.mk_eq_zero (range
    (modelMap (productRepresentation ρ n) M))).mp hx
  apply (Submodule.Quotient.mk_eq_zero (range (modelMap ρ M))).mpr
  refine ⟨fun r => y r i, ?_⟩
  funext j
  exact (modelMap_productRepresentation ρ n M y j i).symm.trans
    ((congrFun (congrFun hy j) i).trans (cocycleAction_productCocycle c n M P x d j i))

end B0188
