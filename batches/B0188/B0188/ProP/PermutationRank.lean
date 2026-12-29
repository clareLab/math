module

public import B0188.ProP.InducedCocycle
public import B0183.ProP.RankMonotonicity
public import B0188.LinearAlgebra.BlockRelation

@[expose] public section

open B0176 B0183

noncomputable section

namespace B0188

open LinearMap Module

universe u v w z s y

variable {k : Type u} [Field k] {G : Type v} [Group G] [Fintype G]
  {Q : Type w} [Group Q] [Fintype Q] {V : Type z} [AddCommGroup V] [Module k V]
  {E : Type s} [AddCommGroup E] [Module k E] {D : Type y} [AddCommGroup D] [Module k D]
  {a b : ℕ} (π : G →* Q) (ρ : G →* Module.End k V)
  (c : E →ₗ[k] G → Q → V)
  (hc : ∀ e g h j, c e (g * h) j = c e g (π h * j) + ρ g (c e h j))
  (A : Mat (MonoidAlgebra k G) a b) (P : D →ₗ[k] Fin b → Q → k)

def cocycleAction : E →ₗ[k] D →ₗ[k] Fin a → V where
  toFun e := LinearMap.pi fun i => ∑ j, ∑ g : G, (A i j).coeff g •
    ∑ l, LinearMap.smulRight ((LinearMap.proj l) ∘ₗ (LinearMap.proj j) ∘ₗ P) (c e g l)
  map_add' x y := by
    refine LinearMap.ext fun d => funext fun i => ?_
    simp [smul_add, Finset.sum_add_distrib]
  map_smul' s x := by
    refine LinearMap.ext fun d => funext fun i => ?_
    simp [Finset.smul_sum, smul_comm s]

omit [Group Q] [Group G] in
theorem cocycleAction_apply (e : E) (d : D) (i : Fin a) :
    cocycleAction c A P e d i =
      ∑ j, ∑ g : G, (A i j).coeff g • ∑ l, P d j l • c e g l := by
  simp [cocycleAction]

def splitComponents (k : Type u) [Field k] (V : Type z) [AddCommGroup V] [Module k V]
    (Q : Type w) (a t : ℕ) :
    (Fin a → V × (Fin t → Q → k)) →ₗ[k] (Fin a → V) × (Fin t → Fin a → Q → k) where
  toFun x := (fun i => (x i).1, fun l i => (x i).2 l)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

include hc in
theorem splitComponents_modelMap {t : ℕ} (z : Fin t → E) (v : Fin b → V) (d : Fin t → D) :
    let ψ := permutationExtension π ρ (fun i => c (z i)) (fun i => hc (z i))
    splitComponents k V Q a t
      (modelMap ψ A (fun j => (v j, fun l => P (d l) j))) =
        (modelMap ρ A v + ∑ l, cocycleAction c A P (z l) (d l),
          fun l => modelMap (translationRepresentation k π) A (P (d l))) := by
  intro ψ
  apply Prod.ext
  · funext i
    change (modelMap ψ A _ i).1 = _
    simp only [modelMap_apply, Prod.fst_sum, Prod.smul_fst, ψ, permutationExtension,
      MonoidHom.coe_mk, OneHom.coe_mk, permutationExtensionMap, LinearMap.coe_mk,
      AddHom.coe_mk, Pi.add_apply, Finset.sum_apply, cocycleAction_apply, smul_add,
      Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun l j =>
      ∑ g : G, (A i j).coeff g • ∑ x, P (d l) j x • c (z l) g x)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm (f := fun l g => (A i j).coeff g • ∑ x, P (d l) j x • c (z l) g x)]
    exact Finset.sum_congr rfl fun _ _ => Finset.smul_sum
  · funext l i
    change (modelMap ψ A _ i).2 l = _
    simp only [modelMap_apply, Prod.snd_sum, Prod.smul_snd, Finset.sum_apply, Pi.smul_apply]
    rfl

include hc in
theorem exists_cocycle_relation {p : ℕ} [Fact p.Prime] [CharP k p] (hg : IsPGroup p G)
    [FiniteDimensional k V] [FiniteDimensional k D] (t : ℕ)
    (h : (regularMatrix A).rank * (finrank k V + t * Fintype.card Q) <
      Fintype.card G * (finrank k (range (modelMap ρ A)) + t * finrank k D)) :
    ∃ d ≠ (0 : D), modelMap (translationRepresentation k π) A (P d) = 0 ∧
      finrank k (range ((range (modelMap ρ A)).mkQ ∘ₗ (cocycleAction c A P).flip d)) ≤
        finrank k D * finrank k D + t * finrank k D := by
  let ψ := fun z : Fin t → E =>
    permutationExtension π ρ (fun i => c (z i)) (fun i => hc (z i))
  let L := fun z => (range (modelMap (ψ z) A)).map (splitComponents k V Q a t)
  apply exists_block_relation (range (modelMap ρ A))
    (modelMap (translationRepresentation k π) A ∘ₗ P) (cocycleAction c A P) t L
  · rintro z ⟨_, v, rfl⟩ d
    exact ⟨_, mem_range_self _ _, splitComponents_modelMap π ρ c hc A P z v d⟩
  · intro z
    have hr := card_mul_finrank_range_modelMap_le (ψ z) p hg A
    rw [Module.finrank_prod, Module.finrank_pi_fintype, Module.finrank_pi,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hr
    exact lt_of_le_of_lt (Submodule.finrank_map_le _ _)
      (Nat.lt_of_mul_lt_mul_left (hr.trans_lt h))

end B0188
