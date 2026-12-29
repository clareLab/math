module

public import B0183.ProP.RankMonotonicity

@[expose] public section

open B0176 B0183

noncomputable section

namespace B0188

open MonoidAlgebra

universe u v w z t

variable {k : Type u} [Field k] {C : Type v} [Group C] [Fintype C]
  {Q : Type w} [Group Q] (π : C →* Q) {V : Type z} [AddCommGroup V] [Module k V]
  (ρ : C →* Module.End k V) {a b c : ℕ}

local notation "B" => MonoidAlgebra k C

def rowAction (T : Mat B a b) : (Fin a → Q → V) →ₗ[k] (Fin b → Q → V) where
  toFun x j q := ∑ i, ∑ g : C, (T i j).coeff g • ρ g⁻¹ (x i (π g * q))
  map_add' x y := by
    funext j q
    simp only [Pi.add_apply, map_add, smul_add, Finset.sum_add_distrib]
  map_smul' r x := by
    funext j q
    simp only [Pi.smul_apply, map_smul, RingHom.id_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => smul_comm _ _ _

theorem rowAction_apply (T : Mat B a b) (x : Fin a → Q → V) (j : Fin b) (q : Q) :
    rowAction π ρ T x j q = ∑ i, ∑ g : C, (T i j).coeff g • ρ g⁻¹ (x i (π g * q)) := rfl

theorem rowAction_mul (T : Mat B a b) (L : Mat B b c) (x : Fin a → Q → V) :
    rowAction π ρ (T * L) x = rowAction π ρ L (rowAction π ρ T x) := by
  funext j q
  simp only [rowAction_apply, Matrix.mul_apply, coeff_sum, Finsupp.finsetSum_apply,
    Finset.sum_smul, map_sum, map_smul, Finset.smul_sum]
  have h (i : Fin a) :
      ∑ g : C, ∑ l, (T i l * L l j).coeff g • ρ g⁻¹ (x i (π g * q)) =
      ∑ l, ∑ r : C, ∑ s : C, (L l j).coeff r • (T i l).coeff s •
        ρ r⁻¹ (ρ s⁻¹ (x i (π s * (π r * q)))) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    have hc (g : C) : (T i l * L l j).coeff g =
        ∑ r : C, (T i l).coeff (g * r⁻¹) * (L l j).coeff r := by
      rw [coeff_mul_apply_right, Finsupp.sum_fintype _ _ (fun _ => mul_zero _)]
    simp only [hc, Finset.sum_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    symm
    refine Fintype.sum_equiv (Equiv.mulRight r) _ _ fun s => ?_
    simp only [Equiv.coe_mulRight, mul_inv_cancel, mul_one, map_mul, mul_inv_rev, mul_apply_eq_comp,
      mul_assoc, smul_smul, mul_comm ((L l j).coeff r)]
  simp_rw [h]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem rowAction_translate (T : Mat B a b) (x : Fin a → Q → V) (g : Q) :
    rowAction π ρ T (fun i q => x i (q * g)) = fun j q => rowAction π ρ T x j (q * g) := by
  funext j q
  simp only [rowAction_apply, mul_assoc]

variable {W : Type t} [AddCommGroup W] [Module k W] {D : Type*} [Group D] [Fintype D]

theorem rowAction_map (τ : C →* D) (ψ : D →* Q) (hπ : ∀ g, ψ (τ g) = π g)
    (σ : D →* Module.End k W) (f : V →ₗ[k] W) (hf : ∀ g v, f (ρ g v) = σ (τ g) (f v))
    (T : Mat B a b) (x : Fin a → Q → V) :
    rowAction ψ σ (T.map (mapDomainAlgHom k k τ)) (fun i q => f (x i q)) =
      fun j q => f (rowAction π ρ T x j q) := by
  classical
  funext j q
  simp only [rowAction_apply, Matrix.map_apply, map_sum, map_smul, hf, map_inv]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_lhs => rw [eq_sum_univ_smul_single (T i j)]
  simp only [map_sum, map_smul, coeff_sum, Finsupp.finsetSum_apply, coeff_smul_apply,
    Finset.sum_smul, mapDomainAlgHom_apply, mapDomain_single]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => ?_
  simp [Finsupp.single_apply, hπ, ite_smul]

theorem rowAction_natural (σ : C →* Module.End k W) (f : V →ₗ[k] W)
    (hf : ∀ g v, f (ρ g v) = σ g (f v)) (T : Mat B a b) (x : Fin a → Q → V) :
    rowAction π σ T (fun i q => f (x i q)) = fun j q => f (rowAction π ρ T x j q) := by
  funext j q
  simp only [rowAction_apply, map_sum, map_smul, hf]

end B0188
