module

public import B0078.Bundles.Line

@[expose] public section

open Module Function

namespace B0078

noncomputable section

namespace Curve

lemma mul_mem_LS {S : Set Place} {D E : Divisor} {f g : K} (hf : f ∈ LS S D) (hg : g ∈ LS S E) :
    f * g ∈ LS S (D + E) := fun q hq => by
  rw [Valuation.map_mul, Finsupp.coe_add, Pi.add_apply, WithZero.exp_add]
  exact mul_le_mul' (hf q hq) (hg q hq)

lemma L_le_LS (S : Set Place) (D : Divisor) : L D ≤ LS S D := fun _ hf q _ => hf q

lemma mem_LS_of_mem_L {S : Set Place} {D : Divisor} {f : K} (hf : f ∈ L D) : f ∈ LS S D :=
  L_le_LS S D hf

lemma exists_bound {ι : Type*} [Fintype ι] (f : ι → K) :
    ∃ D : Divisor, 0 ≤ D ∧ ∀ i, f i ∈ L D := by
  classical
  refine ⟨∑ i, ((-divOf (f i)) ⊔ 0), Finset.sum_nonneg fun i _ => le_sup_right, fun i => ?_⟩
  by_cases hf : f i = 0
  · rw [hf]; exact Submodule.zero_mem _
  refine L_mono ?_ (self_mem_L_neg_divOf hf)
  calc -divOf (f i) ≤ (-divOf (f i)) ⊔ 0 := le_sup_left
    _ ≤ ∑ j, ((-divOf (f j)) ⊔ 0) :=
        Finset.single_le_sum (f := fun j => (-divOf (f j)) ⊔ 0) (fun j _ => le_sup_right)
          (Finset.mem_univ i)

lemma exists_bound_linearMap {M : Type*} [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M]
    (a : M →ₗ[ℂ] K) : ∃ D : Divisor, 0 ≤ D ∧ ∀ v, a v ∈ L D := by
  let b := Module.finBasis ℂ M
  obtain ⟨D, hD, h⟩ := exists_bound fun i => a (b i)
  refine ⟨D, hD, fun v => ?_⟩
  rw [← b.sum_repr v, map_sum]
  exact Submodule.sum_mem _ fun i _ => by rw [map_smul]; exact Submodule.smul_mem _ _ (h i)

variable {Ω : Type} [AddCommGroup Ω] [Module K Ω] [Module ℂ Ω] [IsScalarTower ℂ K Ω]
  {ι : Type} [Fintype ι] [DecidableEq ι]

def coordC (e : Ω ≃ₗ[K] (ι → K)) : Ω →ₗ[ℂ] (ι → K) :=
  (e : Ω →ₗ[K] (ι → K)).restrictScalars ℂ

omit [Fintype ι] [DecidableEq ι] in
structure LatticeBounds (e : Ω ≃ₗ[K] (ι → K)) (D : Divisor) (P Λ : Submodule ℂ Ω) : Prop where
  lowP : ∀ ω, (∀ i, e ω i ∈ Paff (-D)) → ω ∈ P
  upP : ∀ ω ∈ P, ∀ i, e ω i ∈ Paff D
  lowΛ : ∀ ω, (∀ i, e ω i ∈ Λinf (-D)) → ω ∈ Λ
  upΛ : ∀ ω ∈ Λ, ∀ i, e ω i ∈ Λinf D

variable {e : Ω ≃ₗ[K] (ι → K)} {D : Divisor} {P Λ : Submodule ℂ Ω}

omit [DecidableEq ι] in
theorem LatticeBounds.fin₀ (h : LatticeBounds e D P Λ) : FiniteDimensional ℂ ↥(P ⊓ Λ) := by
  let φ : ↥(P ⊓ Λ) →ₗ[ℂ] (ι → L D) := LinearMap.pi fun i =>
    (LinearMap.proj i ∘ₗ coordC e ∘ₗ (P ⊓ Λ).subtype).codRestrict (L D) fun ω => by
      have h1 := h.upP ω.1 (Submodule.mem_inf.mp ω.2).1 i
      have h2 := h.upΛ ω.1 (Submodule.mem_inf.mp ω.2).2 i
      rw [← Paff_inf_Λinf]
      exact Submodule.mem_inf.mpr ⟨h1, h2⟩
  have hφ : Injective φ := by
    intro x y hxy
    apply Subtype.ext
    apply e.injective
    funext i
    exact congrArg Subtype.val (congrFun hxy i)
  exact FiniteDimensional.of_injective φ hφ

omit [DecidableEq ι] in
theorem LatticeBounds.fin₁ (h : LatticeBounds e D P Λ) : FiniteDimensional ℂ (Ω ⧸ (P ⊔ Λ)) := by
  set A : Submodule ℂ K := Paff (-D) ⊔ Λinf (-D)
  have : FiniteDimensional ℂ (K ⧸ A) := finiteDimensional_H1 (-D)
  let ψ : Ω →ₗ[ℂ] (ι → K ⧸ A) := LinearMap.pi fun i => A.mkQ ∘ₗ LinearMap.proj i ∘ₗ coordC e
  have hker : LinearMap.ker ψ ≤ P ⊔ Λ := by
    intro ω hω
    have hi : ∀ i, e ω i ∈ A := fun i =>
      (Submodule.Quotient.mk_eq_zero A).mp (congrFun (LinearMap.mem_ker.mp hω) i)
    choose a ha b hb hab using fun i => Submodule.mem_sup.mp (hi i)
    have hω' : ω = e.symm a + e.symm b := by
      apply e.injective
      rw [map_add, e.apply_symm_apply, e.apply_symm_apply]
      funext i
      exact (hab i).symm
    rw [hω']
    exact Submodule.add_mem_sup (h.lowP _ fun i => by rw [e.apply_symm_apply]; exact ha i)
      (h.lowΛ _ fun i => by rw [e.apply_symm_apply]; exact hb i)
  have h1 : FiniteDimensional ℂ (Ω ⧸ LinearMap.ker ψ) :=
    LinearEquiv.finiteDimensional (LinearMap.quotKerEquivRange ψ).symm
  let g : (Ω ⧸ LinearMap.ker ψ) →ₗ[ℂ] (Ω ⧸ (P ⊔ Λ)) :=
    (LinearMap.ker ψ).liftQ (P ⊔ Λ).mkQ (by rw [Submodule.ker_mkQ]; exact hker)
  refine Module.Finite.of_surjective g fun x => ?_
  obtain ⟨ω, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  exact ⟨Submodule.Quotient.mk ω, rfl⟩

def LatticeBounds.toLPair (h : LatticeBounds e D P Λ) : LPair Ω where
  P := P
  Λ := Λ
  fin₀ := h.fin₀
  fin₁ := h.fin₁

end Curve

end

end B0078
