module

public import B0038.Linear.Defect
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

@[expose] public section

namespace B0174

open Module B0038 Polynomial

noncomputable section

variable {k : Type*} [Field k]
variable {U W : Type*} [AddCommGroup U] [Module k U] [AddCommGroup W] [Module k W]

theorem rk_le_rk_add_rk_sub [FiniteDimensional k U] [FiniteDimensional k W]
    (F G : U →ₗ[k] W) : rk F ≤ rk G + rk (F - G) := by
  have h := rk_add_le G (F - G)
  rwa [add_sub_cancel] at h

theorem finrank_map_of_injective (f : U →ₗ[k] W) (hf : Function.Injective f)
    (S : Submodule k U) : finrank k ↥(S.map f) = finrank k S :=
  (Submodule.equivMapOfInjective f hf S).finrank_eq.symm

theorem finrank_map_le_map_add_rk [FiniteDimensional k U] [FiniteDimensional k W]
    (F G : U →ₗ[k] W) (S : Submodule k U) :
    finrank k ↥(S.map F) ≤ finrank k ↥(S.map G) + rk (F - G) := by
  have h : S.map F ≤ S.map G ⊔ LinearMap.range (F - G) := by
    rintro _ ⟨x, hx, rfl⟩
    have e : F x = G x + (F - G) x := by simp
    rw [e]
    exact Submodule.add_mem_sup (Submodule.mem_map_of_mem hx) (LinearMap.mem_range_self _ x)
  exact (Submodule.finrank_mono h).trans (Submodule.finrank_add_le_finrank_add_finrank _ _)

theorem finrank_finsetSup_le [FiniteDimensional k U] {ι : Type*} (s : Finset ι)
    (S : ι → Submodule k U) : finrank k ↥(s.sup S) ≤ ∑ i ∈ s, finrank k ↥(S i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sup_insert, Finset.sum_insert ha]
    exact (Submodule.finrank_add_le_finrank_add_finrank _ _).trans (Nat.add_le_add_left ih _)

theorem finrank_sup_map_le [FiniteDimensional k U] [FiniteDimensional k W] {ι : Type*}
    (s : Finset ι) (F G : ι → U →ₗ[k] W) (S : Submodule k U) :
    finrank k ↥(s.sup fun i => S.map (F i)) ≤
      finrank k ↥(s.sup fun i => S.map (G i)) + ∑ i ∈ s, rk (F i - G i) := by
  have h : (s.sup fun i => S.map (F i)) ≤
      (s.sup fun i => S.map (G i)) ⊔ s.sup fun i => LinearMap.range (F i - G i) := by
    refine Finset.sup_le fun i hi => ?_
    rintro _ ⟨x, hx, rfl⟩
    have e : F i x = G i x + (F i - G i) x := by simp
    rw [e]
    exact Submodule.add_mem_sup
      (Finset.le_sup (f := fun i => S.map (G i)) hi (Submodule.mem_map_of_mem hx))
      (Finset.le_sup (f := fun i => LinearMap.range (F i - G i)) hi
        (LinearMap.mem_range_self _ x))
  refine (Submodule.finrank_mono h).trans
    ((Submodule.finrank_add_le_finrank_add_finrank _ _).trans ?_)
  exact Nat.add_le_add_left (finrank_finsetSup_le s _) _

theorem finrank_sup_range_le [FiniteDimensional k U] [FiniteDimensional k W] {ι : Type*}
    (s : Finset ι) (F G : ι → U →ₗ[k] W) :
    finrank k ↥(s.sup fun i => LinearMap.range (F i)) ≤
      finrank k ↥(s.sup fun i => LinearMap.range (G i)) + ∑ i ∈ s, rk (F i - G i) := by
  have h : (s.sup fun i => LinearMap.range (F i)) ≤
      (s.sup fun i => LinearMap.range (G i)) ⊔ s.sup fun i => LinearMap.range (F i - G i) := by
    refine Finset.sup_le fun i hi => ?_
    rintro _ ⟨x, rfl⟩
    have e : F i x = G i x + (F i - G i) x := by simp
    rw [e]
    exact Submodule.add_mem_sup
      (Finset.le_sup (f := fun i => LinearMap.range (G i)) hi (LinearMap.mem_range_self _ x))
      (Finset.le_sup (f := fun i => LinearMap.range (F i - G i)) hi
        (LinearMap.mem_range_self _ x))
  refine (Submodule.finrank_mono h).trans
    ((Submodule.finrank_add_le_finrank_add_finrank _ _).trans ?_)
  exact Nat.add_le_add_left (finrank_finsetSup_le s _) _

theorem finrank_map_le_of_le[FiniteDimensional k U] [FiniteDimensional k W]
    (f : U →ₗ[k] W) {S₁ S₂ : Submodule k U} (h : S₁ ≤ S₂) :
    finrank k ↥(S₂.map f) + finrank k S₁ ≤ finrank k ↥(S₁.map f) + finrank k S₂ := by
  have h₁ := finrank_map_add_finrank_inf_ker f S₁
  have h₂ := finrank_map_add_finrank_inf_ker f S₂
  have h₃ : finrank k ↥(LinearMap.ker f ⊓ S₁) ≤ finrank k ↥(LinearMap.ker f ⊓ S₂) :=
    Submodule.finrank_mono (inf_le_inf_left _ h)
  omega

theorem defect_le_of_le [FiniteDimensional k U] (F : Module.End k U) {S Y : Submodule k U}
    (hS : S ≤ Y) (hF : S.map F ≤ Y) : defect F S + finrank k S ≤ finrank k Y := by
  have h₁ : LinearMap.range (S.mkQ ∘ₗ F ∘ₗ S.subtype) ≤ Y.map S.mkQ := by
    rintro _ ⟨x, rfl⟩
    exact Submodule.mem_map_of_mem (hF (Submodule.mem_map_of_mem x.2))
  have h₂ := finrank_map_add_finrank_inf_ker S.mkQ Y
  rw [Submodule.ker_mkQ, inf_eq_left.mpr hS] at h₂
  have h₃ := Submodule.finrank_mono h₁
  unfold defect rk
  omega

theorem rk_comp_comp_eq [FiniteDimensional k U] {V : Type*} [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] {E : Type*} [AddCommGroup E] [Module k E] (ι : U →ₗ[k] E)
    (hι : Function.Injective ι) (π : V →ₗ[k] U) (hπ : Function.Surjective π)
    (g : Module.End k U) : rk (ι ∘ₗ g ∘ₗ π) = rk g := by
  unfold rk
  rw [LinearMap.range_comp, LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr hπ),
    finrank_map_of_injective ι hι]

theorem aeval_mem_of_mem (S : Module.End k U) (Z : Submodule k U) (hZ : ∀ z ∈ Z, S z ∈ Z)
    (q : k[X]) : ∀ z ∈ Z, aeval S q z ∈ Z := by
  induction q using Polynomial.induction_on with
  | C a =>
    intro z hz
    simpa [Module.algebraMap_end_apply] using Z.smul_mem a hz
  | add p q hp hq =>
    intro z hz
    simpa using Z.add_mem (hp z hz) (hq z hz)
  | monomial n a h =>
    intro z hz
    have e : C a * X ^ (n + 1) = X * (C a * X ^ n) := by ring
    rw [e, map_mul, mul_apply_eq_comp, aeval_X]
    exact hZ _ (h z hz)

theorem aeval_mul_comm_of_mul_comm (S M : Module.End k U) (h : S * M = M * S) (q : k[X]) :
    aeval S q * M = M * aeval S q := by
  induction q using Polynomial.induction_on with
  | C a =>
    rw [aeval_C]
    exact (Algebra.commutes a M)
  | add p q hp hq =>
    rw [map_add, add_mul, mul_add, hp, hq]
  | monomial n a h' =>
    have e : C a * X ^ (n + 1) = (C a * X ^ n) * X := by ring
    rw [e, map_mul, aeval_X, mul_assoc, h, ← mul_assoc, h', mul_assoc]

theorem exists_aeval_map_half [IsAlgClosed k] [FiniteDimensional k U] (S : Module.End k U)
    (Z : Submodule k U) (hZ : ∀ z ∈ Z, S z ∈ Z) (G D : ℕ)
    (hG : ∀ μ : k, finrank k ↥(LinearMap.ker (S - algebraMap k _ μ) ⊓ Z) ≤ G) :
    ∃ q : k[X], 2 * finrank k ↥(Z.map (aeval S q)) ≤ D ∧
      (D ≤ 2 * (finrank k ↥(Z.map (aeval S q)) + G) ∨
        finrank k ↥(Z.map (aeval S q)) = finrank k Z) := by
  suffices key : ∀ n, ∀ q₀ : k[X], finrank k ↥(Z.map (aeval S q₀)) = n →
      ∃ q : k[X], 2 * finrank k ↥(Z.map (aeval S q)) ≤ D ∧
        (D ≤ 2 * (finrank k ↥(Z.map (aeval S q)) + G) ∨
          finrank k ↥(Z.map (aeval S q)) = n) by
    have h1 : Z.map (aeval S (1 : k[X])) = Z := by
      rw [map_one, Module.End.one_eq_id, Submodule.map_id]
    obtain ⟨q, hq⟩ := key _ 1 rfl
    rw [h1] at hq
    exact ⟨q, hq⟩
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro q₀ hq₀
  by_cases hn : 2 * n ≤ D
  · exact ⟨q₀, by omega, Or.inr hq₀⟩
  set Y := Z.map (aeval S q₀) with hYdef
  have hYZ : Y ≤ Z := by
    rintro _ ⟨z, hz, rfl⟩
    exact aeval_mem_of_mem S Z hZ q₀ z hz
  have hY : ∀ y ∈ Y, S y ∈ Y := by
    rintro _ ⟨z, hz, rfl⟩
    have e : aeval S (X * q₀) = aeval S (q₀ * X) := by rw [mul_comm]
    simp only [map_mul, aeval_X] at e
    refine ⟨S z, hZ z hz, ?_⟩
    have := LinearMap.congr_fun e z
    simp only [mul_apply_eq_comp] at this
    exact this.symm
  have hpos : 0 < finrank k ↥Y := by omega
  have : Nontrivial Y := Module.finrank_pos_iff.mp hpos
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue (S.restrict hY)
  obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
  have hSv : S v = μ • (v : U) := by
    have := Module.End.mem_eigenspace_iff.mp hv.1
    have := congrArg Subtype.val this
    simpa [LinearMap.restrict_apply] using this
  set F := S - algebraMap k (Module.End k U) μ with hF
  have hker : 1 ≤ finrank k ↥(LinearMap.ker F ⊓ Y) := by
    by_contra hc
    have h0 : LinearMap.ker F ⊓ Y = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
    have hvm : (v : U) ∈ LinearMap.ker F ⊓ Y := by
      refine ⟨?_, v.2⟩
      simp [hF, LinearMap.mem_ker, hSv, Module.algebraMap_end_apply]
    rw [h0, Submodule.mem_bot] at hvm
    exact hv.2 (Subtype.ext hvm)
  have hkerG : finrank k ↥(LinearMap.ker F ⊓ Y) ≤ G :=
    (Submodule.finrank_mono (inf_le_inf_left _ hYZ)).trans (hG μ)
  have hrn := finrank_map_add_finrank_inf_ker F Y
  have hY' : Y.map F = Z.map (aeval S ((X - Polynomial.C μ) * q₀)) := by
    rw [hYdef, ← Submodule.map_comp]
    congr 1
    rw [map_mul, map_sub, aeval_X, aeval_C, hF, Module.End.mul_eq_comp]
  have hlt : finrank k ↥(Y.map F) < n := by omega
  obtain ⟨q, hq1, hq2⟩ :=
    ih (finrank k ↥(Y.map F)) hlt ((X - Polynomial.C μ) * q₀) (by rw [hY'])
  refine ⟨q, hq1, Or.inl ?_⟩
  rcases hq2 with hq2 | hq2
  · exact hq2
  · rw [hq2]
    omega

end

end B0174
