module

public import B0120.NoncommutativeRank
public import B0120.OrbitIntersection

@[expose] public section

namespace B0120

open Module

theorem exists_dual_coefficients {K G ι : Type*} [Field K] [Group G] [Fintype G] [Fintype ι]
    [DecidableEq ι] (χ : ι → G →* Kˣ) (hχ : Function.Injective χ) (i : ι) :
    ∃ a : G → K, ∀ j, ∑ t, a t * ((χ j t : Kˣ) : K) = if j = i then 1 else 0 := by
  classical
  let f : ι → G → K := fun j t => ((χ j t : Kˣ) : K)
  have hli : LinearIndependent K f := by
    have hinj : Function.Injective fun j => (Units.coeHom K).comp (χ j) := by
      intro j j' hjj'
      apply hχ
      ext t
      have := congrArg (fun φ : G →* K => φ t) hjj'
      simpa using this
    have := (linearIndependent_monoidHom G K).comp _ hinj
    convert this using 1
    funext j t
    rfl
  let Ψ : (ι → K) →ₗ[K] (G → K) := ∑ j, (LinearMap.proj j : (ι → K) →ₗ[K] K).smulRight (f j)
  have hΨ : ∀ b, Ψ b = ∑ j, b j • f j := fun b => by simp [Ψ]
  have hker : LinearMap.ker Ψ = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro b hb
    rw [hΨ] at hb
    funext j
    exact Fintype.linearIndependent_iff.1 hli b hb j
  obtain ⟨Λ, hΛ⟩ := LinearMap.exists_leftInverse_of_injective Ψ hker
  refine ⟨fun t => Λ (Pi.single t 1) i, fun j => ?_⟩
  have e1 : f j = ∑ t, f j t • (Pi.single t 1 : G → K) := by
    funext s
    simp [Finset.sum_apply, Pi.single_apply]
  have e2 : Ψ (Pi.single j 1) = f j := by
    rw [hΨ]
    simp [Pi.single_apply]
  have e3 : Λ (f j) = Pi.single j 1 := by
    rw [← e2, ← LinearMap.comp_apply, hΛ, LinearMap.id_apply]
  have e4 := congrArg (fun v : ι → K => v i) e3
  rw [e1, map_sum] at e4
  simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at e4
  rw [Pi.single_apply] at e4
  simp only [eq_comm (a := i)] at e4
  rw [← e4]
  exact Finset.sum_congr rfl fun t _ => mul_comm _ _

section Characters

variable {K X Y G ι : Type} [Field K] [AddCommGroup X] [Module K X] [FiniteDimensional K X]
  [AddCommGroup Y] [Module K Y] [FiniteDimensional K Y] [Group G] [Fintype G] [Fintype ι]
  [DecidableEq ι] (χ : ι → G →* Kˣ) (M : ι → X →ₗ[K] Y)

noncomputable def productMap : X →ₗ[K] ((i : ι) → ↥(LinearMap.range (M i))) :=
  LinearMap.pi fun i => (M i).rangeRestrict

noncomputable def sumMap : ((i : ι) → ↥(LinearMap.range (M i))) →ₗ[K] Y :=
  ∑ i, (LinearMap.range (M i)).subtype ∘ₗ LinearMap.proj i

noncomputable def diagonalRepresentation :
    Representation K G ((i : ι) → ↥(LinearMap.range (M i))) where
  toFun t := LinearMap.pi fun i => ((χ i t : Kˣ) : K) • LinearMap.proj i
  map_one' := by
    refine LinearMap.ext fun v => funext fun i => ?_
    simp
  map_mul' s t := by
    refine LinearMap.ext fun v => funext fun i => ?_
    simp [mul_smul]

omit [FiniteDimensional K X] [FiniteDimensional K Y] [Fintype G] [Fintype ι] [DecidableEq ι] in
theorem diagonalRepresentation_apply (t : G) (v : (i : ι) → ↥(LinearMap.range (M i))) (i : ι) :
    diagonalRepresentation χ M t v i = ((χ i t : Kˣ) : K) • v i := rfl

omit [FiniteDimensional K X] [FiniteDimensional K Y] in
theorem sumMap_single (i : ι) (w : ↥(LinearMap.range (M i))) :
    sumMap M (Pi.single i w) = (w : Y) := by
  simp only [sumMap, LinearMap.coe_sum, Finset.sum_apply, LinearMap.coe_comp,
    Function.comp_apply, LinearMap.coe_proj, Function.eval, Submodule.coe_subtype]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [Pi.single_eq_of_ne hj]
  · simp

omit [FiniteDimensional K X] [FiniteDimensional K Y] [Fintype G] [DecidableEq ι] in
theorem sumMap_comp (t : G) :
    sumMap M ∘ₗ diagonalRepresentation χ M t ∘ₗ productMap M = ∑ i, ((χ i t : Kˣ) : K) • M i := by
  ext x
  simp [sumMap, productMap, diagonalRepresentation_apply]

omit [FiniteDimensional K X] [FiniteDimensional K Y] in
theorem single_mem_of_invariant (hχ : Function.Injective χ)
    {P : Submodule K ((i : ι) → ↥(LinearMap.range (M i)))}
    (hP : ∀ t, P.map (diagonalRepresentation χ M t) ≤ P) {v} (hv : v ∈ P) (i : ι) :
    Pi.single i (v i) ∈ P := by
  obtain ⟨a, ha⟩ := exists_dual_coefficients χ hχ i
  have hmem : ∑ t, a t • diagonalRepresentation χ M t v ∈ P :=
    Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ (hP t (Submodule.mem_map_of_mem hv))
  convert hmem using 1
  funext j
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply, diagonalRepresentation_apply, smul_smul]
  rw [← Finset.sum_smul, ha j]
  by_cases hj : j = i
  · subst hj; simp
  · simp [hj]

omit [FiniteDimensional K Y] in
theorem invariant_bound (hχ : Function.Injective χ)
    (P : Submodule K ((i : ι) → ↥(LinearMap.range (M i))))
    (hP : ∀ t, P.map (diagonalRepresentation χ M t) ≤ P) :
    (finrank K ↥(LinearMap.range (productMap M) ⊓ P) : ℝ) +
        finrank K ↥(LinearMap.ker (sumMap M) ⊓ P) - finrank K P ≤
      finrank K ↥(LinearMap.range (productMap M)) - ncRank M := by
  set c := productMap M
  set σ := sumMap M
  have h := ncRank_le M (P.comap c)
  have hsub : (⨆ i, (P.comap c).map (M i)) ≤ P.map σ := by
    refine iSup_le fun i => Submodule.map_le_iff_le_comap.2 fun x hx => ?_
    have hs := single_mem_of_invariant χ M hχ hP hx i
    have e : σ (Pi.single i (c x i)) = M i x := by
      rw [sumMap_single]; rfl
    exact Submodule.mem_comap.2 (e ▸ Submodule.mem_map_of_mem hs)
  have h1 := Submodule.finrank_mono hsub
  have h2 := finrank_map_add_finrank_inf_ker σ P
  have h3 := finrank_map_add_finrank_inf_ker c (P.comap c)
  rw [Submodule.map_comap_eq, inf_eq_right.2 (LinearMap.ker_le_comap c)] at h3
  have h4 := LinearMap.finrank_range_add_finrank_ker c
  have h5 := Submodule.finrank_le (P.comap c)
  have h6 : finrank K ↥(P ⊓ LinearMap.ker σ) = finrank K ↥(LinearMap.ker σ ⊓ P) := by
    rw [inf_comm]
  have key : ncRank M + finrank K ↥(LinearMap.range c ⊓ P) +
      finrank K ↥(LinearMap.ker σ ⊓ P) ≤ finrank K ↥(LinearMap.range c) + finrank K P := by
    omega
  have key' : (ncRank M : ℝ) + finrank K ↥(LinearMap.range c ⊓ P) +
      finrank K ↥(LinearMap.ker σ ⊓ P) ≤ finrank K ↥(LinearMap.range c) + finrank K P := by
    exact_mod_cast key
  linarith

omit [FiniteDimensional K Y] [Fintype G] [DecidableEq ι] in
theorem finrank_range_combination (t : G) :
    finrank K ↥(LinearMap.range (∑ i, ((χ i t : Kˣ) : K) • M i)) =
      finrank K ↥(LinearMap.range (productMap M)) -
        finrank K ↥((LinearMap.range (productMap M)).map (diagonalRepresentation χ M t) ⊓
          LinearMap.ker (sumMap M)) := by
  rw [← sumMap_comp, LinearMap.range_comp, LinearMap.range_comp]
  have h := finrank_map_add_finrank_inf_ker (sumMap M)
    ((LinearMap.range (productMap M)).map (diagonalRepresentation χ M t))
  rw [finrank_map_representation] at h
  omega

omit [FiniteDimensional K Y] [DecidableEq ι] in
theorem finrank_blocks :
    finrank K ((i : ι) → ↥(LinearMap.range (M i))) = ∑ i, finrank K ↥(LinearMap.range (M i)) :=
  Module.finrank_pi_fintype K

end Characters

end B0120
