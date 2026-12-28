module

public import B0176.LinearAlgebra.LinearSystem
public import B0176.Valuation.Necessity
public import B0176.Valuation.ValuationRing
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.ToLin

@[expose] public section

noncomputable section

namespace B0176

open Matrix

universe u v w

variable {K : Type u} [Field K] {Γ : Type v} [AddCommGroup Γ] [LinearOrder Γ]
  [IsOrderedAddMonoid Γ] {v : AddValuation K (WithTop Γ)}

theorem exists_ne_zero_mul_mem {n : Type w} [Fintype n] (f : n → K) :
    ∃ d : K, d ≠ 0 ∧ ∀ i, d * f i ∈ integer v := by
  classical
  by_cases h : ∀ i, f i ∈ integer v
  · exact ⟨1, one_ne_zero, fun i => by rw [one_mul]; exact h i⟩
  push Not at h
  obtain ⟨i₁, hi₁⟩ := h
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_min_image Finset.univ (fun i => v (f i))
    ⟨i₁, Finset.mem_univ _⟩
  have h0 : f i₀ ≠ 0 := by
    intro h0
    have h2 := hi₀ i₁ (Finset.mem_univ _)
    rw [h0, v.map_zero, top_le_iff, v.top_iff] at h2
    exact hi₁ (h2 ▸ (integer v).zero_mem)
  refine ⟨(f i₀)⁻¹, inv_ne_zero h0, fun i => ?_⟩
  rw [mul_comm]
  exact (mul_inv_mem_integer_iff h0).mpr (hi₀ i (Finset.mem_univ _))

theorem coe_mul_col {a p : ℕ} (T : Matrix (Fin a) (Fin p) K) (d : K)
    (hT : ∀ i j, d * T i j ∈ integer v) (y : Mat (integer v) p 1) (i : Fin a) :
    (((Matrix.of fun i j => (⟨d * T i j, hT i j⟩ : integer v)) * y) i 0 : K) =
      d * (T *ᵥ fun j => (y j 0 : K)) i := by
  simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.mulVec, dotProduct, Finset.mul_sum]
  push_cast
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

theorem exists_least_value {ι : Type w} {p q : ℕ} (Λ : Fin p → ι →₀ K) (Θ : Fin q → ι →₀ K)
    (π : ι →₀ K) (hneg : ∃ t : K, v t < 0) {d : K} (hd : d ≠ 0)
    (hbdd : ∀ x : ι → K, (∀ k, evalForm (Λ k) x ∈ integer v) → (∀ k, evalForm (Θ k) x = 0) →
      d * evalForm π x ∈ integer v) :
    ∃ x₀ : ι → K, ((∀ k, evalForm (Λ k) x₀ ∈ integer v) ∧ ∀ k, evalForm (Θ k) x₀ = 0) ∧
      ∀ x : ι → K, (∀ k, evalForm (Λ k) x ∈ integer v) → (∀ k, evalForm (Θ k) x = 0) →
        v (evalForm π x₀) ≤ v (evalForm π x) := by
  classical
  let Λ' : (ι → K) →ₗ[K] (Fin p → K) := LinearMap.pi fun k => evalForm (Λ k)
  let Θ' : (ι → K) →ₗ[K] (Fin q → K) := LinearMap.pi fun k => evalForm (Θ k)
  have hΛ' : ∀ x k, Λ' x k = evalForm (Λ k) x := fun _ _ => rfl
  have hΘ' : ∀ x, Θ' x = 0 ↔ ∀ k, evalForm (Θ k) x = 0 := fun x => by
    constructor
    · intro h k
      exact congrFun h k
    · intro h
      funext k
      exact h k
  let E : Submodule K (Fin p → K) := (LinearMap.ker Θ').map Λ'
  let b := Module.finBasis K ((Fin p → K) ⧸ E)
  let Tm : (Fin p → K) →ₗ[K] (Fin (Module.finrank K ((Fin p → K) ⧸ E)) → K) :=
    b.equivFun.toLinearMap ∘ₗ E.mkQ
  have hTm : ∀ z, Tm z = 0 ↔ z ∈ E := by
    intro z
    simp only [Tm, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.map_eq_zero_iff,
      Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  let T := LinearMap.toMatrix' Tm
  have hT : ∀ z, T *ᵥ z = Tm z := fun z => LinearMap.toMatrix'_mulVec Tm z
  obtain ⟨d', hd', hd'T⟩ := exists_ne_zero_mul_mem (v := v)
    (fun ab : Fin (Module.finrank K ((Fin p → K) ⧸ E)) × Fin p => T ab.1 ab.2)
  have hd'T' : ∀ i j, d' * T i j ∈ integer v := fun i j => hd'T (i, j)
  let T'' : Mat (integer v) _ p := Matrix.of fun i j => (⟨d' * T i j, hd'T' i j⟩ : integer v)
  obtain ⟨l, U, hU1, hU2⟩ := isRightCoherent_integer v T''
  have hker : ∀ y : Mat (integer v) p 1, T'' * y = 0 ↔ (fun j => (y j 0 : K)) ∈ E := by
    intro y
    rw [← hTm, ← hT]
    constructor
    · intro h
      funext i
      have h1 := coe_mul_col T d' hd'T' y i
      rw [show T'' * y = 0 from h] at h1
      have h2 : d' * (T *ᵥ fun j => (y j 0 : K)) i = 0 := by rw [← h1]; rfl
      exact (mul_eq_zero.mp h2).resolve_left hd'
    · intro h
      refine Matrix.ext fun i k => ?_
      have hk : k = 0 := Subsingleton.elim _ _
      subst hk
      apply Subtype.ext
      have h1 := coe_mul_col T d' hd'T' y i
      rw [h, Pi.zero_apply, mul_zero] at h1
      exact h1
  have hcol : ∀ k : Fin l, (fun j => (U j k : K)) ∈ E := by
    intro k
    have h := (hker (Matrix.of fun j _ => U j k)).mp (by
      refine Matrix.ext fun i c => ?_
      have := congrFun (congrFun hU1 i) k
      simpa [Matrix.mul_apply] using this)
    simpa using h
  have hlift : ∀ k : Fin l, ∃ x, Θ' x = 0 ∧ Λ' x = fun j => (U j k : K) := by
    intro k
    obtain ⟨x, hx, hxe⟩ := Submodule.mem_map.mp (hcol k)
    exact ⟨x, hx, hxe⟩
  choose xk hxkΘ hxkΛ using hlift
  have hzero : ∀ w, Λ' w = 0 → Θ' w = 0 → evalForm π w = 0 := by
    intro w hwΛ hwΘ
    by_contra hw
    obtain ⟨t, ht⟩ := hneg
    have hdw : d * evalForm π w ≠ 0 := mul_ne_zero hd hw
    have h1 := hbdd ((t * (d * evalForm π w)⁻¹) • w) (fun k => by
      rw [← hΛ', map_smul, hwΛ, smul_zero, Pi.zero_apply]
      exact (integer v).zero_mem) (fun k => by
      rw [map_smul, ((hΘ' w).mp hwΘ) k, smul_zero])
    rw [map_smul, smul_eq_mul] at h1
    have e : d * (t * (d * evalForm π w)⁻¹ * evalForm π w) = t := by
      calc d * (t * (d * evalForm π w)⁻¹ * evalForm π w)
          = t * ((d * evalForm π w) * (d * evalForm π w)⁻¹) := by ring
        _ = t := by rw [mul_inv_cancel₀ hdw, mul_one]
    rw [e] at h1
    exact absurd (h1 : 0 ≤ v t) (not_le.mpr ht)
  have hexp : ∀ x, (∀ k, evalForm (Λ k) x ∈ integer v) → (∀ k, evalForm (Θ k) x = 0) →
      ∃ c : Fin l → K, (∀ k, c k ∈ integer v) ∧
        evalForm π x = ∑ k, evalForm π (xk k) * c k := by
    intro x hxΛ hxΘ
    have hzE : Λ' x ∈ E := Submodule.mem_map.mpr ⟨x, (hΘ' x).mpr hxΘ, rfl⟩
    let y : Mat (integer v) p 1 := Matrix.of fun j _ => ⟨Λ' x j, hxΛ j⟩
    have hy : T'' * y = 0 := (hker y).mpr (by simpa [y] using hzE)
    obtain ⟨dd, hdd⟩ := hU2 y hy
    refine ⟨fun k => (dd k 0 : K), fun k => (dd k 0).2, ?_⟩
    let w := x - ∑ k, (dd k 0 : K) • xk k
    have hwΛ : Λ' w = 0 := by
      funext j
      have h1 := congrArg (fun M : Mat (integer v) p 1 => (M j 0 : K)) hdd
      simp only [y, Matrix.of_apply, Matrix.mul_apply] at h1
      push_cast at h1
      simp only [w, map_sub, map_sum, map_smul, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, hxkΛ, Pi.zero_apply]
      rw [h1, sub_eq_zero]
      exact Finset.sum_congr rfl fun k _ => mul_comm _ _
    have hwΘ : Θ' w = 0 := by
      simp only [w, map_sub, map_sum, map_smul, hxkΘ, smul_zero, Finset.sum_const_zero,
        sub_zero]
      exact (hΘ' x).mpr hxΘ
    have h2 := hzero w hwΛ hwΘ
    simp only [w, map_sub, map_sum, map_smul, smul_eq_mul] at h2
    rw [sub_eq_zero] at h2
    rw [h2]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  have hxkS : ∀ k, (∀ j, evalForm (Λ j) (xk k) ∈ integer v) ∧ ∀ j, evalForm (Θ j) (xk k) = 0 :=
    fun k => ⟨fun j => by rw [← hΛ', hxkΛ k]; exact (U j k).2, (hΘ' _).mp (hxkΘ k)⟩
  by_cases hall : ∃ k, evalForm π (xk k) ≠ 0
  · obtain ⟨k₀, μ, hμ, hmin⟩ := exists_min_val (v := v) (fun k => evalForm π (xk k)) hall
    refine ⟨xk k₀, hxkS k₀, fun x hxΛ hxΘ => ?_⟩
    obtain ⟨c, hc, hxc⟩ := hexp x hxΛ hxΘ
    rw [hxc]
    exact hμ ▸ val_le_val_sum (v := v) _ c hc hmin
  · push Not at hall
    refine ⟨0, ⟨fun k => by simp, fun k => by simp⟩, fun x hxΛ hxΘ => ?_⟩
    obtain ⟨c, -, hxc⟩ := hexp x hxΛ hxΘ
    rw [hxc]
    simp [hall]

end B0176
