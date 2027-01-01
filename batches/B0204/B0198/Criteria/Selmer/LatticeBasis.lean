module

public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.NumberTheory.Padics.RingHoms

@[expose] public section

noncomputable section

namespace B0198.Criteria

theorem norm_two_pow_eq (k : ℕ) : ‖(2 : ℚ_[2]) ^ k‖ = (2 : ℝ)⁻¹ ^ k := by
  have h := Padic.norm_p (p := 2)
  simp only [Nat.cast_ofNat] at h
  rw [norm_pow, h]

theorem exists_pow_mul_le_one {ι : Type} [Fintype ι] (q : ι → ℚ_[2]) :
    ∃ N : ℕ, ∀ i, ‖(2 : ℚ_[2]) ^ N * q i‖ ≤ 1 := by
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (∑ i, ‖q i‖) (by norm_num : (1 : ℝ) < 2)
  refine ⟨N, fun i => ?_⟩
  have hi : ‖q i‖ ≤ ∑ i, ‖q i‖ :=
    Finset.single_le_sum (f := fun i => ‖q i‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ i)
  rw [norm_mul, norm_two_pow_eq]
  calc (2 : ℝ)⁻¹ ^ N * ‖q i‖ ≤ (2 : ℝ)⁻¹ ^ N * 2 ^ N := by gcongr; linarith
    _ = 1 := by rw [← mul_pow]; norm_num

variable {X : Type} [AddCommGroup X] [Module ℚ_[2] X] [FiniteDimensional ℚ_[2] X]

theorem exists_lattice_basis (Λ : Set X) (h0 : (0 : X) ∈ Λ)
    (hadd : ∀ x ∈ Λ, ∀ y ∈ Λ, x + y ∈ Λ)
    (hsmul : ∀ q : ℚ_[2], ‖q‖ ≤ 1 → ∀ x ∈ Λ, q • x ∈ Λ)
    (hbdd : ∀ ℓ : X →ₗ[ℚ_[2]] ℚ_[2], ∃ N : ℝ, ∀ x ∈ Λ, ‖ℓ x‖ ≤ N)
    (habs : ∀ x, ∃ k : ℕ, (2 : ℚ_[2]) ^ k • x ∈ Λ) :
    ∃ (m : ℕ) (κ : Fin m → X), (∀ j, κ j ∈ Λ) ∧ LinearIndependent ℚ_[2] κ ∧
      (∀ x ∈ Λ, ∃ t : Fin m → ℚ_[2], (∀ j, ‖t j‖ ≤ 1) ∧ x = ∑ j, t j • κ j) ∧
      ∀ x, ∃ q : Fin m → ℚ_[2], x = ∑ j, q j • κ j := by
  classical
  have h2 : (2 : ℚ_[2]) ≠ 0 := two_ne_zero
  set d := Module.finrank ℚ_[2] X
  let b := Module.finBasis ℚ_[2] X
  choose N hN using fun i => hbdd (b.coord i)
  obtain ⟨K, hK⟩ := pow_unbounded_of_one_lt (∑ i, |N i|) (by norm_num : (1 : ℝ) < 2)
  have hcoord : ∀ x ∈ Λ, ∀ i, ‖b.equivFun x i‖ ≤ 2 ^ K := by
    intro x hx i
    have h1 := hN i x hx
    have h2 : N i ≤ ∑ i, |N i| := (le_abs_self _).trans
      (Finset.single_le_sum (f := fun i => |N i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i))
    rw [Module.Basis.coord_apply] at h1
    rw [Module.Basis.equivFun_apply]
    linarith
  set c : ℚ_[2] := ((2 : ℚ_[2]) ^ K)⁻¹
  have hc : c ≠ 0 := inv_ne_zero (pow_ne_zero _ h2)
  let ψ : (Fin d → ℤ_[2]) →+ X :=
    { toFun := fun v => b.equivFun.symm fun i => c * (v i : ℚ_[2])
      map_zero' := by simp
      map_add' := fun v w => by
        rw [← map_add]
        congr 1
        funext i
        simp [mul_add] }
  have hψ : ∀ v, ψ v = b.equivFun.symm fun i => c * (v i : ℚ_[2]) := fun _ => rfl
  have hψsmul : ∀ (t : ℤ_[2]) v, ψ (t • v) = (t : ℚ_[2]) • ψ v := by
    intro t v
    rw [hψ, hψ, ← map_smul]
    congr 1
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, PadicInt.coe_mul]
    ring
  have hψinj : ∀ v, ψ v = 0 → v = 0 := by
    intro v hv
    rw [hψ, LinearEquiv.map_eq_zero_iff] at hv
    funext i
    have := congr_fun hv i
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hc
    · exact Subtype.ext h
  let Λ0 : Submodule ℤ_[2] (Fin d → ℤ_[2]) :=
    { carrier := {v | ψ v ∈ Λ}
      add_mem' := fun {v w} hv hw => by
        change ψ (v + w) ∈ Λ
        rw [map_add]
        exact hadd _ hv _ hw
      zero_mem' := by
        change ψ 0 ∈ Λ
        rw [map_zero]
        exact h0
      smul_mem' := fun t v hv => by
        change ψ (t • v) ∈ Λ
        rw [hψsmul]
        exact hsmul _ (PadicInt.norm_le_one t) _ hv }
  obtain ⟨m, β⟩ := Submodule.basisOfPid (Pi.basisFun ℤ_[2] (Fin d)) Λ0
  let κ : Fin m → X := fun j => ψ (β j : Fin d → ℤ_[2])
  have hκ : ∀ j, κ j ∈ Λ := fun j => (β j).2
  have hsum : ∀ t : Fin m → ℤ_[2],
      ψ (∑ j, t j • (β j : Fin d → ℤ_[2])) = ∑ j, (t j : ℚ_[2]) • κ j := by
    intro t
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ => hψsmul _ _
  have hexp : ∀ x ∈ Λ, ∃ t : Fin m → ℚ_[2], (∀ j, ‖t j‖ ≤ 1) ∧ x = ∑ j, t j • κ j := by
    intro x hx
    let γ : Fin d → ℤ_[2] := fun i => Padic.lift ((2 : ℚ_[2]) ^ K * b.equivFun x i) (by
      rw [norm_mul, norm_two_pow_eq]
      calc (2 : ℝ)⁻¹ ^ K * ‖b.equivFun x i‖ ≤ (2 : ℝ)⁻¹ ^ K * 2 ^ K := by
            gcongr
            exact hcoord x hx i
        _ = 1 := by rw [← mul_pow]; norm_num)
    have hγ : ψ γ = x := by
      rw [hψ]
      conv_rhs => rw [← b.equivFun.symm_apply_apply x]
      congr 1
      funext i
      change c * ((2 : ℚ_[2]) ^ K * b.equivFun x i) = _
      rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ h2), one_mul]
    have hγΛ : γ ∈ Λ0 := by
      change ψ γ ∈ Λ
      rw [hγ]
      exact hx
    refine ⟨fun j => (β.repr ⟨γ, hγΛ⟩ j : ℚ_[2]), fun j => PadicInt.norm_le_one _, ?_⟩
    have e := congrArg Subtype.val (β.sum_repr ⟨γ, hγΛ⟩)
    rw [Submodule.coe_sum] at e
    simp only [Submodule.coe_smul] at e
    calc x = ψ γ := hγ.symm
      _ = ψ (∑ j, β.repr ⟨γ, hγΛ⟩ j • (β j : Fin d → ℤ_[2])) := by rw [e]
      _ = _ := hsum fun j => β.repr ⟨γ, hγΛ⟩ j
  have hli : LinearIndependent ℚ_[2] κ := by
    rw [Fintype.linearIndependent_iff]
    intro q hq j
    obtain ⟨M, hM⟩ := exists_pow_mul_le_one q
    let t : Fin m → ℤ_[2] := fun j => ⟨(2 : ℚ_[2]) ^ M * q j, hM j⟩
    have ht : ∑ j, (t j : ℚ_[2]) • κ j = 0 := by
      have : ∑ j, (t j : ℚ_[2]) • κ j = (2 : ℚ_[2]) ^ M • ∑ j, q j • κ j := by
        rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun j _ => by
          change ((2 : ℚ_[2]) ^ M * q j) • κ j = _
          rw [mul_smul]
      rw [this, hq, smul_zero]
    rw [← hsum t] at ht
    have h1 := hψinj _ ht
    have h3 : ∑ j, t j • β j = 0 := by
      apply Subtype.ext
      rw [Submodule.coe_sum]
      simp only [Submodule.coe_smul]
      exact h1
    have h4 := Fintype.linearIndependent_iff.1 β.linearIndependent t h3 j
    have h5 : (2 : ℚ_[2]) ^ M * q j = 0 := congrArg Subtype.val h4
    rcases mul_eq_zero.1 h5 with h | h
    · exact absurd h (pow_ne_zero _ h2)
    · exact h
  refine ⟨m, κ, hκ, hli, hexp, fun x => ?_⟩
  obtain ⟨k, hk⟩ := habs x
  obtain ⟨t, -, ht⟩ := hexp _ hk
  refine ⟨fun j => ((2 : ℚ_[2]) ^ k)⁻¹ * t j, ?_⟩
  have e : x = ((2 : ℚ_[2]) ^ k)⁻¹ • ((2 : ℚ_[2]) ^ k • x) := by
    rw [smul_smul, inv_mul_cancel₀ (pow_ne_zero _ h2), one_smul]
  rw [e, ht, Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [smul_smul]

end B0198.Criteria
