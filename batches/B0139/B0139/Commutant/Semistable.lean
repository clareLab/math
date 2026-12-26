module

public import B0139.Commutant.Scaling

@[expose] public section

namespace B0139

open Module Finset LinearMap
open scoped ComplexConjugate

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  {h : ℕ}

omit [FiniteDimensional ℂ V] in
theorem gramDeterminant_comp_cast {m m' : ℕ} (v : Fin m → V) (hm : m' = m) :
    gramDeterminant (fun a : Fin m' => v (Fin.cast hm a)) = gramDeterminant v := by
  subst hm
  rfl

theorem gram_lower_bound (U : Fin h → V ≃ₗᵢ[ℂ] V) (hN : 0 < finrank ℂ V) {W : Submodule ℂ V}
    {w : ℕ} {c : Fin w → V} (hc : Orthonormal ℂ c) (hcW : ∀ a, c a ∈ W)
    (hss : ∀ Y, IsInvariantUnder U Y → finrank ℂ V * finrank ℂ ↥(W ⊓ Y) ≤ w * finrank ℂ Y)
    (e : OrthonormalBasis (Fin (finrank ℂ V)) ℂ V) :
    ∃ m : ℝ, 0 < m ∧ ∀ g : V ≃ₗ[ℂ] V, (∀ j v, U j (g v) = g (U j v)) →
      0 < gramDeterminant (fun i => g (e i)) ∧ 0 < gramDeterminant (fun a => g (c a)) ∧
      Real.log m + ((w : ℝ) / finrank ℂ V) * Real.log (gramDeterminant (fun i => g (e i))) ≤
        Real.log (gramDeterminant (fun a => g (c a))) := by
  classical
  have hN0 : (0 : ℝ) < finrank ℂ V := by exact_mod_cast hN
  obtain ⟨m, hm, hmb⟩ := exists_admissibleMinorSum_lower_bound U rfl hc hcW hss
  refine ⟨m, hm, fun g hg => ?_⟩
  set H : V →ₗ[ℂ] V := LinearMap.adjoint (g : V →ₗ[ℂ] V) ∘ₗ (g : V →ₗ[ℂ] V) with hHdef
  have hHg : ∀ x y, inner ℂ (g x) (g y) = inner ℂ x (H y) := by
    intro x y
    rw [hHdef, LinearMap.comp_apply, LinearMap.adjoint_inner_right]
    rfl
  have hH : H.IsSymmetric := by
    intro x y
    rw [← hHg, ← inner_conj_symm (H x) y, ← hHg, inner_conj_symm]
  have hgc : IsCommuting U (g : V →ₗ[ℂ] V) := fun j v => hg j v
  have hHc : ∀ j v, H (U j v) = U j (H v) := fun j v => (hgc.adjoint.comp hgc j v).symm
  obtain ⟨φ0, hφ0⟩ : ∃ φ0 : OrthonormalBasis (Fin (finrank ℂ V)) ℂ V,
      ∀ k, H (φ0 k) = (hH.eigenvalues rfl k : ℂ) • φ0 k :=
    ⟨hH.eigenvectorBasis rfl, fun k => hH.apply_eigenvectorBasis rfl k⟩
  obtain ⟨σ0, hσ0def⟩ : ∃ σ0 : Fin (finrank ℂ V) → ℝ, σ0 = hH.eigenvalues rfl := ⟨_, rfl⟩
  rw [← hσ0def] at hφ0
  have hσ0 : ∀ k, 0 < σ0 k := by
    intro k
    have h1 : ‖g (φ0 k)‖ ^ 2 = σ0 k := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ), hHg, hφ0, inner_smul_right,
        inner_basis_eq_ite φ0 k k, ite_eq_left rfl, mul_one]
      simp
    have h2 : g (φ0 k) ≠ 0 := by
      intro h0
      have : φ0 k = 0 := g.injective (by rw [h0, map_zero])
      exact (φ0.orthonormal.ne_zero k) this
    have h3 : σ0 k = ‖g (φ0 k)‖ ^ 2 := h1.symm
    rw [h3]
    positivity
  obtain ⟨τ, hmono⟩ : ∃ τ : Equiv.Perm (Fin (finrank ℂ V)), Monotone ((fun k => -σ0 k) ∘ τ) :=
    ⟨_, Tuple.monotone_sort (fun k => -σ0 k)⟩
  obtain ⟨φ, hφdef⟩ : ∃ φ : Fin (finrank ℂ V) → V, φ = fun i => φ0 (τ i) := ⟨_, rfl⟩
  obtain ⟨σ, hσdef⟩ : ∃ σ : Fin (finrank ℂ V) → ℝ, σ = fun i => σ0 (τ i) := ⟨_, rfl⟩
  have hσanti : Antitone σ := fun a b' hab => by
    have := hmono hab
    simp only [Function.comp_apply] at this
    rw [hσdef]
    exact neg_le_neg_iff.1 this
  have hσpos : ∀ i, 0 < σ i := fun i => by rw [hσdef]; exact hσ0 _
  have hφ : ∀ i, H (φ i) = (σ i : ℂ) • φ i := fun i => by rw [hφdef, hσdef]; exact hφ0 _
  have hφo : Orthonormal ℂ φ := by rw [hφdef]; exact φ0.orthonormal.comp τ τ.injective
  obtain ⟨b, hb⟩ : ∃ b : OrthonormalBasis (Fin (finrank ℂ V)) ℂ V, ∀ i, b i = φ i :=
    ⟨frameBasis hφo rfl, frameBasis_apply hφo rfl⟩
  set Ns : Finset ℕ := (Finset.range (finrank ℂ V + 1)).filter fun n' =>
    ∃ n, ∃ h1 : n + 1 < finrank ℂ V,
    n' = n + 1 ∧ σ ⟨n + 1, h1⟩ ≠ σ ⟨n, by omega⟩ with hNsdef
  have hNs : Ns ∈ (Finset.range ((finrank ℂ V) + 1)).powerset :=
    Finset.mem_powerset.2 (Finset.filter_subset _ _)
  have hflag : φ ∈ flagFrames U (finrank ℂ V) Ns := by
    refine ⟨hφo, fun n' hn' i k hi hk j => ?_⟩
    obtain ⟨n, h1, rfl, hne⟩ := (Finset.mem_filter.1 hn').2
    have hlt : σ ⟨n + 1, h1⟩ < σ ⟨n, by omega⟩ :=
      lt_of_le_of_ne (hσanti (show (⟨n, by omega⟩ : Fin (finrank ℂ V)) ≤ ⟨n + 1, h1⟩ from
        Nat.le_succ n)) hne
    have hik : σ k < σ i := by
      have a1 : σ k ≤ σ ⟨n + 1, h1⟩ := hσanti (show (⟨n + 1, h1⟩ : Fin (finrank ℂ V)) ≤ k from hk)
      have a2 : σ ⟨n, by omega⟩ ≤ σ i := hσanti (show i ≤ (⟨n, by omega⟩ : Fin (finrank ℂ V)) from
        Nat.lt_succ_iff.1 hi)
      linarith
    exact ⟨inner_eq_zero_of_commute (A := (U j).toLinearEquiv.toLinearMap) hH (hHc j)
        (hφ k) (hφ i) hik.ne,
      inner_eq_zero_of_commute (A := (U j).toLinearEquiv.toLinearMap) hH (hHc j)
        (hφ i) (hφ k) hik.ne'⟩
  have hexp : ∀ x y, inner ℂ (g x) (g y) =
      ∑ i, (σ i : ℂ) * (conj (inner ℂ (φ i) x) * inner ℂ (φ i) y) := by
    intro x y
    rw [hHg, ← b.sum_inner_mul_inner x (H y)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hb, ← hH, hφ, inner_smul_left, Complex.conj_ofReal, inner_conj_symm]
    ring
  have hGc : gramDeterminant (fun a => g (c a)) = weightedMinorSum (coordinateMatrix φ c) σ :=
    gramDeterminant_eq_weightedMinorSum φ σ _ c (fun a b' => hexp (c a) (c b'))
  have hGe : gramDeterminant (fun i => g (e i)) = ∏ i, σ i := by
    have h1 := gramDeterminant_eq_prod_mul φ σ (fun i => g (e i)) (fun i => e i)
      (fun a b' => hexp (e a) (e b'))
    have h2 := gramDeterminant_eq_prod_mul φ (fun _ => 1) (fun i => e i) (fun i => e i)
      (fun a b' => by
        have := inner_eq_sum_orthonormalBasis b (e a) (e b')
        simp only [hb] at this
        exact this)
    rw [gramDeterminant_orthonormal e.orthonormal] at h2
    simp only [Finset.prod_const_one, one_mul] at h2
    rw [h1, ← h2, mul_one]
  have hprodpos : 0 < ∏ i, σ i := Finset.prod_pos fun i _ => hσpos i
  have hlogprod : Real.log (∏ i, σ i) = ∑ i, Real.log (σ i) :=
    Real.log_prod (fun i _ => (hσpos i).ne')
  have hadm : ∀ T, IsAdmissible (finrank ℂ V) w Ns T →
      Real.exp (((w : ℝ) / (finrank ℂ V)) * ∑ i, Real.log (σ i)) ≤ ∏ i ∈ T, σ i := by
    intro T hT
    have hab := abel_admissible (fun i => Real.log (σ i))
      (fun a b' hab => Real.log_le_log (hσpos b') (hσanti hab)) T hT.1
      (fun n h1 hne => hT.2 (n + 1) (Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega),
        n, h1, rfl, fun heq => hne (by rw [heq])⟩))
    rw [← Real.exp_log (Finset.prod_pos fun i _ => hσpos i),
      Real.log_prod (fun i _ => (hσpos i).ne')]
    apply Real.exp_le_exp.2
    rw [div_mul_eq_mul_div, div_le_iff₀ hN0]
    linarith
  have hmain : Real.exp (((w : ℝ) / (finrank ℂ V)) * ∑ i, Real.log (σ i)) * m ≤
      gramDeterminant (fun a => g (c a)) := by
    rw [hGc, weightedMinorSum_eq]
    have h1 : Real.exp (((w : ℝ) / (finrank ℂ V)) * ∑ i, Real.log (σ i)) *
        admissibleMinorSum Ns c φ ≤
        ∑ T, (∏ i ∈ T, σ i) * minorWeight (coordinateMatrix φ c) T := by
      rw [admissibleMinorSum, Finset.mul_sum]
      refine Finset.sum_le_sum fun T _ => ?_
      split_ifs with hT
      · exact mul_le_mul_of_nonneg_right (hadm T hT) (minorWeight_nonneg _ _)
      · rw [mul_zero]
        exact mul_nonneg (Finset.prod_nonneg fun i _ => (hσpos i).le) (minorWeight_nonneg _ _)
    exact (mul_le_mul_of_nonneg_left (hmb Ns hNs φ hflag) (Real.exp_pos _).le).trans h1
  have hGcpos : 0 < gramDeterminant (fun a => g (c a)) :=
    lt_of_lt_of_le (mul_pos (Real.exp_pos _) hm) hmain
  refine ⟨by rw [hGe]; exact hprodpos, hGcpos, ?_⟩
  have := Real.log_le_log (mul_pos (Real.exp_pos _) hm) hmain
  rw [Real.log_mul (Real.exp_pos _).ne' hm.ne', Real.log_exp] at this
  rw [hGe, hlogprod]
  linarith

end B0139
