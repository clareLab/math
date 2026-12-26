module

public import B0139.Commutant.Semistable

@[expose] public section

namespace B0139

open Module Finset LinearMap

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  {h : ℕ}

theorem spectralGap_projection_bound (U : Fin h → V ≃ₗᵢ[ℂ] V) {κ : ℝ} (hh : 0 < h)
    (hκ : 0 < κ) (hG : HasSpectralGap U κ) (K : Submodule ℂ V) {Z : V →ₗ[ℂ] V}
    (hZ : IsCommutantProjection U (projectionOnto K) Z) :
    κ * h * hilbertSchmidtNormSq (projectionOnto K - Z) ≤ mapDefect U K := by
  obtain ⟨Z', hZ', hle⟩ := hG (projectionOnto K)
  have h1 := hZ.norm_sq_sub_le hZ'
  have hh' : (0 : ℝ) < h := by exact_mod_cast hh
  have h2 : ∑ j, hilbertSchmidtNormSq (commutator (U j) (projectionOnto K)) ≤ mapDefect U K :=
    Finset.sum_le_sum fun j _ => hilbertSchmidtNormSq_commutator_projectionOnto (U j) K
  have h3 := mul_le_mul_of_nonneg_left hle hh'.le
  have e : (h : ℝ) * ((1 / h) * ∑ j, hilbertSchmidtNormSq (commutator (U j) (projectionOnto K)))
      = ∑ j, hilbertSchmidtNormSq (commutator (U j) (projectionOnto K)) := by
    field_simp
  rw [e] at h3
  have h4 : κ * h * hilbertSchmidtNormSq (projectionOnto K - Z) ≤
      κ * h * hilbertSchmidtNormSq (projectionOnto K - Z') :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  linarith

theorem semistable_mapDefect (U : Fin h → V ≃ₗᵢ[ℂ] V) {κ : ℝ} (hh : 0 < h) (hκ : 0 < κ)
    (hG : HasSpectralGap U κ) (W : Submodule ℂ V)
    (hss : ∀ Y, IsInvariantUnder U Y →
      finrank ℂ V * finrank ℂ ↥(W ⊓ Y) ≤ finrank ℂ W * finrank ℂ Y) :
    κ * h * finrank ℂ W * ((finrank ℂ V : ℝ) - finrank ℂ W) ≤ finrank ℂ V * mapDefect U W := by
  have hD := mapDefect_nonneg U W
  have hwle : finrank ℂ W ≤ finrank ℂ V := Submodule.finrank_le W
  have hh' : (0 : ℝ) < h := by exact_mod_cast hh
  by_cases hw0 : finrank ℂ W = 0
  · rw [hw0, Nat.cast_zero, mul_zero, zero_mul]
    positivity
  by_cases hwN : finrank ℂ W = finrank ℂ V
  · rw [hwN, sub_self, mul_zero]
    positivity
  have hw1 : 1 ≤ finrank ℂ W := Nat.one_le_iff_ne_zero.2 hw0
  have hN : 0 < finrank ℂ V := by omega
  have hN0 : (0 : ℝ) < finrank ℂ V := by exact_mod_cast hN
  have hw0' : (0 : ℝ) < finrank ℂ W := by exact_mod_cast hw1
  obtain ⟨c, hcdef⟩ : ∃ c : Fin (finrank ℂ W) → V,
      c = fun a => ((stdOrthonormalBasis ℂ W a : W) : V) := ⟨_, rfl⟩
  have hc : Orthonormal ℂ c := by
    rw [hcdef]
    exact (stdOrthonormalBasis ℂ W).orthonormal.comp_linearIsometry W.subtypeₗᵢ
  have hcW : ∀ a, c a ∈ W := fun a => by rw [hcdef]; exact (stdOrthonormalBasis ℂ W a).2
  set e := stdOrthonormalBasis ℂ V
  obtain ⟨m, hm, hlow⟩ := gram_lower_bound U hN hc hcW hss e
  set L : (V ≃ₗ[ℂ] V) → ℝ := fun g => Real.log (gramDeterminant (fun a => g (c a))) -
    ((finrank ℂ W : ℝ) / finrank ℂ V) * Real.log (gramDeterminant (fun i => g (e i))) with hL
  have hLlow : ∀ g : V ≃ₗ[ℂ] V, (∀ j v, U j (g v) = g (U j v)) → Real.log m ≤ L g := by
    intro g hg
    have := (hlow g hg).2.2
    rw [hL]
    linarith
  have hKw : ∀ g : V ≃ₗ[ℂ] V, finrank ℂ ↥(W.map (g : V →ₗ[ℂ] V)) = finrank ℂ W :=
    fun g => LinearEquiv.finrank_map_eq g W
  have hstep : ∀ g : V ≃ₗ[ℂ] V, (∀ j v, U j (g v) = g (U j v)) → ∀ Z : V →ₗ[ℂ] V,
      IsCommutantProjection U (projectionOnto (W.map (g : V →ₗ[ℂ] V))) Z →
      κ * h * ((finrank ℂ W : ℝ) * (finrank ℂ V - finrank ℂ W) / finrank ℂ V -
          hilbertSchmidtNormSq (deviation (W.map (g : V →ₗ[ℂ] V)) Z)) ≤ mapDefect U W ∧
      ∃ g' : V ≃ₗ[ℂ] V, (∀ j v, U j (g' v) = g' (U j v)) ∧
        L g' ≤ L g - hilbertSchmidtNormSq (deviation (W.map (g : V →ₗ[ℂ] V)) Z) /
          (4 * (finrank ℂ W : ℝ) ^ 2) := by
    intro g hg Z hZ
    set K := W.map (g : V →ₗ[ℂ] V)
    obtain ⟨f1, f2, f3, f4, f5, f6⟩ := hZ.facts hN
    rw [hKw g] at f1 f2
    refine ⟨?_, ?_⟩
    · have hb := spectralGap_projection_bound U hh hκ hG K hZ
      rw [f1, mapDefect_map g hg W] at hb
      exact hb
    · have hSsym : (deviation K Z).IsSymmetric := by
        intro x y
        rw [← LinearMap.adjoint_inner_right, f5]
      have hK1 : 1 ≤ finrank ℂ K := by rw [hKw g]; exact hw1
      have hsw : hilbertSchmidtNormSq (deviation K Z) ≤ finrank ℂ K := by
        rw [hKw g]; exact f2
      obtain ⟨E, hEc, hEu, hEk⟩ := exists_descent U hSsym f6 K hK1 f3 f4 hsw
      refine ⟨g.trans E, fun j v => ?_, ?_⟩
      · rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, hEc, hg]
      · have hge : gramDeterminant (fun i => (g.trans E) (e i)) =
            gramDeterminant (fun i => g (e i)) := hEu (fun i => g (e i))
        have hgc := hEk (fun a => g (c (Fin.cast (hKw g) a)))
          (fun a => Submodule.mem_map_of_mem (hcW _))
        rw [gramDeterminant_comp_cast (fun a => E (g (c a))) (hKw g),
          gramDeterminant_comp_cast (fun a => g (c a)) (hKw g), hKw g] at hgc
        have hpos := (hlow g hg).2.1
        have hpos' := (hlow (g.trans E) (fun j v => by
          rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, hEc, hg])).2.1
        set s := hilbertSchmidtNormSq (deviation K Z)
        have hs0 : 0 ≤ s := hilbertSchmidtNormSq_nonneg _
        have hr : 0 < 1 - s / (4 * (finrank ℂ W : ℝ) ^ 2) := by
          have : s / (4 * (finrank ℂ W : ℝ) ^ 2) ≤ 1 / 4 := by
            rw [div_le_iff₀ (by positivity)]
            have hw1' : (1 : ℝ) ≤ finrank ℂ W := by exact_mod_cast hw1
            nlinarith
          linarith
        have hlog : Real.log (gramDeterminant (fun a => (g.trans E) (c a))) ≤
            Real.log (gramDeterminant (fun a => g (c a))) -
              s / (4 * (finrank ℂ W : ℝ) ^ 2) := by
          have h1 : Real.log (gramDeterminant (fun a => (g.trans E) (c a))) ≤
              Real.log ((1 - s / (4 * (finrank ℂ W : ℝ) ^ 2)) *
                gramDeterminant (fun a => g (c a))) :=
            Real.log_le_log hpos' hgc
          rw [Real.log_mul hr.ne' hpos.ne'] at h1
          have h2 := Real.log_le_sub_one_of_pos hr
          linarith
        simp only [hL]
        rw [hge]
        linarith
  have hsmall : ∀ ε : ℝ, 0 < ε → ∃ g : V ≃ₗ[ℂ] V, (∀ j v, U j (g v) = g (U j v)) ∧
      ∃ Z, IsCommutantProjection U (projectionOnto (W.map (g : V →ₗ[ℂ] V))) Z ∧
        hilbertSchmidtNormSq (deviation (W.map (g : V →ₗ[ℂ] V)) Z) < ε := by
    intro ε hε
    by_contra hcon
    push Not at hcon
    have hiter : ∀ k : ℕ, ∃ g : V ≃ₗ[ℂ] V, (∀ j v, U j (g v) = g (U j v)) ∧
        L g ≤ L (LinearEquiv.refl ℂ V) - k * (ε / (4 * (finrank ℂ W : ℝ) ^ 2)) := by
      intro k
      induction k with
      | zero => exact ⟨LinearEquiv.refl ℂ V, fun j v => rfl, by simp⟩
      | succ k ih =>
        obtain ⟨g, hg, hLg⟩ := ih
        obtain ⟨Z, hZ⟩ := exists_isCommutantProjection U
          (projectionOnto (W.map (g : V →ₗ[ℂ] V)))
        obtain ⟨g', hg', hLg'⟩ := (hstep g hg Z hZ).2
        have hge := hcon g hg Z hZ
        have : ε / (4 * (finrank ℂ W : ℝ) ^ 2) ≤
            hilbertSchmidtNormSq (deviation (W.map (g : V →ₗ[ℂ] V)) Z) /
              (4 * (finrank ℂ W : ℝ) ^ 2) :=
          div_le_div_of_nonneg_right hge (by positivity)
        refine ⟨g', hg', ?_⟩
        push_cast
        linarith
    have hq : 0 < ε / (4 * (finrank ℂ W : ℝ) ^ 2) := by positivity
    obtain ⟨k, hk⟩ := exists_nat_gt ((L (LinearEquiv.refl ℂ V) - Real.log m) /
      (ε / (4 * (finrank ℂ W : ℝ) ^ 2)))
    obtain ⟨g, hg, hLg⟩ := hiter k
    have := hLlow g hg
    rw [div_lt_iff₀ hq] at hk
    linarith
  have hbound : ∀ ε : ℝ, 0 < ε → κ * h * ((finrank ℂ W : ℝ) * (finrank ℂ V - finrank ℂ W) /
      finrank ℂ V - ε) ≤ mapDefect U W := by
    intro ε hε
    obtain ⟨g, hg, Z, hZ, hlt⟩ := hsmall ε hε
    have := (hstep g hg Z hZ).1
    have hκh : 0 ≤ κ * h := by positivity
    nlinarith
  have hfin : κ * h * ((finrank ℂ W : ℝ) * (finrank ℂ V - finrank ℂ W) / finrank ℂ V) ≤
      mapDefect U W := by
    by_contra hcon
    push Not at hcon
    have hκh : 0 < κ * h := by positivity
    set δ := κ * h * ((finrank ℂ W : ℝ) * (finrank ℂ V - finrank ℂ W) / finrank ℂ V) -
      mapDefect U W
    have hδ : 0 < δ := by linarith
    have := hbound (δ / (2 * (κ * h))) (by positivity)
    have e : κ * h * (δ / (2 * (κ * h))) = δ / 2 := by field_simp
    nlinarith
  have e : κ * h * finrank ℂ W * ((finrank ℂ V : ℝ) - finrank ℂ W) =
      finrank ℂ V * (κ * h * ((finrank ℂ W : ℝ) * (finrank ℂ V - finrank ℂ W) /
        finrank ℂ V)) := by
    field_simp
  rw [e]
  exact mul_le_mul_of_nonneg_left hfin hN0.le

end B0139
