module

public import B0191.Hyperlinear.CompressionEnergy

@[expose] public section

namespace B0191

noncomputable section

open scoped ComplexOrder

variable {d : ℕ} {x r : ComplexMatrix d}

theorem matrixVector_cfc_sq (hx : x.IsHermitian) (g : ℝ → ℝ) :
    ‖matrixVector (cfc g x)‖ ^ 2 = (∑ i, g (hx.eigenvalues i) ^ 2) / d := by
  have hh : star (cfc g x) = cfc g x := cfc_predicate g x
  rw [← normalizedTrace_star_mul, hh, ← cfc_mul g g x (x.finite_real_spectrum.continuousOn _)
    (x.finite_real_spectrum.continuousOn _)]
  rw [normalizedTrace, Spectral.cfc_eq_conj hx, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
    Matrix.mem_unitaryGroup_iff'.mp hx.eigenvectorUnitary.2, Matrix.one_mul,
    Matrix.trace_diagonal, Complex.re_sum]
  simp [sq]

theorem mul_cfc_eq (hx : x.IsHermitian) (g : ℝ → ℝ) :
    x * cfc g x = cfc (fun t => t * g t) x := by
  have h := cfc_mul (fun t : ℝ => t) g x (x.finite_real_spectrum.continuousOn _)
    (x.finite_real_spectrum.continuousOn _)
  rw [cfc_id' ℝ x hx.isSelfAdjoint] at h
  exact h.symm

theorem mul_cut_eq (hx : x.IsHermitian) (hr : r * x = x) {s : ℝ} (hs : 0 < s) :
    r * cfc ((Set.Ici s).indicator 1) x = cfc ((Set.Ici s).indicator 1) x := by
  let g := (Set.Ici s).indicator (1 : ℝ → ℝ)
  let f (t : ℝ) := g t / t
  have he : x * cfc f x = cfc g x := by
    rw [mul_cfc_eq hx]
    congr 1
    funext t
    by_cases h : t = 0
    · simp [h, g, hs.not_ge]
    exact mul_div_cancel₀ _ h
  change r * cfc g x = cfc g x
  rw [← he, ← mul_assoc, hr]

theorem high_cut_bound (hx : x.IsHermitian) {s : ℝ} (hs : 15 / 16 < s) :
    let q := cfc ((Set.Ici s).indicator 1) x
    7 / 8 * ‖matrixVector q‖ ^ 2 ≤ ‖matrixVector (x * q)‖ ^ 2 := by
  dsimp only
  rw [mul_cfc_eq hx, matrixVector_cfc_sq hx, matrixVector_cfc_sq hx, ← mul_div_assoc,
    Finset.mul_sum]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => ?_) (Nat.cast_nonneg _)
  rw [Spectral.indicator_Ici_apply]
  split_ifs with h
  · rw [mul_one, one_pow, mul_one]
    nlinarith
  · simp

theorem exists_high_cut {G : Type} (S : Finset G) (U : G → UnitaryMatrix d)
    {R : ComplexMatrix d} (hr : star r = r) (hr' : r * r = r) (hs : star R = R) :
    ∃ s ∈ Set.Ioc (15 / 16 : ℝ) (31 / 32),
      let q := cfc ((Set.Ici s).indicator 1) (r * R * r)
      star q = q ∧ q * q = q ∧ r * q = q ∧
        7 / 8 * ‖matrixVector q‖ ^ 2 ≤ ‖matrixVector (R * q)‖ ^ 2 ∧
        commutatorEnergy S U q ≤ 16 * Real.sqrt (commutatorEnergy S U (r * R * r)) := by
  let Y := r * R * r
  have hy : Y.IsHermitian := by
    change star (r * R * r) = r * R * r
    rw [star_mul, star_mul, hr, hs, mul_assoc]
  have hry : r * Y = Y := by unfold Y; rw [← mul_assoc, ← mul_assoc, hr']
  obtain ⟨s, ht, he⟩ := Spectral.exists_commutatorEnergy_cfc_indicator_le
    (u := fun g : S => (U g).val) (fun g => (U g).property) hy
    (show (15 : ℝ) / 16 < 31 / 32 by norm_num)
  have hq := Spectral.cut_projection Y s
  have hm := mul_cut_eq hy hry (show 0 < s by linarith [ht.1])
  refine ⟨s, ht, hq.1, hq.2, hm, (high_cut_bound hy ht.1).trans ?_, ?_⟩
  · change ‖matrixVector (r * R * r * cfc ((Set.Ici s).indicator 1) Y)‖ ^ 2 ≤ _
    rw [mul_assoc, hm, mul_assoc]
    exact matrixVector_contraction (projection_contraction hr hr') _
  · rw [commutatorEnergy_eq, commutatorEnergy_eq]
    exact he.trans_eq (by unfold Y; ring)

end

end B0191
