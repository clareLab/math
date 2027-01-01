module

public import B0191.Hyperlinear.SpectralCut
public import B0191.Hyperlinear.ProjectionBounds

@[expose] public section

namespace B0191

noncomputable section

open scoped InnerProductSpace ComplexOrder

variable {G : Type} {d : ℕ}

theorem matrixVector_sq_eq (x : ComplexMatrix d) :
    ‖matrixVector x‖ ^ 2 = Spectral.hilbertSchmidtSq x / d := by
  simp only [matrixVector_norm_sq, Spectral.hilbertSchmidtSq, Complex.sq_norm]

theorem matrixVector_projection_sq {p : ComplexMatrix d} (hp : star p = p)
    (hp' : p * p = p) : ‖matrixVector p‖ ^ 2 = p.trace.re / d := by
  rw [matrixVector_sq_eq, Spectral.hilbertSchmidtSq_eq_trace, ← Matrix.star_eq_conjTranspose,
    hp, hp']

theorem projection_sq_sub_le {p q : ComplexMatrix d} (hp : star p = p)
    (hp' : p * p = p) (hq : star q = q) (hq' : q * q = q) :
    ‖matrixVector p‖ ^ 2 - ‖matrixVector q‖ ^ 2 ≤ ‖matrixVector (p - q)‖ ^ 2 := by
  have he : ‖matrixVector (q * p - q)‖ ^ 2 =
      ‖matrixVector q‖ ^ 2 - (q * p).trace.re / d := by
    rw [matrixVector_sq_eq, Spectral.hilbertSchmidtSq_eq_trace, ← Matrix.star_eq_conjTranspose,
      star_sub, star_mul, hq, hp, sub_mul, mul_sub, mul_sub, ← mul_assoc (p * q) q p,
      mul_assoc p q q, hq', ← mul_assoc q q p, hq', Matrix.trace_sub,
      Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_mul_comm (p * q) p,
      ← mul_assoc p p q, hp', Matrix.trace_mul_comm p q]
    simp only [matrixVector_projection_sq hq hq',
      Complex.sub_re]
    ring
  have hf : ‖matrixVector (p - q)‖ ^ 2 =
      ‖matrixVector p‖ ^ 2 + ‖matrixVector q‖ ^ 2 - 2 * ((q * p).trace.re / d) := by
    rw [matrixVector_sq_eq, Spectral.hilbertSchmidtSq_eq_trace, ← Matrix.star_eq_conjTranspose,
      star_sub, hp, hq, sub_mul, mul_sub, mul_sub, hp', hq',
      Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_mul_comm p q,
      matrixVector_projection_sq hq hq', matrixVector_projection_sq hp hp']
    simp only [Complex.sub_re]
    ring
  linarith [sq_nonneg ‖matrixVector (q * p - q)‖]

theorem commutatorEnergy_eq (S : Finset G) (U : G → UnitaryMatrix d) (x : ComplexMatrix d) :
    commutatorEnergy S U x = Spectral.commutatorEnergy (fun g : S => (U g).val) x := by
  unfold commutatorEnergy Spectral.commutatorEnergy
  simp only [matrixVector_sq_eq, ← Finset.sum_div, Fintype.card_fin, Fintype.card_coe]
  rw [← Finset.sum_attach S (fun g => Spectral.hilbertSchmidtSq
    ((U g).val * x - x * (U g).val))]
  simp only [div_eq_mul_inv, mul_inv_rev, mul_assoc]
  rfl

theorem exists_cut_energy (S : Finset G) (U : G → UnitaryMatrix d)
    {z p : ComplexMatrix d} (hz : z.PosSemidef) (ht : z.trace = p.trace)
    (hp : star p = p) (hp' : p * p = p) {α : ℝ} (hα : 0 < α)
    (he : commutatorEnergy S U z ≤ α ^ 2 / 36 * ‖matrixVector p‖ ^ 2) :
    ∃ f : ComplexMatrix d, star f = f ∧ f * f = f ∧
      ‖matrixVector (f - p)‖ ^ 2 ≤ 9 * ‖matrixVector (p - z)‖ ^ 2 ∧
      commutatorEnergy S U f ≤ α * ‖matrixVector p‖ ^ 2 := by
  obtain ⟨s, hs, hb⟩ := Spectral.exists_sum_commutatorEnergy_cfc_indicator_le
    (u := fun g : S => (U g).val) (fun g => (U g).property) (x := fun _ : Unit => z)
    (fun _ => hz) (show (0 : ℝ) < 1 / 3 by norm_num) (show (1 : ℝ) / 3 < 2 / 3 by norm_num)
  let f := cfc ((Set.Ici s).indicator 1) z
  have hf := Spectral.cut_projection z s
  refine ⟨f, hf.1, hf.2, ?_, ?_⟩
  · rw [matrixVector_sub p z, norm_sub_rev, ← matrixVector_sub, matrixVector_sq_eq,
      matrixVector_sq_eq, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (Spectral.hilbertSchmidtSq_cut_sub_le hz.1 hp hp' hs)
      (Nat.cast_nonneg _)
  · simp only [Fintype.sum_unique, Fintype.card_fin, ht, ← commutatorEnergy_eq,
      ← matrixVector_projection_sq hp hp'] at hb
    refine hb.trans ?_
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2 / 3 - 1 / 3)]
    apply Real.sqrt_le_iff.mpr
    refine ⟨mul_nonneg (by positivity) (by norm_num), ?_⟩
    refine (mul_le_mul_of_nonneg_left he (by positivity :
      0 ≤ ‖matrixVector p‖ ^ 2 / (2 * (1 / 3)))).trans ?_
    calc
      _ = (1 / 24 : ℝ) * (α * ‖matrixVector p‖ ^ 2) ^ 2 := by ring
      _ ≤ (1 / 9 : ℝ) * (α * ‖matrixVector p‖ ^ 2) ^ 2 := by gcongr; norm_num
      _ = _ := by ring

end

end B0191
