module

public import B0191.Hyperlinear.UnitaryModels
public import Mathlib.Analysis.Matrix.Order

@[expose] public section

namespace B0191

noncomputable section

open scoped ComplexOrder

variable {G : Type} [Group G] {d : ℕ}

def conjugationMean (S : Finset G) (U : G → UnitaryMatrix d) :
    ℕ → G → ComplexMatrix d →ₗ[ℂ] ComplexMatrix d
  | 0, g =>
    { toFun := fun x => (U g).val * x * ((U g)⁻¹).val
      map_add' := by intros; simp only [mul_add, add_mul]
      map_smul' := by
        intros
        simp only [mul_smul_comm, smul_mul_assoc, RingHom.id_apply] }
  | m + 1, g => (S.card : ℂ)⁻¹ • ∑ s ∈ S, conjugationMean S U m (g * s)

variable (S : Finset G) (U : G → UnitaryMatrix d)

theorem conjugationMean_zero (g : G) (x : ComplexMatrix d) :
    conjugationMean S U 0 g x = (U g).val * x * ((U g)⁻¹).val := rfl

theorem conjugationMean_succ (m : ℕ) (g : G) (x : ComplexMatrix d) :
    conjugationMean S U (m + 1) g x =
      (S.card : ℂ)⁻¹ • ∑ s ∈ S, conjugationMean S U m (g * s) x := by
  rw [conjugationMean, LinearMap.smul_apply, LinearMap.sum_apply]

theorem conjugationMean_posSemidef (m : ℕ) (g : G) {x : ComplexMatrix d}
    (hx : x.PosSemidef) : (conjugationMean S U m g x).PosSemidef := by
  induction m generalizing g with
  | zero => exact hx.mul_mul_conjTranspose_same (U g).val
  | succ m ih =>
    rw [conjugationMean_succ]
    have hn : (0 : ℂ) ≤ (S.card : ℂ)⁻¹ := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.zero_le_real]
      positivity
    exact (Matrix.posSemidef_sum S (fun s _ => ih (g * s))).smul hn

variable (hs : S.Nonempty)

include hs

theorem conjugationMean_one (m : ℕ) (g : G) : conjugationMean S U m g 1 = 1 := by
  induction m generalizing g with
  | zero =>
    rw [conjugationMean_zero, mul_one]
    exact (U g).property.2
  | succ m ih =>
    have hc : (S.card : ℂ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr hs).ne'
    rw [conjugationMean_succ]
    simp only [ih, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
      inv_mul_cancel₀ hc, one_smul]

theorem conjugationMean_trace (m : ℕ) (g : G) (x : ComplexMatrix d) :
    (conjugationMean S U m g x).trace = x.trace := by
  induction m generalizing g with
  | zero =>
    rw [conjugationMean_zero, Matrix.trace_mul_comm, ← mul_assoc,
      show ((U g)⁻¹).val * (U g).val = 1 from (U g).property.1, one_mul]
  | succ m ih =>
    have hc : (S.card : ℂ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr hs).ne'
    rw [conjugationMean_succ, Matrix.trace_smul, Matrix.trace_sum]
    simp only [ih, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
      inv_mul_cancel₀ hc, one_smul]

theorem conjugationMean_projection (m : ℕ) (g : G) {p : ComplexMatrix d}
    (hp : star p = p) (hp' : p * p = p) :
    (conjugationMean S U m g p).PosSemidef ∧
      (1 - conjugationMean S U m g p).PosSemidef ∧
      (conjugationMean S U m g p).trace = p.trace := by
  have he (x : ComplexMatrix d) (h : star x = x) (h' : x * x = x) : x.PosSemidef := by
    have hh : (star x * x).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self x
    rwa [h, h'] at hh
  refine ⟨conjugationMean_posSemidef S U m g (he p hp hp'), ?_,
    conjugationMean_trace S U hs m g p⟩
  rw [← conjugationMean_one S U hs m g, ← map_sub]
  exact conjugationMean_posSemidef S U m g (he _ (by rw [star_sub, star_one, hp])
    (by rw [sub_mul, one_mul, mul_sub, mul_one, hp', sub_self, sub_zero]))

end

end B0191
