module

public import B0191.Hyperlinear.Cheeger
public import B0191.Hyperlinear.HilbertSchmidtSums
public import Mathlib.LinearAlgebra.Complex.Module

@[expose] public section

namespace B0191.Spectral

open Matrix

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

omit [DecidableEq κ] in
theorem hilbertSchmidtSq_add_I_smul (A B : Matrix κ κ ℂ) (h : (Aᴴ * B).trace = (Bᴴ * A).trace) :
    hilbertSchmidtSq (A + Complex.I • B) = hilbertSchmidtSq A + hilbertSchmidtSq B := by
  have hc : (Aᴴ * B).trace = star (Bᴴ * A).trace := by
    rw [← trace_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose]
  have him : (Bᴴ * A).trace.im = 0 := by
    have := congrArg Complex.im (h.symm.trans hc)
    simp only [Complex.star_def, Complex.conj_im] at this
    linarith
  rw [hilbertSchmidtSq_add, hilbertSchmidtSq_smul, conjTranspose_smul, Matrix.smul_mul,
    trace_smul]
  simp [Complex.normSq_I, him]

theorem trace_conjTranspose_commutator_mul {u : Matrix κ κ ℂ} (hu : u ∈ unitaryGroup κ ℂ)
    {a b : Matrix κ κ ℂ} (ha : aᴴ = a) (hb : bᴴ = b) :
    ((u * a - a * u)ᴴ * (u * b - b * u)).trace = ((u * b - b * u)ᴴ * (u * a - a * u)).trace := by
  have hu1 : uᴴ * u = 1 := mem_unitaryGroup_iff'.mp hu
  have hu2 : u * uᴴ = 1 := mem_unitaryGroup_iff.mp hu
  rw [conjTranspose_sub, conjTranspose_sub, conjTranspose_mul, conjTranspose_mul,
    conjTranspose_mul, conjTranspose_mul, ha, hb]
  simp only [Matrix.sub_mul, Matrix.mul_sub, trace_sub, Matrix.mul_assoc]
  have e1 : ∀ p q : Matrix κ κ ℂ, (p * (uᴴ * (u * q))).trace = (p * q).trace := fun p q => by
    rw [← Matrix.mul_assoc uᴴ u q, hu1, Matrix.one_mul]
  have e4 : ∀ p q : Matrix κ κ ℂ, (uᴴ * (p * (q * u))).trace = (p * q).trace := fun p q => by
    rw [Matrix.trace_mul_comm, Matrix.mul_assoc p, Matrix.mul_assoc q, hu2, Matrix.mul_one]
  have e2 : ∀ p q : Matrix κ κ ℂ, (p * (uᴴ * (q * u))).trace = (uᴴ * (q * (u * p))).trace :=
    fun p q => by
      rw [Matrix.trace_mul_comm, Matrix.mul_assoc, Matrix.mul_assoc]
  rw [e1, e1, e4, e4, e2 a b, e2 b a, Matrix.trace_mul_comm b a]
  ring

theorem commutatorEnergy_add_I_smul {u : ι → Matrix κ κ ℂ} (hu : ∀ j, u j ∈ unitaryGroup κ ℂ)
    {a b : Matrix κ κ ℂ} (ha : aᴴ = a) (hb : bᴴ = b) :
    commutatorEnergy u (a + Complex.I • b) = commutatorEnergy u a + commutatorEnergy u b := by
  unfold commutatorEnergy
  rw [← add_div, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show u j * (a + Complex.I • b) - (a + Complex.I • b) * u j =
      (u j * a - a * u j) + Complex.I • (u j * b - b * u j) by
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, smul_sub]
    abel]
  exact hilbertSchmidtSq_add_I_smul _ _ (trace_conjTranspose_commutator_mul (hu j) ha hb)

theorem hilbertSchmidtSq_sub_trace_smul_one {x : Matrix κ κ ℂ} (hx : x.IsHermitian) :
    hilbertSchmidtSq (x - (x.trace / Fintype.card κ) • 1) =
      ∑ k, (hx.eigenvalues k - (∑ l, hx.eigenvalues l) / Fintype.card κ) ^ 2 := by
  set μ := (∑ l, hx.eigenvalues l) / Fintype.card κ
  have htr : x.trace = ((∑ k, hx.eigenvalues k : ℝ) : ℂ) := by
    rw [hx.trace_eq_sum_eigenvalues, Complex.ofReal_sum]
    rfl
  have htr' : x.trace / (Fintype.card κ : ℂ) = ((μ : ℝ) : ℂ) := by
    rw [htr, Complex.ofReal_div, Complex.ofReal_natCast]
  have e : x - (x.trace / Fintype.card κ) • 1 = cfc (fun t => t - μ) x := by
    rw [cfc_sub (fun t => t) (fun _ => μ) x, cfc_id' ℝ x hx.isSelfAdjoint,
      cfc_const μ x hx.isSelfAdjoint, Algebra.algebraMap_eq_smul_one, ← Complex.coe_smul, htr']
  rw [e, hilbertSchmidtSq_cfc hx]

omit [DecidableEq κ] in
theorem star_trace_div_card {a : Matrix κ κ ℂ} (ha : aᴴ = a) :
    star (a.trace / (Fintype.card κ : ℂ)) = a.trace / Fintype.card κ := by
  rw [star_div₀, ← trace_conjTranspose, ha, Complex.star_def, Complex.conj_natCast]

theorem sub_trace_smul_one_conjTranspose {a : Matrix κ κ ℂ} (ha : aᴴ = a) :
    (a - (a.trace / Fintype.card κ) • 1)ᴴ = a - (a.trace / Fintype.card κ) • 1 := by
  rw [conjTranspose_sub, conjTranspose_smul, conjTranspose_one, ha, star_trace_div_card ha]

theorem sq_mul_hilbertSchmidtSq_le_commutatorEnergy_of_isHermitian {u : ι → Matrix κ κ ℂ}
    (hu : ∀ j, u j ∈ unitaryGroup κ ℂ) {c : ℝ} (hc : 0 ≤ c) (hq : ProjectionEnergyBound u c)
    {x : Matrix κ κ ℂ} (hx : x.IsHermitian) :
    c ^ 2 * (hilbertSchmidtSq (x - (x.trace / Fintype.card κ) • 1) / Fintype.card κ) ≤
      commutatorEnergy u x := by
  rw [hilbertSchmidtSq_sub_trace_smul_one hx]
  exact sq_mul_sum_sq_sub_mean_le_commutatorEnergy hu hc hq hx

theorem sq_mul_hilbertSchmidtSq_le_commutatorEnergy {u : ι → Matrix κ κ ℂ}
    (hu : ∀ j, u j ∈ unitaryGroup κ ℂ) {c : ℝ} (hc : 0 ≤ c) (hq : ProjectionEnergyBound u c)
    (x : Matrix κ κ ℂ) :
    c ^ 2 * (hilbertSchmidtSq (x - (x.trace / Fintype.card κ) • 1) / Fintype.card κ) ≤
      commutatorEnergy u x := by
  set a : Matrix κ κ ℂ := (1 / 2 : ℂ) • (x + xᴴ) with hadef
  set b : Matrix κ κ ℂ := (-(Complex.I / 2)) • (x - xᴴ) with hbdef
  have ha : aᴴ = a := by
    rw [hadef, conjTranspose_smul, conjTranspose_add, conjTranspose_conjTranspose, add_comm]
    congr 1
    simp
  have hb : bᴴ = b := by
    have hs : star (-(Complex.I / 2)) = Complex.I / 2 := by simp [neg_div]
    rw [hbdef, conjTranspose_smul, conjTranspose_sub, conjTranspose_conjTranspose, hs, neg_smul,
      ← smul_neg, neg_sub]
  have hxab : x = a + Complex.I • b := by
    ext i j
    simp only [hadef, hbdef, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply]
    linear_combination (x i j - xᴴ i j) / 2 * Complex.I_sq
  have htx : x.trace = a.trace + Complex.I * b.trace := by
    conv_lhs => rw [hxab]
    rw [trace_add, trace_smul Complex.I b, smul_eq_mul]
  have hdec : x - (x.trace / Fintype.card κ) • 1 = (a - (a.trace / Fintype.card κ) • 1) +
      Complex.I • (b - (b.trace / Fintype.card κ) • 1) := by
    rw [htx, add_div, add_smul, mul_div_assoc, ← smul_smul, smul_sub]
    conv_lhs => rw [hxab]
    abel
  have hA := sub_trace_smul_one_conjTranspose ha
  have hB := sub_trace_smul_one_conjTranspose hb
  have hsplit : hilbertSchmidtSq (x - (x.trace / Fintype.card κ) • 1) =
      hilbertSchmidtSq (a - (a.trace / Fintype.card κ) • 1) +
        hilbertSchmidtSq (b - (b.trace / Fintype.card κ) • 1) := by
    rw [hdec, hilbertSchmidtSq_add_I_smul]
    rw [hA, hB, Matrix.trace_mul_comm]
  have hE : commutatorEnergy u x = commutatorEnergy u a + commutatorEnergy u b := by
    conv_lhs => rw [hxab]
    exact commutatorEnergy_add_I_smul hu ha hb
  rw [hsplit, hE, add_div, mul_add]
  exact add_le_add (sq_mul_hilbertSchmidtSq_le_commutatorEnergy_of_isHermitian hu hc hq ha)
    (sq_mul_hilbertSchmidtSq_le_commutatorEnergy_of_isHermitian hu hc hq hb)

end B0191.Spectral
