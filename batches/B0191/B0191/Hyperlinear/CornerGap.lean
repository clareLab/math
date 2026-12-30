module

public import B0191.Hyperlinear.Subprojection
public import B0191.Hyperlinear.ScalarGap

@[expose] public section

namespace B0191.Spectral

open Matrix

variable {n : Type*} [Fintype n] [DecidableEq n] {r : ℕ}

omit [DecidableEq n] in
theorem compression_commutator_isometry {V : Matrix n (Fin r) ℂ} (hV : Vᴴ * V = 1)
    (w : Matrix n n ℂ) (q : Matrix (Fin r) (Fin r) ℂ) :
    V * Vᴴ * w * (V * Vᴴ) * (V * q * Vᴴ) - V * q * Vᴴ * (V * Vᴴ * w * (V * Vᴴ)) =
      V * ((Vᴴ * w * V) * q - q * (Vᴴ * w * V)) * Vᴴ := by
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  simp only [← Matrix.mul_assoc Vᴴ V, hV, Matrix.one_mul]

theorem sum_commutatorEnergy_mean_le {ι : Type*} [Fintype ι] {r' : Type*} [Fintype r']
    [DecidableEq r'] (a : ι → Matrix r' r' ℂ) (v : ι × Bool → Matrix r' r' ℂ)
    (hv : ∀ j, (1 / 2 : ℂ) • (v (j, true) + v (j, false)) = a j) (q : Matrix r' r' ℂ) :
    commutatorEnergy a q ≤ commutatorEnergy v q := by
  unfold commutatorEnergy
  rw [Fintype.card_prod, Fintype.card_bool, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  have h : ∀ j, 2 * hilbertSchmidtSq (a j * q - q * a j) ≤
      hilbertSchmidtSq (v (j, true) * q - q * v (j, true)) +
        hilbertSchmidtSq (v (j, false) * q - q * v (j, false)) := fun j => by
    rw [← hv j]
    exact two_mul_hilbertSchmidtSq_commutator_le
  have hs := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => h j
  rw [← Finset.mul_sum] at hs
  have hN : (0 : ℝ) ≤ 4 * Fintype.card ι * Fintype.card r' := by positivity
  rcases hN.eq_or_lt with h0 | h0
  · rw [← h0]
    have : (4 * ((Fintype.card ι * 2 : ℕ) : ℝ) * Fintype.card r') = 0 := by
      push_cast
      linarith
    rw [this, div_zero, div_zero]
  · rw [div_le_div_iff₀ h0 (by push_cast; linarith)]
    push_cast
    nlinarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) =>
      hilbertSchmidtSq_nonneg (a j * q - q * a j)]

theorem isContraction_conjTranspose_of_conjTranspose_mul_self_eq_one {V : Matrix n (Fin r) ℂ}
    (hV : Vᴴ * V = 1) : IsContraction Vᴴ :=
  isContraction_of_isIdempotentElem
    (by rw [conjTranspose_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose])
    (by
      rw [conjTranspose_conjTranspose]
      change V * Vᴴ * (V * Vᴴ) = V * Vᴴ
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ V, hV, Matrix.one_mul])

theorem exists_unitary_tuple_scalarGap {ι : Type*} [Fintype ι] {V : Matrix n (Fin r) ℂ}
    (hV : Vᴴ * V = 1) {w : ι → Matrix n n ℂ} (hw : ∀ j, w j ∈ unitaryGroup n ℂ) {c : ℝ}
    (hc : 0 ≤ c)
    (hgap : ∀ q : Matrix n n ℂ, qᴴ = q → q * q = q → V * Vᴴ * q = q →
      2 * q.trace.re ≤ (V * Vᴴ).trace.re →
      c * (q.trace.re / Fintype.card n) ≤
        commutatorEnergy (fun j => V * Vᴴ * w j * (V * Vᴴ)) q) :
    ∃ v : ι × Bool → Matrix (Fin r) (Fin r) ℂ, (∀ p, v p ∈ unitaryGroup (Fin r) ℂ) ∧
      (∀ j, (1 / 2 : ℂ) • (v (j, true) + v (j, false)) = Vᴴ * w j * V) ∧
      ∀ x : Matrix (Fin r) (Fin r) ℂ,
        c ^ 2 * (hilbertSchmidtSq (x - (x.trace / Fintype.card (Fin r)) • 1) /
          Fintype.card (Fin r)) ≤ commutatorEnergy v x := by
  classical
  have hVc : IsContraction V := isContraction_of_conjTranspose_mul_self_eq_one hV
  have hVc' := isContraction_conjTranspose_of_conjTranspose_mul_self_eq_one hV
  have ha : ∀ j, IsContraction (Vᴴ * w j * V) := fun j =>
    (hVc'.mul (isContraction_of_mem_unitaryGroup (hw j))).mul hVc
  choose vp vm hvp hvm hmean using fun j => exists_unitary_mean_eq (ha j)
  let v : ι × Bool → Matrix (Fin r) (Fin r) ℂ := fun p => cond p.2 (vp p.1) (vm p.1)
  have hvu : ∀ p, v p ∈ unitaryGroup (Fin r) ℂ := fun ⟨j, b⟩ => by
    cases b
    · exact hvm j
    · exact hvp j
  have hvmean : ∀ j, (1 / 2 : ℂ) • (v (j, true) + v (j, false)) = Vᴴ * w j * V := hmean
  refine ⟨v, hvu, hvmean, fun x => sq_mul_hilbertSchmidtSq_le_commutatorEnergy hvu hc ?_ x⟩
  intro q' hq' hq'2 hq'r
  refine le_trans ?_ (sum_commutatorEnergy_mean_le (fun j => Vᴴ * w j * V) v hvmean q')
  have hq : (V * q' * Vᴴ)ᴴ = V * q' * Vᴴ := by
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hq', Matrix.mul_assoc]
  have hq2 : V * q' * Vᴴ * (V * q' * Vᴴ) = V * q' * Vᴴ := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Vᴴ V, hV, Matrix.one_mul, ← Matrix.mul_assoc q' q', hq'2]
  have heq : V * Vᴴ * (V * q' * Vᴴ) = V * q' * Vᴴ := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Vᴴ V, hV, Matrix.one_mul]
  have htr : (V * q' * Vᴴ).trace = q'.trace := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hV, Matrix.one_mul]
  have hpe : (V * Vᴴ)ᴴ = V * Vᴴ := by rw [conjTranspose_mul, conjTranspose_conjTranspose]
  have hpe2 : V * Vᴴ * (V * Vᴴ) = V * Vᴴ := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ V, hV, Matrix.one_mul]
  have htre : (V * Vᴴ).trace.re = r := by
    rw [Matrix.trace_mul_comm, hV, trace_one]
    simp
  have h := hgap _ hq hq2 heq (by rw [htr, htre]; simpa using hq'r)
  have hE : commutatorEnergy (fun j => V * Vᴴ * w j * (V * Vᴴ)) (V * q' * Vᴴ) =
      (∑ j, hilbertSchmidtSq (Vᴴ * w j * V * q' - q' * (Vᴴ * w j * V))) /
        (4 * Fintype.card ι * Fintype.card n) := by
    unfold commutatorEnergy
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [compression_commutator_isometry hV, hilbertSchmidtSq_mul_isometry_conjTranspose hV,
      hilbertSchmidtSq_isometry_mul hV]
  rw [hE, htr] at h
  simp only [commutatorEnergy, Fintype.card_fin]
  have hS : 0 ≤ ∑ j, hilbertSchmidtSq (Vᴴ * w j * V * q' - q' * (Vᴴ * w j * V)) :=
    Finset.sum_nonneg fun j _ => hilbertSchmidtSq_nonneg _
  rcases Nat.eq_zero_or_pos r with hr0 | hrpos
  · subst hr0
    have h0 : q'.trace = 0 := by simp [Matrix.trace]
    rw [h0, Complex.zero_re, mul_zero, zero_div]
    exact div_nonneg hS (by positivity)
  · have hr : (0 : ℝ) < r := by exact_mod_cast hrpos
    have hdr : (r : ℝ) ≤ Fintype.card n := by
      have := trace_re_le_card hpe hpe2
      rwa [htre] at this
    have hd : (0 : ℝ) < Fintype.card n := lt_of_lt_of_le hr hdr
    have hd' : (Fintype.card n : ℝ) ≠ 0 := hd.ne'
    have hr' : (r : ℝ) ≠ 0 := hr.ne'
    have key := mul_le_mul_of_nonneg_right h (div_nonneg hd.le hr.le)
    convert key using 1
    · field_simp
    · rw [div_mul_div_comm, show (4 * (Fintype.card ι : ℝ) * Fintype.card n * r) =
        4 * Fintype.card ι * r * Fintype.card n by ring, mul_div_mul_right _ _ hd']

end B0191.Spectral
