module

public import B0209.ProjectiveFamily
public import B0189.MagicSquare.Radius
public import B0189.Petz.RadiusSum
public import B0189.Petz.RadiusUpper

@[expose] public section

noncomputable section

namespace B0209

open B0189 B0189.Statements B0189.MagicSquare Matrix
open scoped ComplexOrder Kronecker

def SquareWitness (q κ : ℝ) (β : SquareOutcome → ℝ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (T : Matrix ι ι ℂ)
    (B : SquareOutcome → Matrix ι ι ℂ), T.PosDef ∧
    (∀ s, (B s).PosSemidef ∧ (T - B s).PosSemidef) ∧
    (∀ s t, ¬ squareConfusable s t → B s * B t = 0) ∧
    (cfc (fun r : ℝ => r ^ q) T).trace.re = κ ∧
    ∀ s, β s ≤ (cfc (fun r : ℝ => r ^ q) (B s)).trace.re

theorem SquareWitness.mono {q κ : ℝ} {β β' : SquareOutcome → ℝ} (h : SquareWitness q κ β)
    (hb : ∀ s, β' s ≤ β s) : SquareWitness q κ β' := by
  obtain ⟨ι, i₁, i₂, T, B, hT, hB, hR, hκ, hβ⟩ := h
  exact ⟨ι, i₁, i₂, T, B, hT, hB, hR, hκ, fun s => (hb s).trans (hβ s)⟩

theorem SquareWitness.add {q κ₁ κ₂ : ℝ} {β₁ β₂ : SquareOutcome → ℝ} (h₁ : SquareWitness q κ₁ β₁)
    (h₂ : SquareWitness q κ₂ β₂) : SquareWitness q (κ₁ + κ₂) (fun s => β₁ s + β₂ s) := by
  obtain ⟨ι, _, _, T, B, hT, hB, hR, hκ, hβ⟩ := h₁
  obtain ⟨ι', _, _, T', B', hT', hB', hR', hκ', hβ'⟩ := h₂
  refine ⟨ι ⊕ ι', inferInstance, inferInstance, fromBlocks T 0 0 T',
    fun s => fromBlocks (B s) 0 0 (B' s), posDef_fromBlocks hT hT',
    fun s => ⟨posSemidef_fromBlocks (hB s).1 (hB' s).1, ?_⟩, fun s t h => ?_, ?_, fun s => ?_⟩
  · have he : fromBlocks T 0 0 T' - fromBlocks (B s) 0 0 (B' s) =
        fromBlocks (T - B s) 0 0 (T' - B' s) := by
      ext (i | i) (j | j) <;> simp
    rw [he]
    exact posSemidef_fromBlocks (hB s).2 (hB' s).2
  · rw [fromBlocks_multiply, hR s t h, hR' s t h]
    simp
  · rw [re_trace_rpow_fromBlocks hT.1 hT'.1, hκ, hκ']
  · rw [re_trace_rpow_fromBlocks (hB s).1.1 (hB' s).1.1]
    exact add_le_add (hβ s) (hβ' s)

theorem SquareWitness.smul {q κ μ : ℝ} {β : SquareOutcome → ℝ} (hq : 0 < q) (hμ : 0 < μ)
    (h : SquareWitness q κ β) : SquareWitness q (μ * κ) (fun s => μ * β s) := by
  obtain ⟨ι, _, _, T, B, hT, hB, hR, hκ, hβ⟩ := h
  have hc0 : 0 < μ ^ q⁻¹ := Real.rpow_pos_of_pos hμ _
  have hcq : (μ ^ q⁻¹) ^ q = μ := by
    rw [← Real.rpow_mul hμ.le, inv_mul_cancel₀ hq.ne', Real.rpow_one]
  refine ⟨ι, inferInstance, inferInstance, (μ ^ q⁻¹) • T, fun s => (μ ^ q⁻¹) • B s,
    posDef_smul_of_pos hT hc0, fun s => ⟨posSemidef_smul_of_nonneg (hB s).1 hc0.le, ?_⟩,
    fun s t h' => ?_, ?_, fun s => ?_⟩
  · rw [← smul_sub]
    exact posSemidef_smul_of_nonneg (hB s).2 hc0.le
  · rw [Matrix.smul_mul, Matrix.mul_smul, hR s t h', smul_zero, smul_zero]
  · rw [re_trace_rpow_smul hT.posSemidef hc0.le, hcq, hκ]
  · rw [re_trace_rpow_smul (hB s).1 hc0.le, hcq]
    exact mul_le_mul_of_nonneg_left (hβ s) hμ.le

theorem cfc_rpow_isStarProjection {ι : Type} [Fintype ι] [DecidableEq ι] {P : Matrix ι ι ℂ}
    (hP : IsStarProjection P) {q : ℝ} (hq : 0 < q) : cfc (fun r : ℝ => r ^ q) P = P := by
  have hPP := hP.isIdempotentElem.eq
  have hR : ∀ k l : Bool, cond k P (1 - P) * cond l P (1 - P) =
      if k = l then cond k P (1 - P) else 0 := by
    intro k l
    cases k <;> cases l <;> simp [sub_mul, mul_sub, hPP]
  have hs : ∑ k : Bool, cond k P (1 - P) = 1 := by simp
  have he : P = ∑ k : Bool, (cond k (1 : ℝ) 0) • cond k P (1 - P) := by
    simp
  have hsa : IsSelfAdjoint (∑ k : Bool, (cond k (1 : ℝ) 0) • cond k P (1 - P)) :=
    isSelfAdjoint_sum_smul (fun k => by
      cases k
      · exact (IsSelfAdjoint.one _).sub hP.isSelfAdjoint
      · exact hP.isSelfAdjoint) _
  rw [he, cfc_sum_smul_of_resolution _ _ hR hs hsa]
  simp [Real.zero_rpow hq.ne']

theorem classical_witness {q : ℝ} (hq : 0 < q) {n : ℕ} (w : Fin n → ℝ) (hw : ∀ i, 0 < w i)
    (K : Fin n → SquareOutcome → Bool)
    (hK : ∀ i s t, K i s = true → K i t = true → squareConfusable s t) :
    SquareWitness q (∑ i, w i) (fun s => ∑ i, if K i s = true then w i else 0) := by
  have hx : ∀ i, 0 < w i ^ q⁻¹ := fun i => Real.rpow_pos_of_pos (hw i) _
  have hxq : ∀ i, (w i ^ q⁻¹) ^ q = w i := fun i => by
    rw [← Real.rpow_mul (hw i).le, inv_mul_cancel₀ hq.ne', Real.rpow_one]
  let y : SquareOutcome → Fin n → ℝ := fun s i => if K i s = true then w i ^ q⁻¹ else 0
  have hy : ∀ s i, 0 ≤ y s i := fun s i => by
    simp only [y]
    split_ifs
    · exact (hx i).le
    · exact le_rfl
  refine ⟨Fin n, inferInstance, inferInstance, diagonal fun i => ((w i ^ q⁻¹ : ℝ) : ℂ),
    fun s => diagonal fun i => ((y s i : ℝ) : ℂ), ?_, fun s => ⟨?_, ?_⟩, fun s t h => ?_, ?_,
    fun s => ?_⟩
  · exact PosDef.diagonal fun i => Complex.zero_lt_real.mpr (hx i)
  · rw [posSemidef_diagonal_iff]
    intro i
    exact Complex.zero_le_real.mpr (hy s i)
  · rw [diagonal_sub, posSemidef_diagonal_iff]
    intro i
    rw [← Complex.ofReal_sub]
    refine Complex.zero_le_real.mpr ?_
    simp only [y]
    split_ifs
    · exact le_of_eq (sub_self _).symm
    · exact (hx i).le.trans (le_of_eq (sub_zero _).symm)
  · rw [diagonal_mul_diagonal, ← diagonal_zero]
    congr 1
    funext i
    simp only [y]
    by_cases h₁ : K i s = true
    · by_cases h₂ : K i t = true
      · exact absurd (hK i s t h₁ h₂) h
      · simp [h₂]
    · simp [h₁]
  · rw [cfc_diagonal, trace_diagonal, Complex.re_sum]
    simp only [Complex.ofReal_re, hxq]
  · rw [cfc_diagonal, trace_diagonal, Complex.re_sum]
    refine le_of_eq (Finset.sum_congr rfl fun i _ => ?_)
    simp only [y, Complex.ofReal_re]
    split_ifs
    · rw [hxq]
    · rw [Real.zero_rpow hq.ne']

def tiltedCenter (δ : ℝ) : Operator := diagonal fun i => ((![(1 - δ)⁻¹, 1, 1, 1] i : ℝ) : ℂ)

def tiltedInverse (δ : ℝ) : Operator := diagonal fun i => ((![1 - δ, 1, 1, 1] i : ℝ) : ℂ)

def tiltedCompression (δ : ℝ) (s : SquareOutcome) : ℝ := weight s * (1 - overlap s * δ / 4)

def tiltedRay (δ : ℝ) (s : SquareOutcome) : Operator :=
  ((tiltedCompression δ s)⁻¹ : ℝ) • (ket s * (ket s)ᴴ)

section Tilted

variable {δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ₁ : δ < 1)
include hδ₀ hδ₁

omit hδ₀ in
theorem tiltedCenter_positive : (tiltedCenter δ).PosDef := by
  apply PosDef.diagonal
  intro i
  have e : ∀ i, 0 < ![(1 - δ)⁻¹, 1, 1, 1] i := by
    intro i
    fin_cases i <;> simp
    linarith
  exact Complex.zero_lt_real.mpr (e i)

omit hδ₀ in
theorem tiltedInverse_positive : (tiltedInverse δ).PosSemidef := by
  rw [tiltedInverse, posSemidef_diagonal_iff]
  intro i
  have e : ∀ i, 0 ≤ ![1 - δ, 1, 1, 1] i := by
    intro i
    fin_cases i <;> simp
    linarith
  exact Complex.zero_le_real.mpr (e i)

omit hδ₀ in
theorem tiltedCenter_inverse : tiltedCenter δ * tiltedInverse δ = 1 := by
  have h : 1 - δ ≠ 0 := by linarith
  have e : ∀ i, ![(1 - δ)⁻¹, 1, 1, 1] i * ![1 - δ, 1, 1, 1] i = 1 := by
    intro i
    fin_cases i <;> simp [inv_mul_cancel₀ h]
  rw [tiltedCenter, tiltedInverse, diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext i
  rw [← Complex.ofReal_mul, e i, Complex.ofReal_one]

theorem tiltedCompression_pos (s : SquareOutcome) : 0 < tiltedCompression δ s := by
  have hw : (0 : ℝ) < weight s := by exact_mod_cast weight_pos s
  have ho : (overlap s : ℝ) ≤ 4 := by exact_mod_cast overlap_le s
  have hp : 0 < 1 - overlap s * δ / 4 := by nlinarith
  exact mul_pos hw hp

omit hδ₀ hδ₁ in
theorem ket_inverse (s : SquareOutcome) :
    (ket s)ᴴ * tiltedInverse δ * ket s = (tiltedCompression δ s : ℂ) • 1 := by
  have h : (amplitude s 0 : ℂ) * amplitude s 0 + (amplitude s 1 : ℂ) * amplitude s 1 +
      (amplitude s 2 : ℂ) * amplitude s 2 + (amplitude s 3 : ℂ) * amplitude s 3 =
      (weight s : ℂ) := by
    exact_mod_cast pairing_self s
  have k : 4 * (amplitude s 0 : ℂ) * amplitude s 0 = (overlap s : ℂ) * weight s := by
    exact_mod_cast amplitude_zero s
  ext i j
  rw [Subsingleton.elim j i]
  simp [tiltedInverse, Matrix.mul_apply, ket, Fin.sum_univ_succ, tiltedCompression]
  linear_combination h - ((δ : ℂ) / 4) * k

theorem tiltedRay_inverse (s : SquareOutcome) :
    tiltedRay δ s * tiltedInverse δ * tiltedRay δ s = tiltedRay δ s := by
  have h := (tiltedCompression_pos hδ₀ hδ₁ s).ne'
  rw [tiltedRay, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.mul_assoc (ket s), Matrix.mul_assoc (ket s),
    ← Matrix.mul_assoc _ (ket s), ket_inverse, Matrix.smul_mul, Matrix.one_mul,
    Matrix.mul_smul, Complex.coe_smul, smul_smul _ (tiltedCompression δ s), inv_mul_cancel₀ h,
    one_smul]

theorem tiltedRay_positive (s : SquareOutcome) : (tiltedRay δ s).PosSemidef :=
  posSemidef_smul_of_nonneg (posSemidef_self_mul_conjTranspose _)
    (inv_nonneg.mpr (tiltedCompression_pos hδ₀ hδ₁ s).le)

theorem tiltedRay_le (s : SquareOutcome) : (tiltedCenter δ - tiltedRay δ s).PosSemidef := by
  have h := (tiltedInverse_positive hδ₁).conjTranspose_mul_mul_same
    (tiltedCenter δ - tiltedRay δ s)
  rw [conjTranspose_sub, (tiltedCenter_positive hδ₁).isHermitian.eq,
    (tiltedRay_positive hδ₀ hδ₁ s).isHermitian.eq, Matrix.sub_mul, Matrix.sub_mul,
    tiltedCenter_inverse hδ₁, Matrix.one_mul, Matrix.mul_sub, tiltedRay_inverse hδ₀ hδ₁,
    Matrix.mul_assoc, mul_eq_one_comm.mp (tiltedCenter_inverse hδ₁), Matrix.mul_one, sub_self,
    sub_zero] at h
  exact h

omit hδ₀ hδ₁ in
theorem tiltedRay_mul {s t : SquareOutcome} (h : ¬ squareConfusable s t) :
    tiltedRay δ s * tiltedRay δ t = 0 := by
  rw [tiltedRay, tiltedRay, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc,
    ← Matrix.mul_assoc (ket s)ᴴ, ket_mul, pairing_eq_zero h]
  simp

omit hδ₀ hδ₁ in
theorem tiltedRay_eq (s : SquareOutcome) :
    tiltedRay δ s = (1 - overlap s * δ / 4)⁻¹ • pureProjection s := by
  have hπ : pureProjection s = ((weight s : ℝ)⁻¹ : ℝ) • (ket s * (ket s)ᴴ) := by
    rw [pureProjection, ← Complex.coe_smul, Complex.ofReal_inv, Complex.ofReal_natCast]
  rw [tiltedRay, hπ, smul_smul, tiltedCompression, mul_inv]
  congr 1
  ring

theorem tilted_witness {q : ℝ} (hq : 0 < q) :
    SquareWitness q ((1 - δ)⁻¹ ^ q + 3) (fun s => (1 - overlap s * δ / 4)⁻¹ ^ q) := by
  refine ⟨Fin 4, inferInstance, inferInstance, tiltedCenter δ, tiltedRay δ,
    tiltedCenter_positive hδ₁, fun s => ⟨tiltedRay_positive hδ₀ hδ₁ s, tiltedRay_le hδ₀ hδ₁ s⟩,
    fun s t h => tiltedRay_mul h, ?_, fun s => ?_⟩
  · rw [tiltedCenter, cfc_diagonal, trace_diagonal, Complex.re_sum, Fin.sum_univ_four]
    simp [Real.one_rpow]
    ring
  · have ho : (overlap s : ℝ) ≤ 4 := by exact_mod_cast overlap_le s
    have hp : 0 ≤ (1 - overlap s * δ / 4)⁻¹ := inv_nonneg.mpr (by nlinarith)
    rw [tiltedRay_eq, re_trace_rpow_smul (pureProjection_positive s) hp,
      cfc_rpow_isStarProjection (pureProjection_isStarProjection s) hq, pureProjection_trace,
      Complex.one_re, mul_one]

end Tilted

theorem clone_witness {G : Graph} {m : SquareOutcome → ℕ} (hG : IsCloneGraph G m) {N : ℕ}
    (hN : 0 < N) (Q : (Σ s : SquareOutcome, Fin (m s)) → Matrix (Fin N) (Fin N) ℂ)
    (hQ : ∀ x, IsStarProjection (Q x))
    (hQo : ∀ s (k l : Fin (m s)), k ≠ l → Q ⟨s, k⟩ * Q ⟨s, l⟩ = 0)
    (hQt : ∀ x, (Q x).trace.re * m x.1 = N)
    {q κ c : ℝ} {β : SquareOutcome → ℝ} (hq : 0 < q) (hκ : 0 < κ) (hc : 0 ≤ c)
    (hw : SquareWitness q κ β) (hb : ∀ s, 0 < m s → m s * κ ≤ c * β s) :
    c ∈ powerTraceValues q G.rel := by
  obtain ⟨e, he⟩ := hG
  obtain ⟨ι, _, _, T, B, hT, hB, hR, hκT, hβ⟩ := hw
  have : Nonempty ι := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    have h0 : (cfc (fun r : ℝ => r ^ q) T).trace = 0 := by
      simp [Matrix.trace]
    rw [h0, Complex.zero_re] at hκT
    linarith
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have hQp : ∀ x, (Q x).PosSemidef := fun x =>
    posSemidef_of_isSelfAdjoint_of_idempotent (hQ x).isSelfAdjoint (hQ x).isIdempotentElem.eq
  have hQc : ∀ x, (1 - Q x).PosSemidef := fun x =>
    posSemidef_of_isSelfAdjoint_of_idempotent (hQ x).one_sub.isSelfAdjoint
      (hQ x).one_sub.isIdempotentElem.eq
  refine mem_powerTraceValues_of_witness hc (T ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℂ))
    (fun v => B (e v).1 ⊗ₖ Q (e v)) (hT.kronecker PosDef.one)
    (fun v => ⟨(hB _).1.kronecker (hQp _), ?_⟩) (fun v w h => ?_) (fun v => ?_)
  · have hd : T ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℂ) - B (e v).1 ⊗ₖ Q (e v) =
        (T - B (e v).1) ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℂ) + B (e v).1 ⊗ₖ (1 - Q (e v)) := by
      rw [sub_eq_iff_eq_add, add_assoc, ← kronecker_add, sub_add_cancel, ← add_kronecker,
        sub_add_cancel]
    rw [hd]
    exact ((hB _).2.kronecker PosSemidef.one).add ((hB _).1.kronecker (hQc _))
  · rw [← mul_kronecker_mul]
    rw [he] at h
    obtain ⟨⟨s, k⟩, hx⟩ : ∃ x, e v = x := ⟨_, rfl⟩
    obtain ⟨⟨t, l⟩, hy⟩ : ∃ y, e w = y := ⟨_, rfl⟩
    rw [hx, hy] at h ⊢
    by_cases hst : s = t
    · subst hst
      have hkl : k ≠ l := by
        rintro rfl
        exact h (Or.inl (e.injective (hx.trans hy.symm)))
      rw [hQo s k l hkl, kronecker_zero]
    · have hn : ¬ squareConfusable s t := fun hc' => h (Or.inr ⟨hst, hc'⟩)
      rw [hR s t hn, zero_kronecker]
  · obtain ⟨⟨s, k⟩, hx⟩ : ∃ x, e v = x := ⟨_, rfl⟩
    rw [hx]
    have hm : 0 < m s := Nat.lt_of_le_of_lt (Nat.zero_le _) k.isLt
    have hQsa : IsSelfAdjoint (Q ⟨s, k⟩) := (hQ _).isSelfAdjoint
    rw [cfc_rpow_kronecker hT.posSemidef PosSemidef.one,
      cfc_rpow_kronecker (hB s).1 (hQp _),
      cfc_rpow_isStarProjection (IsStarProjection.one (Matrix (Fin N) (Fin N) ℂ)) hq,
      cfc_rpow_isStarProjection (hQ ⟨s, k⟩) hq,
      re_trace_kronecker_of_isSelfAdjoint (cfc_predicate _ _) (IsSelfAdjoint.one _),
      re_trace_kronecker_of_isSelfAdjoint (cfc_predicate _ _) hQsa, hκT, trace_one]
    have ht := hQt ⟨s, k⟩
    have hb' := hb s hm
    have hβ' := hβ s
    have hQn : 0 ≤ (Q ⟨s, k⟩).trace.re := re_trace_nonneg (hQp _)
    simp only [Complex.natCast_re, Fintype.card_fin]
    rw [← ht]
    calc κ * ((Q ⟨s, k⟩).trace.re * m s) = (m s * κ) * (Q ⟨s, k⟩).trace.re := by ring
      _ ≤ (c * β s) * (Q ⟨s, k⟩).trace.re := mul_le_mul_of_nonneg_right hb' hQn
      _ ≤ c * ((cfc (fun r : ℝ => r ^ q) (B s)).trace.re * (Q ⟨s, k⟩).trace.re) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hβ' hc) hQn

theorem radius_le_of_mem {G : Graph} {a c : ℝ} (ha : 1 < a)
    (hc : c ∈ powerTraceValues (a - 1)⁻¹ G.rel) : petzRenyiRadius a G ≤ c := by
  rw [petzRenyiRadius_eq_sInf_powerTraceValues ha]
  exact csInf_le (powerTraceValues_bddBelow _ _) hc

end B0209
