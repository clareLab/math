module

public import B0059.Basic.Sums
public import B0149.Statements.Main

@[expose] public section

namespace B0149

open Matrix B0059 B0059.Statements Statements
open scoped Kronecker

noncomputable section

def frobeniusNormSq {ι κ : Type} [Fintype ι] [Fintype κ] (M : Matrix ι κ ℂ) : ℝ :=
  ∑ i, ∑ k, ‖M i k‖ ^ 2

theorem frobeniusNormSq_nonneg {ι κ : Type} [Fintype ι] [Fintype κ] (M : Matrix ι κ ℂ) :
    0 ≤ frobeniusNormSq M :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem frobeniusNormSq_eq_trace {ι κ : Type} [Fintype ι] [Fintype κ] (M : Matrix ι κ ℂ) :
    (frobeniusNormSq M : ℂ) = (Mᴴ * M).trace := by
  simp only [frobeniusNormSq, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    conjTranspose_apply, Complex.ofReal_sum]
  exact Finset.sum_comm.trans (Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ =>
    (star_mul_self_eq (M i k)).symm)

theorem frobeniusNormSq_kronecker {α β γ δ : Type} [Fintype α] [Fintype β] [Fintype γ]
    [Fintype δ] (K : Matrix α γ ℂ) (L : Matrix β δ ℂ) :
    frobeniusNormSq (K ⊗ₖ L) = frobeniusNormSq K * frobeniusNormSq L := by
  simp only [frobeniusNormSq, kroneckerMap_apply, norm_mul, mul_pow, Fintype.sum_prod_type]
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.sum_mul_sum]

section Functionals

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def traceFunctional (N : Op ι) : ℂ := (1 / (Fintype.card ι : ℂ)) * ∑ a, N 1 a a

def fidelityFunctional (U : Matrix ι ι ℂ) (N : Op ι) : ℂ :=
  (1 / (Fintype.card ι : ℂ)) ^ 2 *
    ∑ a, ∑ b, ∑ a', ∑ b', star (U a' a) * U b' b * N (matrixUnit a b) a' b'

theorem isSumLinear_traceFunctional : IsSumLinear (traceFunctional (ι := ι)) :=
  (IsSumLinear.sum Finset.univ fun a => isSumLinear_entry 1 a a).const_mul _

theorem isSumLinear_fidelityFunctional (U : Matrix ι ι ℂ) :
    IsSumLinear (fidelityFunctional U) := by
  refine (IsSumLinear.sum (Φ := fun (a : ι) N => ∑ b, ∑ a', ∑ b',
    star (U a' a) * U b' b * N (matrixUnit a b) a' b') Finset.univ fun a => ?_).const_mul _
  refine IsSumLinear.sum Finset.univ fun b => ?_
  refine IsSumLinear.sum Finset.univ fun a' => ?_
  refine IsSumLinear.sum Finset.univ fun b' => ?_
  exact (isSumLinear_entry (matrixUnit a b) a' b').const_mul _

theorem traceFunctional_ad (M : Matrix ι ι ℂ) :
    traceFunctional (fun X => M * X * Mᴴ) =
      ((frobeniusNormSq M / Fintype.card ι : ℝ) : ℂ) := by
  have h : ∀ a, (M * (1 : Matrix ι ι ℂ) * Mᴴ) a a = ((∑ b, ‖M a b‖ ^ 2 : ℝ) : ℂ) := by
    intro a
    rw [Matrix.mul_one, Matrix.mul_apply, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun b _ => by rw [conjTranspose_apply, mul_star_self_eq]
  simp only [traceFunctional, h, frobeniusNormSq]
  push_cast
  ring

theorem fidelityFunctional_ad (U M : Matrix ι ι ℂ) :
    fidelityFunctional U (fun X => M * X * Mᴴ) =
      ((‖∑ a, ∑ a', star (U a' a) * M a' a‖ ^ 2 / (Fintype.card ι : ℝ) ^ 2 : ℝ) : ℂ) := by
  have h : ∀ a b a' b', (M * matrixUnit a b * Mᴴ) a' b' = M a' a * star (M b' b) :=
    fun a b a' b' => ad_matrixUnit_apply M a b a' b'
  have e : ((‖∑ a, ∑ a', star (U a' a) * M a' a‖ ^ 2 : ℝ) : ℂ) =
      ∑ a, ∑ b, ∑ a', ∑ b', star (U a' a) * U b' b * (M a' a * star (M b' b)) := by
    rw [← mul_star_self_eq, star_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [star_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun b' _ => ?_
    rw [star_mul', star_star]
    ring
  simp only [fidelityFunctional, h]
  rw [Complex.ofReal_div, e]
  push_cast
  ring

end Functionals

section Controlled

variable {J B : Type} [Fintype J] [DecidableEq J] [Fintype B] [DecidableEq B]

omit [Fintype J] [Fintype B] [DecidableEq B] in
theorem controlledUnitary_apply (V : J → Matrix B B ℂ) (j' : J) (w' : B) (j : J) (w : B) :
    controlledUnitary V (j', w') (j, w) = if j' = j then V j w' w else 0 := rfl

def targetOverlap (V : J → Matrix B B ℂ) (K : Matrix J J ℂ) (L : Matrix B B ℂ) : ℂ :=
  ∑ j, K j j * ((V j)ᴴ * L).trace

def targetCoeff (V : J → Matrix B B ℂ) (L : Matrix B B ℂ) (j : J) : ℂ :=
  ((V j)ᴴ * L).trace / Fintype.card B

def overlapValue (V : J → Matrix B B ℂ) (K : Matrix J J ℂ) (L : Matrix B B ℂ) : ℝ :=
  2 * Fintype.card J * ‖targetOverlap V K L‖ ^ 2 / ((Fintype.card J : ℝ) * Fintype.card B) ^ 2

def productTrace (K : Matrix J J ℂ) (L : Matrix B B ℂ) : ℝ :=
  frobeniusNormSq K * frobeniusNormSq L / ((Fintype.card J : ℝ) * Fintype.card B)

def separableWitness (V : J → Matrix B B ℂ) (N : Op (J × B)) : ℂ :=
  2 * Fintype.card J * fidelityFunctional (controlledUnitary V) N - traceFunctional N

theorem isSumLinear_separableWitness (V : J → Matrix B B ℂ) :
    IsSumLinear (separableWitness V) := by
  convert ((isSumLinear_fidelityFunctional (controlledUnitary V)).const_mul
    (2 * Fintype.card J)).add (isSumLinear_traceFunctional.const_mul (-1)) using 1
  funext N
  rw [separableWitness]
  ring

omit [DecidableEq B] in
theorem trace_kronecker_overlap (V : J → Matrix B B ℂ) (K : Matrix J J ℂ) (L : Matrix B B ℂ) :
    ∑ a, ∑ a', star (controlledUnitary V a' a) * (K ⊗ₖ L) a' a = targetOverlap V K L := by
  have h : ∀ j w, ∑ a' : J × B, star (controlledUnitary V a' (j, w)) * (K ⊗ₖ L) a' (j, w) =
      ∑ w', K j j * (star (V j w' w) * L w' w) := by
    intro j w
    rw [Fintype.sum_prod_type, Finset.sum_eq_single j]
    · refine Finset.sum_congr rfl fun w' _ => ?_
      rw [controlledUnitary_apply, ite_eq_left rfl, kronecker_apply]
      ring
    · intro j' _ hj'
      simp only [controlledUnitary_apply, ite_eq_right hj', star_zero, zero_mul,
        Finset.sum_const_zero]
    · intro h
      exact absurd (Finset.mem_univ j) h
  rw [Fintype.sum_prod_type]
  simp only [h, targetOverlap]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, conjTranspose_apply,
    Finset.mul_sum]

theorem separableWitness_ad_kronecker (V : J → Matrix B B ℂ) (K : Matrix J J ℂ)
    (L : Matrix B B ℂ) :
    separableWitness V (fun X => (K ⊗ₖ L) * X * (K ⊗ₖ L)ᴴ) =
      ((overlapValue V K L - productTrace K L : ℝ) : ℂ) := by
  rw [separableWitness, fidelityFunctional_ad, traceFunctional_ad, trace_kronecker_overlap,
    frobeniusNormSq_kronecker, overlapValue, productTrace, Fintype.card_prod]
  push_cast
  ring

theorem traceFunctional_ad_kronecker (K : Matrix J J ℂ) (L : Matrix B B ℂ) :
    traceFunctional (fun X => (K ⊗ₖ L) * X * (K ⊗ₖ L)ᴴ) = (productTrace K L : ℂ) := by
  rw [traceFunctional_ad, frobeniusNormSq_kronecker, productTrace, Fintype.card_prod]
  push_cast
  ring

omit [Fintype J] in
theorem trace_gram_target {V : J → Matrix B B ℂ} (hV1 : ∀ j, (V j)ᴴ * V j = 1)
    (hV2 : ∀ j k, j ≠ k → ((V j)ᴴ * V k).trace = 0) (j k : J) :
    ((V j)ᴴ * V k).trace = if j = k then (Fintype.card B : ℂ) else 0 := by
  by_cases h : j = k
  · subst h
    rw [ite_eq_left rfl, hV1, Matrix.trace_one]
  · rw [ite_eq_right h, hV2 j k h]

theorem frobeniusNormSq_sub_projection [Nonempty B] {V : J → Matrix B B ℂ}
    (hV1 : ∀ j, (V j)ᴴ * V j = 1) (hV2 : ∀ j k, j ≠ k → ((V j)ᴴ * V k).trace = 0)
    (L : Matrix B B ℂ) :
    frobeniusNormSq (L - ∑ j, targetCoeff V L j • V j) =
      frobeniusNormSq L - Fintype.card B * ∑ j, ‖targetCoeff V L j‖ ^ 2 := by
  set p := targetCoeff V L with hp
  set c : ℂ := (Fintype.card B : ℂ) with hc
  have hc0 : c ≠ 0 := by
    rw [hc]
    exact_mod_cast Fintype.card_ne_zero
  have h1 : ∀ j, ((V j)ᴴ * L).trace = c * p j := fun j => (mul_div_cancel₀ _ hc0).symm
  have h2 : ∀ j, (Lᴴ * V j).trace = c * star (p j) := by
    intro j
    have e : Lᴴ * V j = ((V j)ᴴ * L)ᴴ := by
      rw [conjTranspose_mul, conjTranspose_conjTranspose]
    rw [e, trace_conjTranspose, h1, star_mul', hc, star_natCast]
  have hPL : ((∑ j, p j • V j)ᴴ * L).trace = c * ∑ j, star (p j) * p j := by
    rw [conjTranspose_sum, Matrix.sum_mul, trace_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [conjTranspose_smul, Matrix.smul_mul, trace_smul, h1, smul_eq_mul]
    ring
  have hLP : (Lᴴ * ∑ j, p j • V j).trace = c * ∑ j, star (p j) * p j := by
    rw [Matrix.mul_sum, trace_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.mul_smul, trace_smul, h2, smul_eq_mul]
    ring
  have hPP : ((∑ j, p j • V j)ᴴ * ∑ j, p j • V j).trace = c * ∑ j, star (p j) * p j := by
    rw [conjTranspose_sum, Matrix.sum_mul, trace_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.mul_sum, trace_sum, Finset.sum_eq_single j]
    · rw [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, trace_smul, trace_smul,
        trace_gram_target hV1 hV2, ite_eq_left rfl, smul_eq_mul, smul_eq_mul]
      ring
    · intro k _ hk
      rw [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, trace_smul, trace_smul,
        trace_gram_target hV1 hV2, ite_eq_right (Ne.symm hk), smul_zero, smul_zero]
    · intro h
      exact absurd (Finset.mem_univ j) h
  apply Complex.ofReal_injective
  rw [frobeniusNormSq_eq_trace, Complex.ofReal_sub, frobeniusNormSq_eq_trace, Complex.ofReal_mul,
    Complex.ofReal_sum, conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
    trace_sub, trace_sub, trace_sub, hPL, hLP, hPP]
  simp only [star_mul_self_eq, Complex.ofReal_natCast]
  rw [← hc]
  ring

theorem sum_norm_trace_sq_le [Nonempty B] {V : J → Matrix B B ℂ}
    (hV1 : ∀ j, (V j)ᴴ * V j = 1) (hV2 : ∀ j k, j ≠ k → ((V j)ᴴ * V k).trace = 0)
    (L : Matrix B B ℂ) :
    ∑ j, ‖((V j)ᴴ * L).trace‖ ^ 2 ≤ Fintype.card B * frobeniusNormSq L := by
  have h := frobeniusNormSq_sub_projection hV1 hV2 L
  have h0 := frobeniusNormSq_nonneg (L - ∑ j, targetCoeff V L j • V j)
  have hb : (0 : ℝ) ≤ Fintype.card B := Nat.cast_nonneg _
  have hc0 : (Fintype.card B : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have e : ∀ j, ‖((V j)ᴴ * L).trace‖ ^ 2 =
      (Fintype.card B : ℝ) * ((Fintype.card B : ℝ) * ‖targetCoeff V L j‖ ^ 2) := by
    intro j
    have h1 : ((V j)ᴴ * L).trace = (Fintype.card B : ℂ) * targetCoeff V L j :=
      (mul_div_cancel₀ _ hc0).symm
    rw [h1, norm_mul, mul_pow, Complex.norm_natCast]
    ring
  rw [Finset.sum_congr rfl fun j _ => e j, ← Finset.mul_sum, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (by linarith) hb

theorem sum_norm_diag_sq_le {ι : Type} [Fintype ι] (K : Matrix ι ι ℂ) :
    ∑ j, ‖K j j‖ ^ 2 ≤ frobeniusNormSq K :=
  Finset.sum_le_sum fun i _ => Finset.single_le_sum (f := fun k => ‖K i k‖ ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

theorem norm_targetOverlap_sq_le [Nonempty B] {V : J → Matrix B B ℂ}
    (hV1 : ∀ j, (V j)ᴴ * V j = 1) (hV2 : ∀ j k, j ≠ k → ((V j)ᴴ * V k).trace = 0)
    (K : Matrix J J ℂ) (L : Matrix B B ℂ) :
    ‖targetOverlap V K L‖ ^ 2 ≤ Fintype.card B * frobeniusNormSq K * frobeniusNormSq L := by
  have h1 := norm_sum_mul_sq_le Finset.univ (fun j => K j j) (fun j => ((V j)ᴴ * L).trace)
  have h2 := sum_norm_trace_sq_le hV1 hV2 L
  have h3 := sum_norm_diag_sq_le K
  have h4 : 0 ≤ ∑ j, ‖K j j‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h5 : 0 ≤ ∑ j, ‖((V j)ᴴ * L).trace‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h6 := frobeniusNormSq_nonneg L
  have hb : (0 : ℝ) ≤ Fintype.card B := Nat.cast_nonneg _
  rw [targetOverlap]
  calc ‖∑ j, K j j * ((V j)ᴴ * L).trace‖ ^ 2
      ≤ (∑ j, ‖K j j‖ ^ 2) * ∑ j, ‖((V j)ᴴ * L).trace‖ ^ 2 := h1
    _ ≤ frobeniusNormSq K * (Fintype.card B * frobeniusNormSq L) :=
        mul_le_mul h3 h2 h5 (frobeniusNormSq_nonneg K)
    _ = Fintype.card B * frobeniusNormSq K * frobeniusNormSq L := by ring

omit [DecidableEq J] [DecidableEq B] in
theorem productTrace_nonneg (K : Matrix J J ℂ) (L : Matrix B B ℂ) : 0 ≤ productTrace K L := by
  rw [productTrace]
  have := frobeniusNormSq_nonneg K
  have := frobeniusNormSq_nonneg L
  positivity

omit [DecidableEq J] [DecidableEq B] in
theorem overlapValue_nonneg (V : J → Matrix B B ℂ) (K : Matrix J J ℂ) (L : Matrix B B ℂ) :
    0 ≤ overlapValue V K L := by
  rw [overlapValue]
  positivity

theorem overlapValue_le [Nonempty J] [Nonempty B] {V : J → Matrix B B ℂ}
    (hV1 : ∀ j, (V j)ᴴ * V j = 1) (hV2 : ∀ j k, j ≠ k → ((V j)ᴴ * V k).trace = 0)
    (K : Matrix J J ℂ) (L : Matrix B B ℂ) : overlapValue V K L ≤ 2 * productTrace K L := by
  have h := norm_targetOverlap_sq_le hV1 hV2 K L
  have hn : (Fintype.card J : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hb : (Fintype.card B : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hn0 : (0 : ℝ) ≤ Fintype.card J := Nat.cast_nonneg _
  calc overlapValue V K L
      ≤ 2 * Fintype.card J * (Fintype.card B * frobeniusNormSq K * frobeniusNormSq L) /
          ((Fintype.card J : ℝ) * Fintype.card B) ^ 2 := by
        rw [overlapValue]
        gcongr
    _ = 2 * productTrace K L := by
        rw [productTrace, mul_div_assoc',
          div_eq_div_iff (pow_ne_zero 2 (mul_ne_zero hn hb)) (mul_ne_zero hn hb)]
        ring

theorem abs_separableWitness_le [Nonempty J] [Nonempty B] {V : J → Matrix B B ℂ}
    (hV1 : ∀ j, (V j)ᴴ * V j = 1) (hV2 : ∀ j k, j ≠ k → ((V j)ᴴ * V k).trace = 0)
    (K : Matrix J J ℂ) (L : Matrix B B ℂ) :
    |overlapValue V K L - productTrace K L| ≤ productTrace K L := by
  have h0 := overlapValue_nonneg V K L
  have h1 := overlapValue_le hV1 hV2 K L
  rw [abs_le]
  constructor <;> linarith

theorem frobeniusNormSq_controlledUnitary {V : J → Matrix B B ℂ}
    (hV1 : ∀ j, (V j)ᴴ * V j = 1) :
    frobeniusNormSq (controlledUnitary V) = Fintype.card J * Fintype.card B := by
  have h : ∀ j, ∑ w, ∑ w', ‖V j w w'‖ ^ 2 = Fintype.card B := by
    intro j
    show frobeniusNormSq (V j) = _
    apply Complex.ofReal_injective
    rw [frobeniusNormSq_eq_trace, hV1, Matrix.trace_one, Complex.ofReal_natCast]
  have e : ∀ j w, ∑ j', ∑ w', ‖controlledUnitary V (j, w) (j', w')‖ ^ 2 =
      ∑ w', ‖V j w w'‖ ^ 2 := by
    intro j w
    rw [Finset.sum_eq_single j]
    · simp [controlledUnitary_apply]
    · intro j' _ hj'
      simp [controlledUnitary_apply, Ne.symm hj']
    · intro h
      exact absurd (Finset.mem_univ j) h
  simp only [frobeniusNormSq, Fintype.sum_prod_type, e, h, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]

theorem separableWitness_controlledUnitary [Nonempty J] [Nonempty B] {V : J → Matrix B B ℂ}
    (hV1 : ∀ j, (V j)ᴴ * V j = 1) :
    separableWitness V (fun X => controlledUnitary V * X * (controlledUnitary V)ᴴ) =
      ((2 * Fintype.card J - 1 : ℝ) : ℂ) := by
  have hF : ∑ a, ∑ a', star (controlledUnitary V a' a) * controlledUnitary V a' a =
      ((frobeniusNormSq (controlledUnitary V) : ℝ) : ℂ) := by
    rw [frobeniusNormSq, Complex.ofReal_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun b _ => star_mul_self_eq _
  have hn : (Fintype.card J : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hb : (Fintype.card B : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [separableWitness, fidelityFunctional_ad, traceFunctional_ad, hF, Complex.norm_real,
    Real.norm_eq_abs, sq_abs, frobeniusNormSq_controlledUnitary hV1, Fintype.card_prod,
    Nat.cast_mul,     div_self (pow_ne_zero 2 (mul_ne_zero hn hb)), div_self (mul_ne_zero hn hb)]
  push_cast
  ring

end Controlled

end

end B0149
