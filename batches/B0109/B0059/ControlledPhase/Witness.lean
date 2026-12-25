module

public import B0059.Basic.Sums
public import B0059.ControlledPhase.Chars

@[expose] public section

namespace B0059

open Matrix Statements
open scoped Kronecker

noncomputable section

def traceFun (N : Op (Fin 4 × Target)) : ℂ := (1 / 256 : ℂ) * ∑ a, N 1 a a

def phaseFun (N : Op (Fin 4 × Target)) : ℂ :=
  (1 / 65536 : ℂ) * ∑ a, ∑ b, star (phase a.2 a.1) * phase b.2 b.1 * N (matrixUnit a b) a b

def witness (N : Op (Fin 4 × Target)) : ℂ := 8 * phaseFun N - traceFun N

def diagHalf (K : Matrix (Fin 4) (Fin 4) ℂ) (j : Fin 4) : ℂ := K j j / 2

def phaseCoeffs (L : Matrix Target Target ℂ) (j : Fin 4) : ℂ :=
  (1 / 64 : ℂ) * ∑ w, star (phase w j) * L w w

def normA (K : Matrix (Fin 4) (Fin 4) ℂ) : ℝ := (∑ i, ∑ j, ‖K i j‖ ^ 2) / 4

def normB (L : Matrix Target Target ℂ) : ℝ := (∑ v, ∑ w, ‖L v w‖ ^ 2) / 64

def phaseOverlap (K : Matrix (Fin 4) (Fin 4) ℂ) (L : Matrix Target Target ℂ) : ℝ :=
  2 * ‖∑ j, diagHalf K j * phaseCoeffs L j‖ ^ 2

def productTrace (K : Matrix (Fin 4) (Fin 4) ℂ) (L : Matrix Target Target ℂ) : ℝ :=
  normA K * normB L

theorem traceFun_isSumLinear : IsSumLinear traceFun :=
  (IsSumLinear.sum Finset.univ fun a => isSumLinear_entry 1 a a).const_mul (1 / 256)

theorem isSumLinear_sum_entry {ι Q : Type} (s : Finset Q) (c : Q → ℂ) (Y : Q → Matrix ι ι ℂ)
    (p p' : Q → ι) : IsSumLinear (fun N : Op ι => ∑ q ∈ s, c q * N (Y q) (p q) (p' q)) :=
  IsSumLinear.sum (Φ := fun q N => c q * N (Y q) (p q) (p' q)) s fun q =>
    (isSumLinear_entry (Y q) (p q) (p' q)).const_mul (c q)

theorem phaseFun_isSumLinear : IsSumLinear phaseFun := by
  convert (isSumLinear_sum_entry Finset.univ
    (fun q : (Fin 4 × Target) × (Fin 4 × Target) => star (phase q.1.2 q.1.1) * phase q.2.2 q.2.1)
    (fun q => matrixUnit q.1 q.2) (fun q => q.1) (fun q => q.2)).const_mul (1 / 65536) using 1
  funext N
  rw [phaseFun, Fintype.sum_prod_type (f := fun q : (Fin 4 × Target) × (Fin 4 × Target) =>
    star (phase q.1.2 q.1.1) * phase q.2.2 q.2.1 * N (matrixUnit q.1 q.2) q.1 q.2)]

theorem witness_isSumLinear : IsSumLinear witness := by
  convert (phaseFun_isSumLinear.const_mul 8).add (traceFun_isSumLinear.const_mul (-1)) using 1
  funext N
  rw [witness]
  ring

theorem traceFun_ad (M : Matrix (Fin 4 × Target) (Fin 4 × Target) ℂ) :
    traceFun (fun X => M * X * Mᴴ) = (((1 / 256 : ℝ) * ∑ a, ∑ b, ‖M a b‖ ^ 2 : ℝ) : ℂ) := by
  have h : ∀ a, (M * (1 : Matrix (Fin 4 × Target) (Fin 4 × Target) ℂ) * Mᴴ) a a =
      ((∑ b, ‖M a b‖ ^ 2 : ℝ) : ℂ) := by
    intro a
    rw [Matrix.mul_one, Matrix.mul_apply, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun b _ => by rw [conjTranspose_apply, mul_star_self_eq]
  simp only [traceFun, h]
  push_cast
  ring

theorem phaseFun_ad (M : Matrix (Fin 4 × Target) (Fin 4 × Target) ℂ) :
    phaseFun (fun X => M * X * Mᴴ) =
      (((1 / 65536 : ℝ) * ‖∑ a, star (phase a.2 a.1) * M a a‖ ^ 2 : ℝ) : ℂ) := by
  have h : ∀ a b, (M * matrixUnit a b * Mᴴ) a b = M a a * star (M b b) :=
    fun a b => ad_matrixUnit_apply M a b a b
  simp only [phaseFun, h]
  rw [Complex.ofReal_mul, ← mul_star_self_eq, star_sum, Finset.sum_mul_sum]
  push_cast
  congr 1
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [star_mul', star_star]
  ring

theorem kron_diag_sum (K : Matrix (Fin 4) (Fin 4) ℂ) (L : Matrix Target Target ℂ) :
    ∑ a : Fin 4 × Target, star (phase a.2 a.1) * (K ⊗ₖ L) a a =
      128 * ∑ j, diagHalf K j * phaseCoeffs L j := by
  rw [Fintype.sum_prod_type]
  simp only [kronecker_apply, diagHalf, phaseCoeffs, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun w _ => ?_
  ring

theorem productTrace_ad (K : Matrix (Fin 4) (Fin 4) ℂ) (L : Matrix Target Target ℂ) :
    traceFun (fun X => (K ⊗ₖ L) * X * (K ⊗ₖ L)ᴴ) = (productTrace K L : ℂ) := by
  have e : ∑ a : Fin 4 × Target, ∑ b : Fin 4 × Target, ‖(K ⊗ₖ L) a b‖ ^ 2 =
      (∑ i, ∑ j, ‖K i j‖ ^ 2) * ∑ v, ∑ w, ‖L v w‖ ^ 2 := by
    simp only [kroneckerMap_apply, norm_mul, mul_pow, Fintype.sum_prod_type]
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.sum_mul_sum]
  rw [traceFun_ad, e, productTrace, normA, normB]
  congr 1
  ring

theorem phaseOverlap_ad (K : Matrix (Fin 4) (Fin 4) ℂ) (L : Matrix Target Target ℂ) :
    8 * phaseFun (fun X => (K ⊗ₖ L) * X * (K ⊗ₖ L)ᴴ) = (phaseOverlap K L : ℂ) := by
  have h128 : ‖(128 : ℂ)‖ = 128 := by norm_num
  rw [phaseFun_ad, kron_diag_sum, norm_mul, mul_pow, phaseOverlap, h128]
  push_cast
  ring

theorem witness_ad (K : Matrix (Fin 4) (Fin 4) ℂ) (L : Matrix Target Target ℂ) :
    witness (fun X => (K ⊗ₖ L) * X * (K ⊗ₖ L)ᴴ) =
      ((phaseOverlap K L - productTrace K L : ℝ) : ℂ) := by
  rw [witness, phaseOverlap_ad, productTrace_ad, Complex.ofReal_sub]

theorem norm_diagHalf_sq (K : Matrix (Fin 4) (Fin 4) ℂ) (j : Fin 4) :
    ‖diagHalf K j‖ ^ 2 = ‖K j j‖ ^ 2 / 4 := by
  rw [diagHalf, norm_div, div_pow]
  norm_num

theorem sqNorm_diagHalf_le (K : Matrix (Fin 4) (Fin 4) ℂ) : sqNorm (diagHalf K) ≤ normA K := by
  rw [sqNorm, normA, Finset.sum_congr rfl fun j _ => norm_diagHalf_sq K j, ← Finset.sum_div]
  gcongr with i
  exact Finset.single_le_sum (f := fun j => ‖K i j‖ ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ i)

theorem phaseCoeffs_mul_sum (L : Matrix Target Target ℂ) (j : Fin 4) :
    ∑ w, star (phase w j) * L w w = 64 * phaseCoeffs L j := by
  rw [phaseCoeffs]
  ring

theorem phase_star_sum (L : Matrix Target Target ℂ) (j : Fin 4) :
    ∑ w, phase w j * star (L w w) = 64 * star (phaseCoeffs L j) := by
  simpa only [star_sum, star_mul', star_star, star_ofNat] using
    congrArg star (phaseCoeffs_mul_sum L j)

theorem sum_norm_sub_sq (L : Matrix Target Target ℂ) :
    ∑ w, ‖L w w - ∑ j, phaseCoeffs L j * phase w j‖ ^ 2 =
      ∑ w, ‖L w w‖ ^ 2 - 64 * sqNorm (phaseCoeffs L) := by
  have ha : ∑ w, (∑ j, phaseCoeffs L j * phase w j) * star (L w w) =
      64 * ∑ j, phaseCoeffs L j * star (phaseCoeffs L j) := by
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    calc ∑ w, phaseCoeffs L j * phase w j * star (L w w)
        = phaseCoeffs L j * ∑ w, phase w j * star (L w w) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun w _ => by ring
      _ = 64 * (phaseCoeffs L j * star (phaseCoeffs L j)) := by
          rw [phase_star_sum]
          ring
  have hb : ∑ w, L w w * star (∑ j, phaseCoeffs L j * phase w j) =
      64 * ∑ j, phaseCoeffs L j * star (phaseCoeffs L j) := by
    simp only [star_sum, star_mul', Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    calc ∑ w, L w w * (star (phaseCoeffs L j) * star (phase w j))
        = star (phaseCoeffs L j) * ∑ w, star (phase w j) * L w w := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun w _ => by ring
      _ = 64 * (phaseCoeffs L j * star (phaseCoeffs L j)) := by
          rw [phaseCoeffs_mul_sum]
          ring
  have hc : ∑ w, (∑ j, phaseCoeffs L j * phase w j) * star (∑ j, phaseCoeffs L j * phase w j) =
      64 * ∑ j, phaseCoeffs L j * star (phaseCoeffs L j) := by
    simp only [star_sum, star_mul', Finset.sum_mul_sum]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    have e : ∀ k, ∑ w, phaseCoeffs L j * phase w j * (star (phaseCoeffs L k) * star (phase w k)) =
        if k = j then 64 * (phaseCoeffs L j * star (phaseCoeffs L j)) else 0 := by
      intro k
      calc ∑ w, phaseCoeffs L j * phase w j * (star (phaseCoeffs L k) * star (phase w k))
          = phaseCoeffs L j * star (phaseCoeffs L k) * ∑ w, star (phase w k) * phase w j := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun w _ => by ring
        _ = _ := by
            rw [sum_phase2]
            by_cases hkj : k = j
            · subst hkj
              rw [ite_eq_left rfl, ite_eq_left rfl]
              ring
            · rw [ite_eq_right hkj, ite_eq_right hkj, mul_zero]
    rw [Finset.sum_congr rfl fun k _ => e k, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ j)]
  have hw : ∀ w, ((‖L w w - ∑ j, phaseCoeffs L j * phase w j‖ ^ 2 : ℝ) : ℂ) =
      L w w * star (L w w) - L w w * star (∑ j, phaseCoeffs L j * phase w j) -
        (∑ j, phaseCoeffs L j * phase w j) * star (L w w) +
          (∑ j, phaseCoeffs L j * phase w j) * star (∑ j, phaseCoeffs L j * phase w j) := by
    intro w
    rw [← mul_star_self_eq, star_sub]
    ring
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, Finset.sum_congr rfl fun w _ => hw w]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [ha, hb, hc, Complex.ofReal_sub, Complex.ofReal_sum, Complex.ofReal_mul, sqNorm,
    Complex.ofReal_sum]
  simp only [mul_star_self_eq]
  push_cast
  ring

theorem sum_sq_diag_le (L : Matrix Target Target ℂ) :
    ∑ w, ‖L w w‖ ^ 2 ≤ ∑ v, ∑ w, ‖L v w‖ ^ 2 :=
  Finset.sum_le_sum fun v _ => Finset.single_le_sum (f := fun w => ‖L v w‖ ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ v)

theorem sqNorm_phaseCoeffs_le (L : Matrix Target Target ℂ) : sqNorm (phaseCoeffs L) ≤ normB L := by
  have h := sum_norm_sub_sq L
  have h0 : 0 ≤ ∑ w, ‖L w w - ∑ j, phaseCoeffs L j * phase w j‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hd := sum_sq_diag_le L
  rw [normB]
  linarith

theorem proj_bound (L : Matrix Target Target ℂ) (w : Target) :
    ‖L w w - ∑ j, phaseCoeffs L j * phase w j‖ ^ 2 ≤ 64 * (normB L - sqNorm (phaseCoeffs L)) := by
  have h := sum_norm_sub_sq L
  have h1 : ‖L w w - ∑ j, phaseCoeffs L j * phase w j‖ ^ 2 ≤
      ∑ w, ‖L w w - ∑ j, phaseCoeffs L j * phase w j‖ ^ 2 :=
    Finset.single_le_sum (f := fun w => ‖L w w - ∑ j, phaseCoeffs L j * phase w j‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ w)
  have hd := sum_sq_diag_le L
  rw [normB]
  linarith

theorem phaseOverlap_le (K : Matrix (Fin 4) (Fin 4) ℂ) (L : Matrix Target Target ℂ) :
    0 ≤ phaseOverlap K L ∧ phaseOverlap K L ≤ 2 * sqNorm (diagHalf K) * sqNorm (phaseCoeffs L) := by
  refine ⟨by rw [phaseOverlap]; positivity, ?_⟩
  rw [phaseOverlap, mul_assoc]
  exact mul_le_mul_of_nonneg_left (norm_sum_mul_sq_le _ _ _) (by norm_num)

theorem normA_nonneg (K : Matrix (Fin 4) (Fin 4) ℂ) : 0 ≤ normA K := by
  rw [normA]
  positivity

theorem normB_nonneg (L : Matrix Target Target ℂ) : 0 ≤ normB L := by
  rw [normB]
  positivity

theorem phaseOverlap_le_productTrace (K : Matrix (Fin 4) (Fin 4) ℂ) (L : Matrix Target Target ℂ) :
    phaseOverlap K L ≤ 2 * productTrace K L := by
  obtain ⟨-, h⟩ := phaseOverlap_le K L
  have hk := sqNorm_diagHalf_le K
  have he := sqNorm_phaseCoeffs_le L
  rw [productTrace]
  nlinarith [sqNorm_nonneg (diagHalf K), sqNorm_nonneg (phaseCoeffs L), normA_nonneg K,
    normB_nonneg L]

theorem abs_witness_ad_le (K : Matrix (Fin 4) (Fin 4) ℂ) (L : Matrix Target Target ℂ) :
    |phaseOverlap K L - productTrace K L| ≤ productTrace K L := by
  have h0 := (phaseOverlap_le K L).1
  have h1 := phaseOverlap_le_productTrace K L
  rw [abs_le]
  constructor <;> linarith

theorem traceFun_controlledPhase :
    traceFun (fun X => controlledPhase * X * controlledPhaseᴴ) = 1 := by
  rw [traceFun_ad]
  have h : ∀ a : Fin 4 × Target, ∑ b, ‖controlledPhase a b‖ ^ 2 = 1 := by
    intro a
    rw [Finset.sum_eq_single a]
    · rw [controlledPhase_apply, ite_eq_left rfl, norm_phase, one_pow]
    · intro b _ hb
      rw [controlledPhase_apply, ite_eq_right (Ne.symm hb), norm_zero, zero_pow two_ne_zero]
    · intro h
      exact absurd (Finset.mem_univ a) h
  simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fun, nsmul_eq_mul]
  norm_num

theorem phaseFun_controlledPhase :
    phaseFun (fun X => controlledPhase * X * controlledPhaseᴴ) = 1 := by
  rw [phaseFun_ad]
  have h : ∀ a : Fin 4 × Target, star (phase a.2 a.1) * controlledPhase a a = 1 := by
    intro a
    rw [controlledPhase_apply, ite_eq_left rfl, star_phase_mul_self]
  simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fun, nsmul_eq_mul]
  norm_num

theorem witness_controlledPhase :
    witness (fun X => controlledPhase * X * controlledPhaseᴴ) = 7 := by
  rw [witness, phaseFun_controlledPhase, traceFun_controlledPhase]
  norm_num

end

end B0059
