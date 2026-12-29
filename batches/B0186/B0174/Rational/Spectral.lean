module

public import B0174.Rational.PlaneRep
public import B0174.Rational.HilbertSchmidt
public import B0174.Gap.Main
public import B0174.Block.Scaling

@[expose] public section

namespace B0174

open Matrix Finset Statements

noncomputable section

variable {p : ℕ} [Fact p.Prime] (s : ℕ)

def planeBlockRep (g : Matrix.SpecialLinearGroup (Fin 3) (ZMod p)) :
    Matrix (Fin s × Fin (planeDim p)) (Fin s × Fin (planeDim p)) ℂ :=
  blockDiag fun _ => planeRep g

theorem planeBlockRep_mul (g h : Matrix.SpecialLinearGroup (Fin 3) (ZMod p)) :
    planeBlockRep s (g * h) = planeBlockRep s g * planeBlockRep s h := by
  rw [planeBlockRep, planeBlockRep, planeBlockRep, blockDiag_mul, planeRep_mul]

theorem planeBlockRep_one :
    planeBlockRep s (1 : Matrix.SpecialLinearGroup (Fin 3) (ZMod p)) = 1 := by
  rw [planeBlockRep, planeRep_one, blockDiag_one]

theorem planeBlockRep_unitary (g : Matrix.SpecialLinearGroup (Fin 3) (ZMod p)) :
    planeBlockRep s g * (planeBlockRep s g)ᴴ = 1 :=
  blockDiag_unitary _ fun _ => planeRep_mul_conjTranspose g

theorem planeBlockRep_unitary' (g : Matrix.SpecialLinearGroup (Fin 3) (ZMod p)) :
    (planeBlockRep s g)ᴴ * planeBlockRep s g = 1 :=
  blockDiag_unitary' _ fun _ => conjTranspose_planeRep_mul g

def planeRepHS : Matrix.SpecialLinearGroup (Fin 3) (ZMod p) →*
    (EuclideanSpace ℂ ((Fin s × Fin (planeDim p)) × (Fin s × Fin (planeDim p))) →ₗᵢ[ℂ]
      EuclideanSpace ℂ ((Fin s × Fin (planeDim p)) × (Fin s × Fin (planeDim p)))) :=
  conjRep (planeBlockRep s) (planeBlockRep_mul s) (planeBlockRep_one s) (planeBlockRep_unitary s)
    (planeBlockRep_unitary' s)

def powerBlockRep : Matrix (Fin s × Fin (planeDim p)) (Fin s × Fin (planeDim p)) ℂ :=
  blockDiag fun i : Fin s => planeRep (elementarySL 0 1 ((((i : ℕ) + 1 : ℕ) : ZMod p)))

variable {s}

def blockTrace (L : Matrix (Fin s × Fin (planeDim p)) (Fin s × Fin (planeDim p)) ℂ) :
    Matrix (Fin s) (Fin s) ℂ :=
  Matrix.of fun i j => (∑ k, L (i, k) (j, k)) / planeDim p

theorem planeDim_ne_zero : (planeDim p : ℂ) ≠ 0 := by
  rw [planeDim_eq]
  have := (Fact.out : p.Prime).pos
  exact Nat.cast_ne_zero.mpr (by positivity)

theorem sum_sub_blockTrace (L : Matrix (Fin s × Fin (planeDim p)) (Fin s × Fin (planeDim p)) ℂ)
    (i j : Fin s) :
    ∑ k, (L - scalarTensor (n := planeDim p) (blockTrace L)) (i, k) (j, k) = 0 := by
  have hm := planeDim_ne_zero (p := p)
  have e : ∀ X : ℂ, (planeDim p : ℂ) * (X / planeDim p) = X := fun X => by
    rw [mul_div_assoc', mul_div_cancel_left₀ X hm]
  simp [scalarTensor, blockTrace, Finset.sum_sub_distrib, e]

theorem inner_invariant_eq_zero
    (L : Matrix (Fin s × Fin (planeDim p)) (Fin s × Fin (planeDim p)) ℂ)
    (u : EuclideanSpace ℂ ((Fin s × Fin (planeDim p)) × (Fin s × Fin (planeDim p))))
    (hu : ∀ g, planeRepHS s g u = u) :
    inner ℂ u (toEuclid (L - scalarTensor (blockTrace L))) = 0 := by
  set M := ofEuclid u with hMdef
  have hu' : u = toEuclid M := (toEuclid_ofEuclid u).symm
  have hcomm : ∀ g, planeBlockRep s g * M = M * planeBlockRep s g := by
    intro g
    have h := hu g
    rw [hu', planeRepHS, conjRep_toEuclid] at h
    have h' := congrArg ofEuclid h
    rw [ofEuclid_toEuclid, ofEuclid_toEuclid] at h'
    calc planeBlockRep s g * M
        = planeBlockRep s g * M * ((planeBlockRep s g)ᴴ * planeBlockRep s g) := by
          rw [planeBlockRep_unitary', Matrix.mul_one]
      _ = planeBlockRep s g * M * (planeBlockRep s g)ᴴ * planeBlockRep s g := by
          simp only [Matrix.mul_assoc]
      _ = M * planeBlockRep s g := by rw [h']
  have hblock : ∀ i j, blockOf M i j = ((blockOf M i j).trace / planeDim p) • 1 :=
    fun i j => eq_smul_one_of_commute _ fun g => by
      ext k l
      have e := congrFun (congrFun (hcomm g) (i, k)) (j, l)
      rw [planeBlockRep, blockDiag_mul_apply, mul_blockDiag_apply] at e
      exact e.symm
  have hM : M = scalarTensor (Matrix.of fun i j => (blockOf M i j).trace / planeDim p) :=
    eq_scalarTensor_of_blocks M _ fun i j => hblock i j
  rw [hu', hM]
  exact inner_scalarTensor_eq_zero _ _ (sum_sub_blockTrace L)

theorem hsSq_sub_blockTrace_le
    (L : Matrix (Fin s × Fin (planeDim p)) (Fin s × Fin (planeDim p)) ℂ) :
    hsSq (L - scalarTensor (blockTrace L)) ≤
      39600 ^ 2 * (hsSq (planeBlockRep s (elemA p) * L - L * planeBlockRep s (elemA p)) +
        hsSq (planeBlockRep s (cycB p) * L - L * planeBlockRep s (cycB p))) := by
  set X := L - scalarTensor (blockTrace L) with hX
  have hgap := sl3SpectralGap p _ (planeRepHS s) (toEuclid X)
    (fun u hu => inner_invariant_eq_zero L u hu)
  have hdisp : ∀ g, ‖planeRepHS s g (toEuclid X) - toEuclid X‖ ^ 2 =
      hsSq (planeBlockRep s g * L - L * planeBlockRep s g) := by
    intro g
    rw [planeRepHS, conjRep_toEuclid, ← toEuclid_sub, norm_toEuclid_sq,
      norm_conj_sub _ _ (planeBlockRep_unitary s g) (planeBlockRep_unitary' s g)]
    congr 1
    rw [hX, Matrix.mul_sub, Matrix.sub_mul, planeBlockRep, blockDiag_const_comm_scalarTensor]
    abel
  set A := ‖planeRepHS s (elemA p) (toEuclid X) - toEuclid X‖ with hAdef
  set B := ‖planeRepHS s (cycB p) (toEuclid X) - toEuclid X‖ with hBdef
  rw [← hdisp (elemA p), ← hdisp (cycB p), ← norm_toEuclid_sq]
  have h0 : 0 ≤ ‖toEuclid X‖ := norm_nonneg _
  have hsq := pow_le_pow_left₀ h0 hgap 2
  have hA0 : 0 ≤ A := norm_nonneg _
  have hB0 : 0 ≤ B := norm_nonneg _
  have hmax : (max A B) ^ 2 ≤ A ^ 2 + B ^ 2 := by
    rcases max_cases A B with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> nlinarith
  nlinarith [hsq, hmax]

theorem hsSq_planeRep_sub (g h : Matrix.SpecialLinearGroup (Fin 3) (ZMod p)) :
    hsSq (planeRep g - planeRep h) = 2 * planeDim p - 2 * (planeRep (g⁻¹ * h)).trace.re := by
  have e1 : (planeRep g)ᴴ * planeRep h = planeRep (g⁻¹ * h) := by
    rw [conjTranspose_planeRep, planeRep_mul]
  have e2 : (planeRep h)ᴴ * planeRep g = ((planeRep g)ᴴ * planeRep h)ᴴ := by
    rw [conjTranspose_mul, conjTranspose_conjTranspose]
  rw [hsSq_eq_re_trace, conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
    conjTranspose_planeRep_mul g, conjTranspose_planeRep_mul h, e2, e1, trace_sub, trace_sub,
    trace_sub, trace_conjTranspose, trace_one, Fintype.card_fin]
  simp only [Complex.sub_re, Complex.natCast_re, Complex.star_def, Complex.conj_re]
  ring

theorem planeDim_le_hsSq_sub (k : ZMod p) (hk : k ≠ 0)
    (g h : Matrix.SpecialLinearGroup (Fin 3) (ZMod p)) (hgh : g⁻¹ * h = elementarySL 0 1 k) :
    (planeDim p : ℝ) ≤ hsSq (planeRep g - planeRep h) := by
  rw [hsSq_planeRep_sub, hgh, trace_planeRep]
  have hfix := card_fixed_le k hk
  simp only [Complex.sub_re, Complex.natCast_re, Complex.one_re]
  have hm : (planeDim p : ℝ) = p ^ 2 + p := by
    rw [planeDim_eq]
    push_cast
    ring
  rw [hm]
  have hf : ((univ.filter fun x : ProjPlane p => elementarySL 0 1 k • x = x).card : ℝ) ≤
      p + 1 := by exact_mod_cast hfix
  have hp : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  nlinarith

theorem elementarySL_inv_mul (t t' : ZMod p) :
    (elementarySL 0 1 t)⁻¹ * elementarySL 0 1 t' = elementarySL 0 1 (t' - t) := by
  have hinv : (elementarySL (0 : Fin 3) 1 t)⁻¹ = elementarySL 0 1 (-t) :=
    inv_eq_of_mul_eq_one_right (elementarySL_mul_neg (by decide) t)
  rw [hinv, elementarySL_add (by decide), neg_add_eq_sub]

theorem natCast_sub_ne_zero (hs : s < p) {i j : Fin s} (hij : i ≠ j) :
    ((((j : ℕ) + 1 : ℕ) : ZMod p) - (((i : ℕ) + 1 : ℕ) : ZMod p)) ≠ 0 := by
  intro h
  rw [sub_eq_zero, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)] at h
  exact hij (Fin.ext (by omega))

theorem blockOf_sub (X Y : Matrix (Fin s × Fin (planeDim p)) (Fin s × Fin (planeDim p)) ℂ)
    (i j : Fin s) : blockOf (X - Y) i j = blockOf X i j - blockOf Y i j := by
  ext k l
  rfl

theorem blockOf_blockDiag_mul (M : Fin s → Matrix (Fin (planeDim p)) (Fin (planeDim p)) ℂ)
    (X : Matrix (Fin s × Fin (planeDim p)) (Fin s × Fin (planeDim p)) ℂ) (i j : Fin s) :
    blockOf (blockDiag M * X) i j = M i * blockOf X i j := by
  ext k l
  exact blockDiag_mul_apply M X i j k l

theorem blockOf_mul_blockDiag (M : Fin s → Matrix (Fin (planeDim p)) (Fin (planeDim p)) ℂ)
    (X : Matrix (Fin s × Fin (planeDim p)) (Fin s × Fin (planeDim p)) ℂ) (i j : Fin s) :
    blockOf (X * blockDiag M) i j = blockOf X i j * M j := by
  ext k l
  exact mul_blockDiag_apply M X i j k l

theorem offDiag_le_commutator (hs : s < p) (c : Matrix (Fin s) (Fin s) ℂ) :
    (planeDim p : ℝ) * ∑ i, ∑ j, ‖(if i = j then 0 else c i j)‖ ^ 2 ≤
      hsSq (powerBlockRep (p := p) s * scalarTensor c - scalarTensor c * powerBlockRep s) := by
  rw [hsSq_blocks, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [blockOf_sub, powerBlockRep, blockOf_blockDiag_mul, blockOf_mul_blockDiag,
    blockOf_scalarTensor, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul,
    ← smul_sub, hsSq_smul_matrix]
  by_cases hij : i = j
  · rw [ite_eq_left hij, norm_zero]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
    exact mul_nonneg (sq_nonneg _) (hsSq_nonneg _)
  · rw [ite_eq_right hij, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg ‖c i j‖)
    refine planeDim_le_hsSq_sub _ (natCast_sub_ne_zero hs hij) _ _ ?_
    exact elementarySL_inv_mul _ _

theorem powerBlockRep_unitary : powerBlockRep (p := p) s * (powerBlockRep s)ᴴ = 1 :=
  blockDiag_unitary _ fun _ => planeRep_mul_conjTranspose _

theorem powerBlockRep_unitary' : (powerBlockRep (p := p) s)ᴴ * powerBlockRep s = 1 :=
  blockDiag_unitary' _ fun _ => conjTranspose_planeRep_mul _

theorem planeBlock_spectral (hs : s < p)
    (P : Matrix (Fin s × Fin (planeDim p)) (Fin s × Fin (planeDim p)) ℂ) :
    hsSq (P - ∑ i, ((∑ a, P (i, a) (i, a)) / (planeDim p : ℂ)) • blockProj i) ≤
      9 * 39600 ^ 2 * (hsSq (planeBlockRep s (elemA p) * P - P * planeBlockRep s (elemA p)) +
        hsSq (planeBlockRep s (cycB p) * P - P * planeBlockRep s (cycB p)) +
        hsSq (powerBlockRep s * P - P * powerBlockRep s)) := by
  set c := blockTrace P with hc
  set e : Matrix (Fin s) (Fin s) ℂ := Matrix.of fun i j => if i = j then 0 else c i j with he
  set X := P - scalarTensor c with hX
  have hD : ∑ i, ((∑ a, P (i, a) (i, a)) / (planeDim p : ℂ)) • blockProj (m := planeDim p) i =
      scalarTensor c - scalarTensor e := by
    rw [sum_smul_blockProj]
    ext ⟨i, k⟩ ⟨j, l⟩
    simp only [diagonal_apply, Matrix.sub_apply, scalarTensor, Matrix.of_apply, he, hc,
      blockTrace, Prod.mk.injEq]
    by_cases hij : i = j <;> by_cases hkl : k = l <;> simp [hij, hkl]
  have hsplit : P - ∑ i, ((∑ a, P (i, a) (i, a)) / (planeDim p : ℂ)) •
      blockProj (m := planeDim p) i =
      X + scalarTensor e := by
    rw [hD, hX]
    abel
  have horth : inner ℂ (toEuclid X) (toEuclid (scalarTensor e)) = 0 :=
    inner_eq_zero_symm.mp (inner_scalarTensor_eq_zero e X (sum_sub_blockTrace P))
  have hpy : hsSq (X + scalarTensor e) = hsSq X + hsSq (scalarTensor (n := planeDim p) e) := by
    rw [← norm_toEuclid_sq, ← norm_toEuclid_sq, ← norm_toEuclid_sq]
    have : toEuclid (X + scalarTensor e) = toEuclid X + toEuclid (scalarTensor e) := by
      ext x
      simp [toEuclid]
    rw [this, sq, sq, sq]
    exact norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
  have hst : hsSq (scalarTensor (n := planeDim p) e) ≤
      hsSq (powerBlockRep (p := p) s * scalarTensor c - scalarTensor c * powerBlockRep s) := by
    rw [hsSq_scalarTensor]
    have := offDiag_le_commutator hs c
    simpa [he] using this
  have hcomm : powerBlockRep (p := p) s * scalarTensor c - scalarTensor c * powerBlockRep s =
      (powerBlockRep s * P - P * powerBlockRep s) -
        (powerBlockRep s * X - X * powerBlockRep s) := by
    rw [hX, Matrix.mul_sub, Matrix.sub_mul]
    abel
  have h2 := hsSq_commutator_le (powerBlockRep s) X powerBlockRep_unitary powerBlockRep_unitary'
  have h3 : Real.sqrt (hsSq ((powerBlockRep s * P - P * powerBlockRep s) -
      (powerBlockRep s * X - X * powerBlockRep s))) ≤
      Real.sqrt (hsSq (powerBlockRep s * P - P * powerBlockRep s)) +
        Real.sqrt (hsSq (powerBlockRep s * X - X * powerBlockRep s)) := by
    rw [← norm_toEuclid_sq, ← norm_toEuclid_sq, ← norm_toEuclid_sq,
      Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _),
      toEuclid_sub]
    exact norm_sub_le _ _
  rw [← hcomm] at h3
  have hα0 := Real.sqrt_nonneg (hsSq (powerBlockRep s * P - P * powerBlockRep s))
  have hε0 := Real.sqrt_nonneg (hsSq X)
  have hQ : hsSq (powerBlockRep (p := p) s * scalarTensor c - scalarTensor c * powerBlockRep s) ≤
      (Real.sqrt (hsSq (powerBlockRep s * P - P * powerBlockRep s)) +
        2 * Real.sqrt (hsSq X)) ^ 2 := by
    have h0 := hsSq_nonneg
      (powerBlockRep (p := p) s * scalarTensor c - scalarTensor c * powerBlockRep s)
    rw [← Real.sq_sqrt h0]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (by linarith) 2
  have hE : Real.sqrt (hsSq X) ^ 2 = hsSq X := Real.sq_sqrt (hsSq_nonneg _)
  have hA : Real.sqrt (hsSq (powerBlockRep s * P - P * powerBlockRep s)) ^ 2 =
      hsSq (powerBlockRep s * P - P * powerBlockRep s) := Real.sq_sqrt (hsSq_nonneg _)
  have hgap : hsSq X ≤
      39600 ^ 2 * (hsSq (planeBlockRep s (elemA p) * P - P * planeBlockRep s (elemA p)) +
        hsSq (planeBlockRep s (cycB p) * P - P * planeBlockRep s (cycB p))) :=
    hsSq_sub_blockTrace_le P
  rw [hsplit, hpy]
  have h1 := hsSq_nonneg (planeBlockRep s (elemA p) * P - P * planeBlockRep s (elemA p))
  have h4 := hsSq_nonneg (planeBlockRep s (cycB p) * P - P * planeBlockRep s (cycB p))
  nlinarith [sq_nonneg (Real.sqrt (hsSq (powerBlockRep s * P - P * powerBlockRep s)) -
    2 * Real.sqrt (hsSq X)),
    sq_nonneg (Real.sqrt (hsSq (powerBlockRep s * P - P * powerBlockRep s)))]

end

end B0174
