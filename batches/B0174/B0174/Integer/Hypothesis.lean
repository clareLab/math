module

public import B0174.Integer.Spectral
public import B0174.Rational.Hypothesis

@[expose] public section

namespace B0174

open Matrix Module B0038 Statements

noncomputable section

theorem finrank_le_defect_scaledCauchy {s m h : ℕ} (c : Matrix (Fin s) (Fin s) ℂ)
    (x w : Fin s → ℂ) (hx : Function.Injective x) (hw : ∀ r, w r ≠ 0)
    (hc : ∀ r q : Fin s, ¬ ((r : ℕ) < h ↔ (q : ℕ) < h) → c r q = w r / (x r - x q))
    (I R Q : Finset (Fin s)) (hRI : ∀ r ∈ R, r ∉ I) (hQI : Q ⊆ I)
    (hcross : ∀ r ∈ R, ∀ q ∈ Q, ¬ ((r : ℕ) < h ↔ (q : ℕ) < h)) :
    m * min Q.card R.card ≤
      defect (Matrix.toLin' (scalarTensor (n := m) c)) (blockSpan I) := by
  obtain ⟨Q', hQ'Q, hQ'card⟩ := Finset.exists_subset_card_eq (min_le_left Q.card R.card)
  rw [← hQ'card, ← finrank_blockSpan (m := m) Q']
  refine finrank_le_defect _ ?_
    (LinearMap.funLeft ℂ ℂ (Subtype.val : {y : Fin s × Fin m // y.1 ∈ R} → Fin s × Fin m))
    ?_ ?_
  · intro v hv k hk
    exact hv k fun hk' => hk (hQI (hQ'Q hk'))
  · intro v hv
    rw [LinearMap.mem_ker]
    funext y
    exact hv y.1 (hRI y.1.1 y.2)
  · intro v hv hzero
    have hsum : ∀ r ∈ R, ∀ a : Fin m, ∑ q ∈ Q', v (q, a) / (x r - x q) = 0 := by
      intro r hr a
      have e := congrFun hzero ⟨(r, a), hr⟩
      simp only [LinearMap.funLeft_apply, Matrix.toLin'_apply, Pi.zero_apply] at e
      rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type] at e
      have hrow : ∀ j : Fin s, ∑ b : Fin m,
          scalarTensor (n := m) c (r, a) (j, b) * v (j, b) = c r j * v (j, a) := by
        intro j
        rw [Finset.sum_eq_single a]
        · simp [scalarTensor]
        · intro b _ hb
          simp [scalarTensor, Ne.symm hb]
        · intro ha
          exact absurd (Finset.mem_univ a) ha
      simp only [hrow] at e
      rw [← Finset.sum_subset (Finset.subset_univ Q')] at e
      · have e2 : ∑ q ∈ Q', c r q * v (q, a) = w r * ∑ q ∈ Q', v (q, a) / (x r - x q) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun q hq => ?_
          rw [hc r q (hcross r hr q (hQ'Q hq))]
          ring
        rw [e2] at e
        exact (mul_eq_zero.mp e).resolve_left (hw r)
      · intro j _ hj
        rw [hv (j, a) hj, mul_zero]
    have hR' : ∀ r ∈ R, ∀ q ∈ Q', x r ≠ x q := by
      intro r hr q hq e
      have := hx e
      subst this
      exact hRI r hr (hQI (hQ'Q hq))
    have hcardQ : Q'.card ≤ R.card := by rw [hQ'card]; exact min_le_right _ _
    funext y
    by_cases hy : y.1 ∈ Q'
    · exact eq_zero_of_sum_div_sub_eq_zero R Q' x x (hx.injOn) (hx.injOn) hR' hcardQ
        (fun q => v (q, y.2)) (fun r hr => hsum r hr y.2) y.1 hy
    · exact hv y hy

theorem scaledCauchy_hcross {s m h : ℕ} (hs : s = 2 * h) (c : Matrix (Fin s) (Fin s) ℂ)
    (x w : Fin s → ℂ) (hx : Function.Injective x) (hw : ∀ r, w r ≠ 0)
    (hc : ∀ r q : Fin s, ¬ ((r : ℕ) < h ↔ (q : ℕ) < h) → c r q = w r / (x r - x q))
    (I : Finset (Fin s)) :
    m * min (I.filter fun i : Fin s => (i : ℕ) < h).card
        (h - (I.filter fun i : Fin s => h ≤ (i : ℕ)).card) ≤
      defect (toLin' (scalarTensor (n := m) c)) (blockSpan I) ∧
    m * min (I.filter fun i : Fin s => h ≤ (i : ℕ)).card
        (h - (I.filter fun i : Fin s => (i : ℕ) < h).card) ≤
      defect (toLin' (scalarTensor (n := m) c)) (blockSpan I) := by
  have hh : h ≤ s := by omega
  constructor
  · have hsub : (I.filter fun i : Fin s => h ≤ (i : ℕ)) ⊆
        Finset.univ.filter fun i : Fin s => h ≤ (i : ℕ) :=
      Finset.filter_subset_filter _ (Finset.subset_univ I)
    have hR := Finset.card_sdiff_of_subset hsub
    rw [card_filter_ge_fin hh, show s - h = h by omega] at hR
    rw [← hR]
    refine finrank_le_defect_scaledCauchy c x w hx hw hc I _ _ ?_ (Finset.filter_subset _ _) ?_
    · intro r hr hrI
      rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_filter] at hr
      exact hr.2 ⟨hrI, hr.1.2⟩
    · intro r hr q hq
      rw [Finset.mem_sdiff, Finset.mem_filter] at hr
      rw [Finset.mem_filter] at hq
      have := hr.1.2
      have := hq.2
      omega
  · have hsub : (I.filter fun i : Fin s => (i : ℕ) < h) ⊆
        Finset.univ.filter fun i : Fin s => (i : ℕ) < h :=
      Finset.filter_subset_filter _ (Finset.subset_univ I)
    have hR := Finset.card_sdiff_of_subset hsub
    rw [card_filter_lt_fin hh] at hR
    rw [← hR]
    refine finrank_le_defect_scaledCauchy c x w hx hw hc I _ _ ?_ (Finset.filter_subset _ _) ?_
    · intro r hr hrI
      rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_filter] at hr
      exact hr.2 ⟨hrI, hr.1.2⟩
    · intro r hr q hq
      rw [Finset.mem_sdiff, Finset.mem_filter] at hr
      rw [Finset.mem_filter] at hq
      have := hr.1.2
      have := hq.2
      omega

variable {p : ℕ} [Fact p.Prime] {s h : ℕ} [NeZero s]

def fourierBlocks (p : ℕ) [Fact p.Prime] (s h : ℕ) [NeZero s] :
    Fin 5 → Module.End ℂ (Fin s × Fin (planeCard p) → ℂ) :=
  ![1, toLin' (planeBlockPerm s (elemA p)), toLin' (planeBlockPerm s (cycB p)),
    toLin' (fourierDiag s h (planeCard p)),
    toLin' (scalarTensor (n := planeCard p) ((dft s h)ᴴ * halfDiag s h * dft s h))]

theorem planeBlockPerm_ne_fourierDiag (g : Matrix.SpecialLinearGroup (Fin 3) (ZMod p))
    (hg : ∃ x : ProjPlane p, g • x ≠ x) :
    planeBlockPerm s g ≠ fourierDiag s h (planeCard p) := by
  intro e
  have i0 : Fin s := ⟨0, Nat.pos_of_ne_zero (NeZero.ne s)⟩
  have hb := congrArg (fun X => blockOf X i0 i0) e
  simp only [planeBlockPerm, fourierDiag, blockOf_blockDiag_self] at hb
  obtain ⟨j, hj, h1⟩ := exists_moved g hg
  have := congrFun (congrFun hb (pointPerm g j)) j
  rw [h1, fourierPhase, diagonal_apply_ne _ hj] at this
  exact one_ne_zero this

theorem fourierBlocks_distinct :
    planeBlockPerm s (elemA p) ∉ ({planeBlockPerm s (cycB p), fourierDiag s h (planeCard p)} :
        Finset (Matrix (Fin s × Fin (planeCard p)) (Fin s × Fin (planeCard p)) ℂ)) ∧
      planeBlockPerm s (cycB p) ∉ ({fourierDiag s h (planeCard p)} :
        Finset (Matrix (Fin s × Fin (planeCard p)) (Fin s × Fin (planeCard p)) ℂ)) := by
  refine ⟨?_, ?_⟩
  · rw [Finset.mem_insert, Finset.mem_singleton]
    rintro (e | e)
    · have i0 : Fin s := ⟨0, Nat.pos_of_ne_zero (NeZero.ne s)⟩
      have := congrArg (fun X => blockOf X i0 i0) e
      simp only [planeBlockPerm, blockOf_blockDiag_self] at this
      exact pointMat_elemA_ne_cycB this
    · exact planeBlockPerm_ne_fourierDiag _ elemA_moves e
  · rw [Finset.mem_singleton]
    exact planeBlockPerm_ne_fourierDiag _ cycB_moves

theorem fourier_hblock (hs : s = 2 * h) (hm : 2 * s ≤ planeCard p)
    (W : Submodule ℂ (Fin s × Fin (planeCard p) → ℂ)) :
    ∃ I : Finset (Fin s), (symDim W (blockSpan I) : ℝ) ≤
      4 * (27 * 39600 ^ 2) * (defect (fourierBlocks p s h 1) W +
        defect (fourierBlocks p s h 2) W + defect (fourierBlocks p s h 3) W : ℝ) +
        2 * (675 * (s : ℝ) ^ 2) := by
  obtain ⟨hd1, hd2⟩ := fourierBlocks_distinct (p := p) (s := s) (h := h)
  have hsum : ∀ f : Matrix (Fin s × Fin (planeCard p)) (Fin s × Fin (planeCard p)) ℂ → ℝ,
      ∑ B ∈ ({planeBlockPerm s (elemA p), planeBlockPerm s (cycB p),
        fourierDiag s h (planeCard p)} :
        Finset (Matrix (Fin s × Fin (planeCard p)) (Fin s × Fin (planeCard p)) ℂ)), f B =
        f (planeBlockPerm s (elemA p)) + f (planeBlockPerm s (cycB p)) +
          f (fourierDiag s h (planeCard p)) := by
    intro f
    rw [Finset.sum_insert hd1, Finset.sum_insert hd2, Finset.sum_singleton, add_assoc]
  have hunit : ∀ M : Fin s → Matrix (Fin (planeCard p)) (Fin (planeCard p)) ℂ,
      (∀ i, M i * (M i)ᴴ = 1) → (∀ i, (M i)ᴴ * M i = 1) →
      blockDiag M ∈ unitary _ ∧ ∀ i j a b, i ≠ j → blockDiag M (i, a) (j, b) = 0 := by
    intro M h1 h2
    refine ⟨Unitary.mem_iff.mpr ⟨?_, ?_⟩, fun i j a b hij => ?_⟩
    · rw [Matrix.star_eq_conjTranspose]
      exact blockDiag_unitary' M h2
    · rw [Matrix.star_eq_conjTranspose]
      exact blockDiag_unitary M h1
    · simp [blockDiag, hij]
  obtain ⟨I, hI⟩ := blockLemma s (planeCard p) (27 * 39600 ^ 2) (675 * (s : ℝ) ^ 2)
    (by positivity) (by positivity)
    {planeBlockPerm s (elemA p), planeBlockPerm s (cycB p), fourierDiag s h (planeCard p)}
    (by
      intro B hB
      rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hB
      rcases hB with rfl | rfl | rfl
      · exact hunit _ (fun _ => pointMat_unitary _) (fun _ => pointMat_unitary' _)
      · exact hunit _ (fun _ => pointMat_unitary _) (fun _ => pointMat_unitary' _)
      · exact hunit _ fourierPhase_unitary fourierPhase_unitary')
    (by
      intro P hP hP2
      rw [hsum]
      exact fourierBlock_spectral hs hm P hP hP2)
    W
  refine ⟨I, ?_⟩
  rw [hsum] at hI
  simp only [expansion_eq_defect] at hI
  exact hI

theorem fourier_hcross (hs : s = 2 * h) (I : Finset (Fin s)) :
    planeCard p * min (I.filter fun i : Fin s => (i : ℕ) < h).card
        (h - (I.filter fun i : Fin s => h ≤ (i : ℕ)).card) ≤
      defect (fourierBlocks p s h 4) (blockSpan I) ∧
    planeCard p * min (I.filter fun i : Fin s => h ≤ (i : ℕ)).card
        (h - (I.filter fun i : Fin s => (i : ℕ) < h).card) ≤
      defect (fourierBlocks p s h 4) (blockSpan I) := by
  have hinj : Function.Injective fun r : Fin s => ZMod.stdAddChar ((freq h r : ℕ) : ZMod s) :=
    fun r q e => freq_cast_injective hs (ZMod.injective_stdAddChar e)
  exact scaledCauchy_hcross hs _ (fun r => ZMod.stdAddChar ((freq h r : ℕ) : ZMod s))
    (fun r => 2 * ZMod.stdAddChar ((freq h r : ℕ) : ZMod s) / s) hinj
    (fun r => div_ne_zero (mul_ne_zero two_ne_zero (stdAddChar_ne_zero _))
      (Nat.cast_ne_zero.mpr (NeZero.ne s)))
    (fun r q hrq => dft_half_dft_cross hs hrq) I

theorem fourierBlocks_hypothesis (hs : s = 2 * h) (hm : 2 * s ≤ planeCard p)
    (W : Submodule ℂ (Fin s × Fin (planeCard p) → ℂ)) :
    ((min (finrank ℂ W) (finrank ℂ (Fin s × Fin (planeCard p) → ℂ) - finrank ℂ W) : ℕ) : ℝ) /
        2 ≤
      (defect (fourierBlocks p s h 4) W : ℝ) + 6 * (27 * 39600 ^ 2) *
        (defect (fourierBlocks p s h 1) W + defect (fourierBlocks p s h 2) W +
          defect (fourierBlocks p s h 3) W) + 3 * (675 * (s : ℝ) ^ 2) :=
  graded_hypothesis_of_blocks hs (fourierBlocks p s h) _ _ (fun W => fourier_hblock hs hm W)
    (fun I => fourier_hcross hs I) W

def baseMap (p : ℕ) [Fact p.Prime] (s h : ℕ) [NeZero s] :
    Fin 5 → (Fin s × Fin (planeCard p) → Option (Fin s × Fin (planeCard p))) :=
  ![some, fun x => some (fiberPerm s (planeCard p) (pointPerm (elemA p)) x),
    fun x => some (fiberPerm s (planeCard p) (pointPerm (cycB p)) x),
    fun x => some (twistPerm s (planeCard p) x), halfMap s h (planeCard p)]

theorem fourierChange_intertwine (hs : s = 2 * h) (i : Fin 5) :
    (fourierChange s h (planeCard p))ᴴ * pmat ℂ (baseMap p s h i) =
      Matrix.toLin'.symm (fourierBlocks p s h i) * (fourierChange s h (planeCard p))ᴴ := by
  have hU := fourierChange_unitary (m := planeCard p) hs
  have hU' := fourierChange_unitary' (m := planeCard p) hs
  have hperm : ∀ g : Matrix.SpecialLinearGroup (Fin 3) (ZMod p),
      pmat ℂ (fun x => some (fiberPerm s (planeCard p) (pointPerm g) x)) =
        planeBlockPerm s g := fun g => by
    rw [pmat_fiberPerm]
    rfl
  have hcomm : ∀ g : Matrix.SpecialLinearGroup (Fin 3) (ZMod p),
      (fourierChange s h (planeCard p))ᴴ * planeBlockPerm s g =
        planeBlockPerm s g * (fourierChange s h (planeCard p))ᴴ := fun g => by
    rw [fourierChange, conjTranspose_scalarTensor, planeBlockPerm,
      blockDiag_const_comm_scalarTensor]
  fin_cases i
  · show _ * pmat ℂ some = Matrix.toLin'.symm 1 * _
    rw [pmat_some, Matrix.mul_one]
    have h1 : Matrix.toLin'.symm (1 : Module.End ℂ (Fin s × Fin (planeCard p) → ℂ)) = 1 := by
      rw [LinearEquiv.symm_apply_eq, Matrix.toLin'_one]
      rfl
    change _ = Matrix.toLin'.symm (1 : Module.End ℂ (Fin s × Fin (planeCard p) → ℂ)) * _
    rw [h1, Matrix.one_mul]
  · show _ * pmat ℂ (fun x => some (fiberPerm s (planeCard p) (pointPerm (elemA p)) x)) =
      Matrix.toLin'.symm (toLin' (planeBlockPerm s (elemA p))) * _
    rw [hperm, LinearEquiv.symm_apply_apply, hcomm]
  · show _ * pmat ℂ (fun x => some (fiberPerm s (planeCard p) (pointPerm (cycB p)) x)) =
      Matrix.toLin'.symm (toLin' (planeBlockPerm s (cycB p))) * _
    rw [hperm, LinearEquiv.symm_apply_apply, hcomm]
  · show _ * pmat ℂ (fun x => some (twistPerm s (planeCard p) x)) =
      Matrix.toLin'.symm (toLin' (fourierDiag s h (planeCard p))) * _
    rw [LinearEquiv.symm_apply_apply]
    calc (fourierChange s h (planeCard p))ᴴ * pmat ℂ (fun x => some (twistPerm s (planeCard p) x))
        = (fourierChange s h (planeCard p))ᴴ *
            (pmat ℂ (fun x => some (twistPerm s (planeCard p) x)) *
              fourierChange s h (planeCard p)) * (fourierChange s h (planeCard p))ᴴ := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, hU, Matrix.mul_one]
      _ = _ := by
          rw [twist_mul_fourierChange, ← Matrix.mul_assoc, hU', Matrix.one_mul]
  · show _ * pmat ℂ (halfMap s h (planeCard p)) =
      Matrix.toLin'.symm (toLin' (scalarTensor (n := planeCard p)
        ((dft s h)ᴴ * halfDiag s h * dft s h))) * _
    rw [LinearEquiv.symm_apply_apply, pmat_halfMap, fourierChange, conjTranspose_scalarTensor,
      scalarTensor_mul, scalarTensor_mul, Matrix.mul_assoc, dft_mul_conjTranspose hs,
      Matrix.mul_one]

theorem conjTranspose_fourierChange_injective (hs : s = 2 * h) :
    Function.Injective (toLin' (fourierChange s h (planeCard p))ᴴ) := by
  intro v w e
  have h1 := congrArg (toLin' (fourierChange s h (planeCard p))) e
  rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← Matrix.toLin'_mul,
    fourierChange_unitary hs, Matrix.toLin'_one] at h1
  exact h1

theorem baseMap_hypothesis (hs : s = 2 * h) (hm : 2 * s ≤ planeCard p)
    (W : Submodule ℂ (Fin s × Fin (planeCard p) → ℂ)) :
    ((min (finrank ℂ W) (finrank ℂ (Fin s × Fin (planeCard p) → ℂ) - finrank ℂ W) : ℕ) : ℝ) /
        2 ≤
      (defect (toLin' (pmat ℂ (baseMap p s h 4))) W : ℝ) + 6 * (27 * 39600 ^ 2) *
        (defect (toLin' (pmat ℂ (baseMap p s h 1))) W +
          defect (toLin' (pmat ℂ (baseMap p s h 2))) W +
          defect (toLin' (pmat ℂ (baseMap p s h 3))) W) + 3 * (675 * (s : ℝ) ^ 2) := by
  refine gradedHypothesis_of_injective (toLin' (fourierChange s h (planeCard p))ᴴ)
    (conjTranspose_fourierChange_injective hs) rfl (fourierBlocks p s h)
    (fun i => toLin' (pmat ℂ (baseMap p s h i))) (fun i => ?_) _ _
    (fourierBlocks_hypothesis hs hm) W
  rw [← Matrix.toLin'_mul, fourierChange_intertwine hs i, Matrix.toLin'_mul,
    LinearEquiv.apply_symm_apply]

end

end B0174
