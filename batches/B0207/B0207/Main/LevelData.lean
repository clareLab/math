module

public import B0207.Recovery.SingleLevel
public import B0207.Lifts.Paths

@[expose] public section

namespace B0207

noncomputable section

open Filter Topology
open scoped RealInnerProductSpace

section Inclusion

variable {I J : Type*} [Fintype I] [Fintype J] {κ : J → ℕ}

def blockInclusion (δ : J → ℝ) (x : PiLp 2 fun β : I × J => BlockHilbert (κ β.2)) :
    BlockSum I J κ δ :=
  WithLp.toLp 2 fun β => toBlockSpace (κ β.2) (δ β.2) (x β)

theorem norm_blockInclusion_le (δ : J → ℝ) (x : PiLp 2 fun β : I × J => BlockHilbert (κ β.2)) :
    ‖blockInclusion δ x‖ ≤ ‖x‖ := by
  refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) ?_
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_le_sum fun β _ => ?_
  simp only [blockInclusion, PiLp.toLp_apply, norm_toBlockSpace]
  exact pow_le_pow_left₀ (blockNorm_nonneg _ _ _) (blockNorm_le_norm _ _ _) 2

theorem yNorm_eq_norm (δ : J → ℝ) (W : I × J → WeightedPoints) :
    yNorm (fun β : I × J => κ β.2) (fun β => δ β.2) W =
      ‖(WithLp.toLp 2 fun β => toBlockSpace (κ β.2) (δ β.2)
        (synthesisVector (fun β : I × J => κ β.2) (fun β => δ β.2) W β) : BlockSum I J κ δ)‖ := by
  rw [PiLp.norm_eq_of_L2]
  rfl

theorem yNorm_diffPoints_le (δ : J → ℝ) (L₁ L₂ L₃ : BlockLift I J κ) :
    yNorm (fun β : I × J => κ β.2) (fun β => δ β.2)
      (diffPoints (diffPoints (fun β => (L₁ β).2) (fun β => (L₂ β).2)) fun β => (L₃ β).2) ≤
      ‖liftValue δ L₁ - liftValue δ L₂ - liftValue δ L₃‖ + ‖hPart L₁ - hPart L₂ - hPart L₃‖ := by
  rw [yNorm_eq_norm]
  have e : (WithLp.toLp 2 fun β => toBlockSpace (κ β.2) (δ β.2)
      (synthesisVector (fun β : I × J => κ β.2) (fun β => δ β.2)
        (diffPoints (diffPoints (fun β => (L₁ β).2) (fun β => (L₂ β).2)) fun β => (L₃ β).2) β) :
        BlockSum I J κ δ) = (liftValue δ L₁ - liftValue δ L₂ - liftValue δ L₃) -
          blockInclusion δ (hPart L₁ - hPart L₂ - hPart L₃) := by
    refine PiLp.ext fun β => ?_
    dsimp only
    rw [synthesisVector_diffPoints, synthesisVector_diffPoints]
    simp only [PiLp.sub_apply, liftValue, blockInclusion, hPart, map_sub,
      map_add, synthesisVector]
    abel
  rw [e]
  exact (norm_sub_le _ _).trans (add_le_add le_rfl (norm_blockInclusion_le δ _))

theorem norm_liftValue_sub_le_yNorm (δ : J → ℝ) (L : BlockLift I J κ) :
    ‖liftValue δ L‖ - ‖hPart L‖ ≤
      yNorm (fun β : I × J => κ β.2) (fun β => δ β.2) (fun β => (L β).2) := by
  rw [yNorm_eq_norm]
  have e : (WithLp.toLp 2 fun β => toBlockSpace (κ β.2) (δ β.2)
      (synthesisVector (fun β : I × J => κ β.2) (fun β => δ β.2) (fun β => (L β).2) β) :
        BlockSum I J κ δ) = liftValue δ L - blockInclusion δ (hPart L) := by
    refine PiLp.ext fun β => ?_
    simp only [PiLp.toLp_apply, PiLp.sub_apply, liftValue, blockInclusion, hPart, map_add,
      synthesisVector]
    abel
  rw [e]
  have h1 := norm_sub_norm_le (liftValue δ L) (blockInclusion δ (hPart L))
  have h2 := norm_blockInclusion_le δ (hPart L)
  linarith

theorem norm_ellPart_le (L : BlockLift I J κ) : ‖ellPart L‖ ≤ ‖liftPair L‖ := by
  have h := (norm_parts_sub_le L L 0).2
  simpa using h

theorem weightedEll_lift_le {t : I × J → ℝ} (L : BlockLift I J κ) :
    weightedEll t (fun β => (L β).2) ≤ Real.sqrt (∑ β, t β ^ 2) * ‖liftPair L‖ := by
  have h2 : weightedEll t (fun β => (L β).2) ≤ Real.sqrt (∑ β, t β ^ 2) * ‖ellPart L‖ := by
    rw [EuclideanSpace.norm_eq]
    have h := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ t fun β => listLOneNorm (L β).2
    simpa [weightedEll, ellPart, Real.norm_eq_abs, sq_abs] using h
  exact h2.trans (mul_le_mul_of_nonneg_left (norm_ellPart_le L) (Real.sqrt_nonneg _))

theorem sqrt_sum_add_sq_le (x y : EuclideanSpace ℝ (I × J)) :
    Real.sqrt (∑ β, (x β + y β) ^ 2) ≤ ‖x‖ + ‖y‖ := by
  have e : Real.sqrt (∑ β, (x β + y β) ^ 2) = ‖x + y‖ := by
    rw [EuclideanSpace.norm_eq]
    simp [Real.norm_eq_abs, sq_abs]
  rw [e]
  exact norm_add_le x y

end Inclusion

theorem fst_pathProduct_of_mul_eq {g h : ℝ × ℝ × ℝ} {p : List (Fin 2 × ℝ)}
    (hp : heisenbergMul g (pathProduct p) = h) : (pathProduct p).1 = h.1 - g.1 := by
  rw [← hp]
  simp [heisenbergMul]

theorem snd_fst_pathProduct_of_mul_eq {g h : ℝ × ℝ × ℝ} {p : List (Fin 2 × ℝ)}
    (hp : heisenbergMul g (pathProduct p) = h) : (pathProduct p).2.1 = h.2.1 - g.2.1 := by
  rw [← hp]
  simp [heisenbergMul]

variable {Nk : ℕ → ℕ} {Dk : ℕ → ℝ}

namespace TailSystem

variable (S : TailSystem Nk Dk)

theorem referenceHSum_eq (p : List (Fin 2 × ℝ)) (m : ℕ) :
    S.referenceHSum p m = (pathProduct p).1 • hPart (S.referenceLifts 0 m) +
      (pathProduct p).2.1 • hPart (S.referenceLifts 1 m) := by
  induction p with
  | nil => simp [referenceHSum]
  | cons s p ih =>
    obtain ⟨i, r⟩ := s
    have e : S.referenceHSum ((i, r) :: p) m =
        r • hPart (S.referenceLifts i m) + S.referenceHSum p m := by
      simp only [referenceHSum, List.map_cons, List.sum_cons]
    rw [e, ih, pathProduct_cons]
    fin_cases i
    · simp only [heisenbergMul, horizontalStep, Fin.zero_eta, Fin.isValue, ite_true, add_smul,
        zero_add]
      abel
    · simp only [heisenbergMul, horizontalStep, Fin.mk_one, Fin.isValue, one_ne_zero,
        ite_false, add_smul, zero_add]
      abel

theorem referenceEllSum_apply_le (p : List (Fin 2 × ℝ)) (m : ℕ)
    (β : foelnerSet m × Fin (S.r m)) :
    S.referenceEllSum p m β ≤ pathLength p *
      (ellPart (S.referenceLifts 0 m) β + ellPart (S.referenceLifts 1 m) β) := by
  induction p with
  | nil => simp [referenceEllSum]
  | cons s p ih =>
    have e : S.referenceEllSum (s :: p) m =
        |s.2| • ellPart (S.referenceLifts s.1 m) + S.referenceEllSum p m := by
      simp only [referenceEllSum, List.map_cons, List.sum_cons]
    rw [e, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pathLength_cons, add_mul]
    have h0 : 0 ≤ ellPart (S.referenceLifts 0 m) β := listLOneNorm_nonneg _
    have h1 : 0 ≤ ellPart (S.referenceLifts 1 m) β := listLOneNorm_nonneg _
    have hs : ellPart (S.referenceLifts s.1 m) β ≤
        ellPart (S.referenceLifts 0 m) β + ellPart (S.referenceLifts 1 m) β := by
      obtain ⟨i, r⟩ := s
      fin_cases i
      · exact le_add_of_nonneg_right h1
      · exact le_add_of_nonneg_left h0
    have := mul_le_mul_of_nonneg_left hs (abs_nonneg s.2)
    linarith

end TailSystem

end

end B0207
