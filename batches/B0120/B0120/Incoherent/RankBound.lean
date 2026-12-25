module

public import B0120.Incoherent.OrbitClosure
public import B0120.Incoherent.Expectation
public import B0120.Statements.Main

@[expose] public section

namespace B0120

open Module Matrix MeasureTheory

section Scaling

variable {a b c : Type*} [Fintype a] [Fintype b] [Fintype c]

omit [Fintype a] [Fintype c] in
theorem smul_mul_conjTranspose_smul (r : ℝ) (A : Matrix a b ℂ) (B : Matrix c b ℂ) :
    ((r : ℂ) • A) * ((r : ℂ) • B)ᴴ = ((r ^ 2 : ℝ) : ℂ) • (A * Bᴴ) := by
  rw [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.star_def,
    Complex.conj_ofReal, ← Complex.ofReal_mul, sq]

omit [Fintype b] in
theorem conjTranspose_smul_mul_smul (r : ℝ) (A : Matrix a b ℂ) :
    ((r : ℂ) • A)ᴴ * ((r : ℂ) • A) = ((r ^ 2 : ℝ) : ℂ) • (Aᴴ * A) := by
  rw [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.star_def,
    Complex.conj_ofReal, ← Complex.ofReal_mul, sq]

theorem re_trace_le_rank_of_add_eq_one [DecidableEq a] {G G' : Matrix a a ℂ}
    (hG : G.IsHermitian) (hG' : ∀ v, 0 ≤ (star v ⬝ᵥ (G' *ᵥ v)).re) (h : G + G' = 1) :
    G.trace.re ≤ G.rank :=
  re_trace_le_rank hG fun v => by
    have e := congrArg (fun H : Matrix a a ℂ => (star v ⬝ᵥ (H *ᵥ v)).re) h
    simp only [add_mulVec, dotProduct_add, Complex.add_re, one_mulVec,
      re_star_dotProduct_self] at e
    linarith [hG' v]

theorem re_dotProduct_sum_mulVec_nonneg {ι : Type*} [Fintype ι] (A : ι → Matrix a b ℂ)
    (v : a → ℂ) : 0 ≤ (star v ⬝ᵥ ((∑ i, A i * (A i)ᴴ) *ᵥ v)).re := by
  rw [re_dotProduct_sum_mulVec]
  exact Finset.sum_nonneg fun i _ => vectorNormSq_nonneg _

theorem re_dotProduct_add_sum_mulVec_nonneg {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : ι → Matrix a b ℂ) (B : κ → Matrix a c ℂ) (v : a → ℂ) :
    0 ≤ (star v ⬝ᵥ ((∑ i, A i * (A i)ᴴ + ∑ j, B j * (B j)ᴴ) *ᵥ v)).re := by
  rw [add_mulVec, dotProduct_add, Complex.add_re]
  exact add_nonneg (re_dotProduct_sum_mulVec_nonneg A v) (re_dotProduct_sum_mulVec_nonneg B v)

end Scaling

variable {I σ α τ β : Type*} [Fintype I] [Fintype σ] [Fintype α] [Fintype τ] [Fintype β]
  [DecidableEq σ] [DecidableEq α] [DecidableEq τ] [DecidableEq β]

theorem exists_balanced_extension [Nonempty σ] (M : I → Matrix τ σ ℂ) {ν : ℕ}
    (hν : ∀ U : Submodule ℂ (σ → ℂ),
      ν + finrank ℂ U ≤ Fintype.card σ + finrank ℂ ↥(⨆ i, U.map (M i).mulVecLin))
    (hα : Fintype.card α + ν = Fintype.card τ) (hβ : Fintype.card β + ν = Fintype.card σ) :
    ∃ (X : I ⊕ (α × τ) ⊕ (β × σ) → Matrix (τ ⊕ β) (σ ⊕ α) ℂ)
      (Y : I ⊕ (α × τ) ⊕ (β × σ) → Matrix (σ ⊕ α) (σ ⊕ α) ℂ),
      ∑ j, X j * (X j)ᴴ = 1 ∧ ∑ j, Y j * (Y j)ᴴ = 1 ∧ (∀ j, (X j)ᴴ * X j = (Y j)ᴴ * Y j) ∧
      (∀ x : I → ℂ, (∑ i, x i • (X (Sum.inl i) * (Y (Sum.inl i))ᴴ)).rank ≤
        (∑ i, x i • M i).rank) ∧
      ∑ i, frobeniusSq (X (Sum.inl i)) = ν := by
  have hcard : Fintype.card (σ ⊕ α) = Fintype.card (τ ⊕ β) := by
    simp only [Fintype.card_sum]
    omega
  have hM : ∀ U : Submodule ℂ (σ ⊕ α → ℂ), finrank ℂ U ≤ finrank ℂ ↥(⨆ j, U.map
      (squareExtension (α := α) (β := β) M j * (sourceProjection I σ α τ β j)ᴴ).mulVecLin) := by
    intro U
    have e : (⨆ j, U.map (squareExtension (α := α) (β := β) M j *
        (sourceProjection I σ α τ β j)ᴴ).mulVecLin) =
        ⨆ j, U.map (squareExtension (α := α) (β := β) M j).mulVecLin :=
      iSup_congr fun j => by rw [squareExtension_mul_conjTranspose]
    rw [e]
    exact finrank_le_finrank_iSup_squareExtension M hν hα hβ U
  obtain ⟨z, hz, c, hc, hzX, hzY, hzb⟩ :=
    exists_balanced_mem_closure hcard (squareExtension M) (sourceProjection I σ α τ β) hM
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = (Real.sqrt c)⁻¹ := ⟨_, rfl⟩
  have hr2 : ((r ^ 2 : ℝ) : ℂ) * (c : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, hr, inv_pow, Real.sq_sqrt hc.le, inv_mul_cancel₀ hc.ne',
      Complex.ofReal_one]
  obtain ⟨X, hXd⟩ : ∃ X : I ⊕ (α × τ) ⊕ (β × σ) → Matrix (τ ⊕ β) (σ ⊕ α) ℂ,
      X = fun j => (r : ℂ) • z.1 j := ⟨_, rfl⟩
  obtain ⟨Y, hYd⟩ : ∃ Y : I ⊕ (α × τ) ⊕ (β × σ) → Matrix (σ ⊕ α) (σ ⊕ α) ℂ,
      Y = fun j => (r : ℂ) • z.2 j := ⟨_, rfl⟩
  have hX1 : ∑ j, X j * (X j)ᴴ = 1 := by
    simp only [hXd, smul_mul_conjTranspose_smul, ← Finset.smul_sum]
    rw [hzX, smul_smul, hr2, one_smul]
  have hY1 : ∑ j, Y j * (Y j)ᴴ = 1 := by
    simp only [hYd, smul_mul_conjTranspose_smul, ← Finset.smul_sum]
    rw [hzY, smul_smul, hr2, one_smul]
  have hbal : ∀ j, (X j)ᴴ * X j = (Y j)ᴴ * Y j := fun j => by
    subst hXd hYd
    simp only [conjTranspose_smul_mul_smul, hzb j]
  have hfrob : ∀ j, frobeniusSq (Y j) = frobeniusSq (X j) := fun j => by
    rw [frobeniusSq_eq_re_trace, frobeniusSq_eq_re_trace, hbal]
  refine ⟨X, Y, hX1, hY1, hbal, fun x => ?_, ?_⟩
  · have e : ∑ i, x i • (X (Sum.inl i) * (Y (Sum.inl i))ᴴ) =
        ((r ^ 2 : ℝ) : ℂ) • ∑ i, x i • (z.1 (Sum.inl i) * (z.2 (Sum.inl i))ᴴ) := by
      subst hXd hYd
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_mul_conjTranspose_smul, smul_comm]
    rw [e]
    exact (rank_smul_le _ _).trans (rank_sum_smul_le_of_mem_closure M hz x)
  obtain ⟨g1, g2, g3, g4⟩ := rank_le_card_of_mem_closure M hz
  have k1 : ((∑ x : α × τ, Y (Sum.inr (Sum.inl x)) * (Y (Sum.inr (Sum.inl x)))ᴴ).rank : ℝ) ≤
      Fintype.card α := by
    simp only [hYd, smul_mul_conjTranspose_smul, ← Finset.smul_sum]
    exact_mod_cast (rank_smul_le _ _).trans g1
  have k2 : ((∑ i, Y (Sum.inl i) * (Y (Sum.inl i))ᴴ +
      ∑ x : β × σ, Y (Sum.inr (Sum.inr x)) * (Y (Sum.inr (Sum.inr x)))ᴴ).rank : ℝ) ≤
      Fintype.card σ := by
    simp only [hYd, smul_mul_conjTranspose_smul, ← Finset.smul_sum, ← smul_add]
    exact_mod_cast (rank_smul_le _ _).trans g2
  have k3 : ((∑ x : β × σ, X (Sum.inr (Sum.inr x)) * (X (Sum.inr (Sum.inr x)))ᴴ).rank : ℝ) ≤
      Fintype.card β := by
    simp only [hXd, smul_mul_conjTranspose_smul, ← Finset.smul_sum]
    exact_mod_cast (rank_smul_le _ _).trans g3
  have k4 : ((∑ i, X (Sum.inl i) * (X (Sum.inl i))ᴴ +
      ∑ x : α × τ, X (Sum.inr (Sum.inl x)) * (X (Sum.inr (Sum.inl x)))ᴴ).rank : ℝ) ≤
      Fintype.card τ := by
    simp only [hXd, smul_mul_conjTranspose_smul, ← Finset.smul_sum, ← smul_add]
    exact_mod_cast (rank_smul_le _ _).trans g4
  have hXs : ∑ i, X (Sum.inl i) * (X (Sum.inl i))ᴴ +
      (∑ x : α × τ, X (Sum.inr (Sum.inl x)) * (X (Sum.inr (Sum.inl x)))ᴴ +
        ∑ x : β × σ, X (Sum.inr (Sum.inr x)) * (X (Sum.inr (Sum.inr x)))ᴴ) = 1 := by
    rw [← hX1, Fintype.sum_sum_type, Fintype.sum_sum_type]
  have hYs : ∑ i, Y (Sum.inl i) * (Y (Sum.inl i))ᴴ +
      (∑ x : α × τ, Y (Sum.inr (Sum.inl x)) * (Y (Sum.inr (Sum.inl x)))ᴴ +
        ∑ x : β × σ, Y (Sum.inr (Sum.inr x)) * (Y (Sum.inr (Sum.inr x)))ᴴ) = 1 := by
    rw [← hY1, Fintype.sum_sum_type, Fintype.sum_sum_type]
  have t1 := re_trace_le_rank_of_add_eq_one (isHermitian_sum_mul_conjTranspose _)
    (re_dotProduct_add_sum_mulVec_nonneg (fun i => Y (Sum.inl i))
      fun x : β × σ => Y (Sum.inr (Sum.inr x)))
    (show ∑ x : α × τ, Y (Sum.inr (Sum.inl x)) * (Y (Sum.inr (Sum.inl x)))ᴴ +
      (∑ i, Y (Sum.inl i) * (Y (Sum.inl i))ᴴ +
        ∑ x : β × σ, Y (Sum.inr (Sum.inr x)) * (Y (Sum.inr (Sum.inr x)))ᴴ) = 1 by
      rw [← hYs]; abel)
  have t2 := re_trace_le_rank_of_add_eq_one
    ((isHermitian_sum_mul_conjTranspose _).add (isHermitian_sum_mul_conjTranspose _))
    (re_dotProduct_sum_mulVec_nonneg fun x : α × τ => Y (Sum.inr (Sum.inl x)))
    (show ∑ i, Y (Sum.inl i) * (Y (Sum.inl i))ᴴ +
        ∑ x : β × σ, Y (Sum.inr (Sum.inr x)) * (Y (Sum.inr (Sum.inr x)))ᴴ +
      ∑ x : α × τ, Y (Sum.inr (Sum.inl x)) * (Y (Sum.inr (Sum.inl x)))ᴴ = 1 by
      rw [← hYs]; abel)
  have t3 := re_trace_le_rank_of_add_eq_one (isHermitian_sum_mul_conjTranspose _)
    (re_dotProduct_add_sum_mulVec_nonneg (fun i => X (Sum.inl i))
      fun x : α × τ => X (Sum.inr (Sum.inl x)))
    (show ∑ x : β × σ, X (Sum.inr (Sum.inr x)) * (X (Sum.inr (Sum.inr x)))ᴴ +
      (∑ i, X (Sum.inl i) * (X (Sum.inl i))ᴴ +
        ∑ x : α × τ, X (Sum.inr (Sum.inl x)) * (X (Sum.inr (Sum.inl x)))ᴴ) = 1 by
      rw [← hXs]; abel)
  have t4 := re_trace_le_rank_of_add_eq_one
    ((isHermitian_sum_mul_conjTranspose _).add (isHermitian_sum_mul_conjTranspose _))
    (re_dotProduct_sum_mulVec_nonneg fun x : β × σ => X (Sum.inr (Sum.inr x)))
    (show ∑ i, X (Sum.inl i) * (X (Sum.inl i))ᴴ +
        ∑ x : α × τ, X (Sum.inr (Sum.inl x)) * (X (Sum.inr (Sum.inl x)))ᴴ +
      ∑ x : β × σ, X (Sum.inr (Sum.inr x)) * (X (Sum.inr (Sum.inr x)))ᴴ = 1 by
      rw [← hXs]; abel)
  simp only [trace_add, Complex.add_re, re_trace_sum_mul_conjTranspose] at t1 t2 t3 t4
  have tX := congrArg (fun G : Matrix (τ ⊕ β) (τ ⊕ β) ℂ => G.trace.re) hXs
  have tY := congrArg (fun G : Matrix (σ ⊕ α) (σ ⊕ α) ℂ => G.trace.re) hYs
  simp only [trace_add, Complex.add_re, re_trace_sum_mul_conjTranspose, trace_one,
    Complex.natCast_re, Fintype.card_sum] at tX tY
  simp only [hfrob] at t1 t2 tY
  have hα' : (Fintype.card α : ℝ) + ν = Fintype.card τ := by exact_mod_cast hα
  have hβ' : (Fintype.card β : ℝ) + ν = Fintype.card σ := by exact_mod_cast hβ
  push_cast at tX tY
  linarith

theorem rankUncertaintyIncoherent : Statements.RankUncertaintyIncoherent := by
  intro k l m M Ω _ P _ d η μ hμ0 hd hb hη hμ
  obtain ⟨ν, hνd⟩ : ∃ ν, ν = ncRank fun i => (M i).mulVecLin := ⟨_, rfl⟩
  rw [← hνd]
  have hint0 : 0 ≤ ∫ ω, ((∑ i, d i ω • M i).rank : ℝ) ∂P :=
    integral_nonneg fun ω => Nat.cast_nonneg _
  have hS0 : 0 ≤ ∑ i, ((M i).rank : ℝ) := Finset.sum_nonneg fun i _ => Nat.cast_nonneg _
  have hν0 : (0 : ℝ) ≤ ν := Nat.cast_nonneg _
  have hμν := mul_nonneg hμ0 hν0
  by_cases htriv : 1 - η < 0 ∨ ∑ i, ((M i).rank : ℝ) = 0 ∨ ν = 0
  · have h : (1 - η) * (ν : ℝ) ^ 2 / ∑ i, ((M i).rank : ℝ) ≤ 0 := by
      rcases htriv with h | h | h
      · exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg (ν : ℝ)]) hS0
      · rw [h, div_zero]
      · rw [h, Nat.cast_zero]
        simp
    linarith
  push Not at htriv
  obtain ⟨hη1, hS, hν1⟩ := htriv
  have hSpos : 0 < ∑ i, ((M i).rank : ℝ) := lt_of_le_of_ne hS0 (Ne.symm hS)
  have hνk : ν ≤ k := by
    have h := ncRank_le (fun i => (M i).mulVecLin) ⊥
    have hc : (⨆ i, Submodule.map (M i).mulVecLin (⊥ : Submodule ℂ (Fin k → ℂ))) = ⊥ :=
      iSup_eq_bot.2 fun i => Submodule.map_bot _
    beta_reduce at h
    rw [hc] at h
    simp only [finrank_bot, Module.finrank_fintype_fun_eq_card, Fintype.card_fin, tsub_zero,
      add_zero] at h
    omega
  have hνl : ν ≤ l := by
    have h := ncRank_le_finrank_iSup (fun i => (M i).mulVecLin)
    have h2 := Submodule.finrank_le (⨆ i, LinearMap.range (M i).mulVecLin)
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h2
    omega
  have hν' : ∀ U : Submodule ℂ (Fin k → ℂ), ν + finrank ℂ U ≤
      Fintype.card (Fin k) + finrank ℂ ↥(⨆ i, U.map (M i).mulVecLin) := by
    intro U
    have h := ncRank_le (fun i => (M i).mulVecLin) U
    have h2 := Submodule.finrank_le U
    rw [Module.finrank_fintype_fun_eq_card] at h h2
    omega
  have : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  obtain ⟨X, Y, hX1, hY1, hbal, hrank, hκ⟩ :=
    exists_balanced_extension (α := Fin (l - ν)) (β := Fin (k - ν)) M hν'
      (by simp only [Fintype.card_fin]; omega) (by simp only [Fintype.card_fin]; omega)
  have hpt : ∀ x : Fin m → ℂ, (∀ i, ‖x i‖ ≤ 1) →
      frobeniusSq (∑ i, x i • (X (Sum.inl i) * (Y (Sum.inl i))ᴴ)) ≤
        (∑ i, x i • M i).rank := by
    intro x hx
    have h := frobeniusSq_le_rank_of_sum_eq_one X Y hX1 hY1 (Sum.elim x 0) fun j => by
      rcases j with i | j
      · exact hx i
      · simp
    have e : ∑ j, Sum.elim x 0 j • (X j * (Y j)ᴴ) =
        ∑ i, x i • (X (Sum.inl i) * (Y (Sum.inl i))ᴴ) := by
      rw [Fintype.sum_sum_type]
      simp
    rw [e] at h
    exact h.trans (by exact_mod_cast hrank x)
  have hmain := le_integral_rank (P := P) M (fun i => X (Sum.inl i) * (Y (Sum.inl i))ᴴ) d η μ
    hμ0 hd hb hη hμ hpt
  beta_reduce at hmain
  have hcross := sum_norm_trace_le X Y hX1 hY1 hbal
  have hsq := sq_sum_frobeniusSq_le (fun i => X (Sum.inl i)) (fun i => Y (Sum.inl i))
    fun i => hbal (Sum.inl i)
  have hrk : ∑ i, ((X (Sum.inl i) * (Y (Sum.inl i))ᴴ).rank : ℝ) ≤ ∑ i, ((M i).rank : ℝ) := by
    refine Finset.sum_le_sum fun i _ => ?_
    have h := hrank fun j => if j = i then 1 else 0
    simp only [ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true] at h
    exact_mod_cast h
  rw [hκ] at hcross hsq
  have hF0 : 0 ≤ ∑ i, frobeniusSq (X (Sum.inl i) * (Y (Sum.inl i))ᴴ) :=
    Finset.sum_nonneg fun i _ => frobeniusSq_nonneg _
  have hF : (ν : ℝ) ^ 2 ≤ (∑ i, ((M i).rank : ℝ)) *
      ∑ i, frobeniusSq (X (Sum.inl i) * (Y (Sum.inl i))ᴴ) :=
    hsq.trans (mul_le_mul_of_nonneg_right hrk hF0)
  have h1 : (1 - η) * (ν : ℝ) ^ 2 / ∑ i, ((M i).rank : ℝ) ≤
      (1 - η) * ∑ i, frobeniusSq (X (Sum.inl i) * (Y (Sum.inl i))ᴴ) := by
    rw [div_le_iff₀ hSpos]
    nlinarith
  have h2 := mul_le_mul_of_nonneg_left hcross hμ0
  linarith

end B0120
