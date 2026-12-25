module

public import B0120.Incoherent.Frobenius
public import Mathlib.Combinatorics.Hall.Basic
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.Order.Compact
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Data.Fintype.Perm

@[expose] public section

namespace B0120

open Module Matrix ComplexConjugate ComplexOrder

variable {n p J : Type*} [Fintype n] [Fintype p] [Fintype J] [DecidableEq n] [DecidableEq p]

theorem norm_sq_le_frobeniusSq {m q : Type*} [Fintype m] [Fintype q] (A : Matrix m q ℂ)
    (a : m) (b : q) : ‖A a b‖ ^ 2 ≤ frobeniusSq A :=
  (Finset.single_le_sum (f := fun b => ‖A a b‖ ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ b)).trans
    (Finset.single_le_sum (f := fun a => ∑ b, ‖A a b‖ ^ 2)
      (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ a))

theorem isCompact_setOf_conjTranspose_mul_self_eq_one :
    IsCompact {A : Matrix n n ℂ | Aᴴ * A = 1} := by
  have hc : IsClosed {A : Matrix n n ℂ | Aᴴ * A = 1} :=
    isClosed_eq (continuous_id.matrix_conjTranspose.matrix_mul continuous_id) continuous_const
  refine IsCompact.of_isClosed_subset (isCompact_univ_pi fun _ =>
    isCompact_univ_pi fun _ => isCompact_closedBall (0 : ℂ) (Fintype.card n + 1)) hc ?_
  intro A hA a _ b _
  show A a b ∈ Metric.closedBall (0 : ℂ) _
  rw [Metric.mem_closedBall, dist_zero_right]
  have h1 : frobeniusSq A = Fintype.card n := by
    have h := trace_conjTranspose_mul A
    rw [show Aᴴ * A = 1 from hA, trace_one] at h
    exact_mod_cast h.symm
  have h2 := norm_sq_le_frobeniusSq A a b
  have h3 := norm_nonneg (A a b)
  have h4 : (0 : ℝ) ≤ Fintype.card n := Nat.cast_nonneg _
  nlinarith

theorem linearIndependent_col_of_conjTranspose_mul_self_eq_one {B : Matrix p p ℂ}
    (hB : Bᴴ * B = 1) : LinearIndependent ℂ B.col :=
  linearIndependent_cols_of_isUnit
    ((isUnit_iff_isUnit_det B).2 (isUnit_det_of_left_inverse hB))

theorem exists_equiv_sum_norm_sq_pos (hcard : Fintype.card p = Fintype.card n)
    (M : J → Matrix n p ℂ)
    (hM : ∀ U : Submodule ℂ (p → ℂ), finrank ℂ U ≤ finrank ℂ ↥(⨆ j, U.map (M j).mulVecLin))
    {A : Matrix n n ℂ} {B : Matrix p p ℂ} (hA : Aᴴ * A = 1) (hB : Bᴴ * B = 1) :
    ∃ σ : p ≃ n, ∀ b, 0 < ∑ j, ‖(Aᴴ * M j * B) (σ b) b‖ ^ 2 := by
  classical
  have hA' : A * Aᴴ = 1 := mul_eq_one_comm.mp hA
  set t : p → Finset n := fun b => Finset.univ.filter fun a => ∃ j, (Aᴴ * M j * B) a b ≠ 0
  have hall : ∀ s : Finset p, s.card ≤ (s.biUnion t).card := by
    intro s
    let u : s → p → ℂ := fun b => B.col b
    let v : (s.biUnion t) → n → ℂ := fun a => A.col a
    have hu : LinearIndependent ℂ u :=
      (linearIndependent_col_of_conjTranspose_mul_self_eq_one hB).comp _ Subtype.val_injective
    have h1 : finrank ℂ ↥(Submodule.span ℂ (Set.range u)) = s.card := by
      rw [finrank_span_eq_card hu, Fintype.card_coe]
    have h2 : (⨆ j, (Submodule.span ℂ (Set.range u)).map (M j).mulVecLin) ≤
        Submodule.span ℂ (Set.range v) := by
      refine iSup_le fun j => ?_
      rw [Submodule.map_span, Submodule.span_le]
      rintro _ ⟨_, ⟨b, rfl⟩, rfl⟩
      have hMB : M j * B = A * (Aᴴ * M j * B) := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hA', Matrix.one_mul]
      have e : (M j).mulVecLin (u b) = ∑ a, (Aᴴ * M j * B) a b • A.col a := by
        ext c
        simp only [u, mulVecLin_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [← mulVec_single_one B, mulVec_mulVec, hMB, Matrix.mulVec_single_one, col_apply,
          Matrix.mul_apply]
        exact Finset.sum_congr rfl fun a _ => by rw [col_apply, mul_comm]
      rw [e]
      refine Submodule.sum_mem _ fun a _ => ?_
      by_cases ha : (Aᴴ * M j * B) a b = 0
      · rw [ha, zero_smul]
        exact Submodule.zero_mem _
      · refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨a, ?_⟩, rfl⟩)
        exact Finset.mem_biUnion.2 ⟨b, b.2, Finset.mem_filter.2 ⟨Finset.mem_univ _, j, ha⟩⟩
    have h3 : finrank ℂ ↥(Submodule.span ℂ (Set.range v)) ≤ (s.biUnion t).card := by
      have h := finrank_range_le_card (R := ℂ) (b := v)
      rwa [Fintype.card_coe] at h
    calc s.card = finrank ℂ ↥(Submodule.span ℂ (Set.range u)) := h1.symm
      _ ≤ _ := hM _
      _ ≤ _ := Submodule.finrank_mono h2
      _ ≤ _ := h3
  obtain ⟨f, hf, hft⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).1 hall
  have hbij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).2 ⟨hf, hcard⟩
  refine ⟨Equiv.ofBijective f hbij, fun b => ?_⟩
  obtain ⟨-, j, hj⟩ := Finset.mem_filter.1 (hft b)
  refine Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨j, Finset.mem_univ _, ?_⟩
  exact pow_pos (norm_pos_iff.2 hj) 2

theorem exists_pos_le_sum_prod (hcard : Fintype.card p = Fintype.card n) (M : J → Matrix n p ℂ)
    (hM : ∀ U : Submodule ℂ (p → ℂ), finrank ℂ U ≤ finrank ℂ ↥(⨆ j, U.map (M j).mulVecLin)) :
    ∃ c > 0, ∀ (A : Matrix n n ℂ) (B : Matrix p p ℂ), Aᴴ * A = 1 → Bᴴ * B = 1 →
      c ≤ ∑ σ : p ≃ n, ∏ b, ∑ j, ‖(Aᴴ * M j * B) (σ b) b‖ ^ 2 := by
  set F : Matrix n n ℂ × Matrix p p ℂ → ℝ := fun x =>
    ∑ σ : p ≃ n, ∏ b, ∑ j, ‖(x.1ᴴ * M j * x.2) (σ b) b‖ ^ 2
  have hFc : Continuous F := by
    have h : ∀ (σ : p ≃ n) (b : p) (j : J), Continuous fun x : Matrix n n ℂ × Matrix p p ℂ =>
        ‖(x.1ᴴ * M j * x.2) (σ b) b‖ ^ 2 := fun σ b j =>
      ((((continuous_fst.matrix_conjTranspose).matrix_mul continuous_const).matrix_mul
        continuous_snd).matrix_elem _ _).norm.pow 2
    fun_prop
  have hK := (isCompact_setOf_conjTranspose_mul_self_eq_one (n := n)).prod
    (isCompact_setOf_conjTranspose_mul_self_eq_one (n := p))
  obtain ⟨x, hx, hmin⟩ := hK.exists_isMinOn
    ⟨(1, 1), Set.mk_mem_prod (by simp) (by simp)⟩ hFc.continuousOn
  refine ⟨F x, ?_, fun A B hA hB => isMinOn_iff.1 hmin (A, B) (Set.mk_mem_prod hA hB)⟩
  obtain ⟨σ, hσ⟩ := exists_equiv_sum_norm_sq_pos hcard M hM hx.1 hx.2
  calc (0 : ℝ) < ∏ b, ∑ j, ‖(x.1ᴴ * M j * x.2) (σ b) b‖ ^ 2 :=
        Finset.prod_pos fun b _ => hσ b
    _ ≤ F x := Finset.single_le_sum (f := fun τ : p ≃ n =>
        ∏ b, ∑ j, ‖(x.1ᴴ * M j * x.2) (τ b) b‖ ^ 2)
        (fun τ _ => Finset.prod_nonneg fun b _ => Finset.sum_nonneg fun j _ => sq_nonneg _)
        (Finset.mem_univ σ)

theorem frobeniusSq_mul_mul_eq {L : Matrix n n ℂ} {R : Matrix p p ℂ} (M : Matrix n p ℂ)
    (A : Matrix n n ℂ) (B : Matrix p p ℂ) (g : n → ℝ) (h : p → ℝ)
    (hL : Lᴴ * L = A * diagonal (fun a => (g a : ℂ)) * Aᴴ)
    (hR : R * Rᴴ = B * diagonal (fun b => (h b : ℂ)) * Bᴴ) :
    frobeniusSq (L * M * R) = ∑ a, ∑ b, g a * h b * ‖(Aᴴ * M * B) a b‖ ^ 2 := by
  set C := Aᴴ * M * B
  have e2 : (Cᴴ * diagonal (fun a => (g a : ℂ)) * C * diagonal (fun b => (h b : ℂ))).trace =
      (Mᴴ * (A * diagonal (fun a => (g a : ℂ)) * Aᴴ) * M *
        (B * diagonal (fun b => (h b : ℂ)) * Bᴴ)).trace := by
    simp only [C, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    conv_lhs => rw [trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have e3 : ((L * M * R)ᴴ * (L * M * R)).trace = (Mᴴ * (Lᴴ * L) * M * (R * Rᴴ)).trace := by
    simp only [conjTranspose_mul, Matrix.mul_assoc]
    conv_lhs => rw [trace_mul_comm]
    simp only [Matrix.mul_assoc]
  rw [← hL, ← hR] at e2
  have e4 : (Cᴴ * diagonal (fun a => (g a : ℂ)) * C * diagonal (fun b => (h b : ℂ))).trace =
      ((∑ a, ∑ b, g a * h b * ‖C a b‖ ^ 2 : ℝ) : ℂ) := by
    simp only [trace, diag, Matrix.mul_apply, diagonal_apply, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, conjTranspose_apply,
      Finset.sum_mul]
    push_cast
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    have hc := Complex.conj_mul' (C a b)
    rw [Complex.star_def]
    linear_combination ((g a : ℂ) * (h b : ℂ)) * hc
  have e5 := trace_conjTranspose_mul (L * M * R)
  rw [e3, ← e2, e4] at e5
  exact_mod_cast e5.symm

theorem exists_pos_le_sum_frobeniusSq [Nonempty p] (hcard : Fintype.card p = Fintype.card n)
    (M : J → Matrix n p ℂ)
    (hM : ∀ U : Submodule ℂ (p → ℂ), finrank ℂ U ≤ finrank ℂ ↥(⨆ j, U.map (M j).mulVecLin)) :
    ∃ c > 0, ∀ (L : Matrix n n ℂ) (R : Matrix p p ℂ), ‖L.det‖ = 1 → ‖R.det‖ = 1 →
      c ≤ ∑ j, frobeniusSq (L * M j * R) := by
  obtain ⟨c₀, hc₀, hF⟩ := exists_pos_le_sum_prod hcard M hM
  have he : 0 < Fintype.card (p ≃ n) := Fintype.card_pos_iff.2 ⟨Fintype.equivOfCardEq hcard⟩
  have hN : Fintype.card p ≠ 0 := Fintype.card_ne_zero
  refine ⟨min 1 (c₀ / Fintype.card (p ≃ n)),
    lt_min one_pos (div_pos hc₀ (Nat.cast_pos.2 he)), fun L R hL hR => ?_⟩
  have hG := isHermitian_conjTranspose_mul_self L
  have hH := isHermitian_mul_conjTranspose_self R
  set A : Matrix n n ℂ := (hG.eigenvectorUnitary : Matrix n n ℂ)
  set B : Matrix p p ℂ := (hH.eigenvectorUnitary : Matrix p p ℂ)
  set g := hG.eigenvalues
  set h := hH.eigenvalues
  have hGs : Lᴴ * L = A * diagonal (fun a => (g a : ℂ)) * Aᴴ :=
    hG.spectral_theorem.trans (Unitary.conjStarAlgAut_apply _ _)
  have hHs : R * Rᴴ = B * diagonal (fun b => (h b : ℂ)) * Bᴴ :=
    hH.spectral_theorem.trans (Unitary.conjStarAlgAut_apply _ _)
  have hg0 : ∀ a, 0 ≤ g a := fun a => by
    have h1 := re_dotProduct_mulVec_mul_conjTranspose Lᴴ ⇑(hG.eigenvectorBasis a)
    rw [conjTranspose_conjTranspose] at h1
    show 0 ≤ hG.eigenvalues a
    rw [hG.eigenvalues_eq]
    exact (vectorNormSq_nonneg _).trans_eq h1.symm
  have hh0 : ∀ b, 0 ≤ h b := fun b => by
    have h1 := re_dotProduct_mulVec_mul_conjTranspose R ⇑(hH.eigenvectorBasis b)
    show 0 ≤ hH.eigenvalues b
    rw [hH.eigenvalues_eq]
    exact (vectorNormSq_nonneg _).trans_eq h1.symm
  have hgp : ∏ a, g a = 1 := by
    have e := hG.det_eq_prod_eigenvalues
    rw [det_mul, det_conjTranspose, Complex.star_def, Complex.conj_mul', hL, Complex.ofReal_one,
      one_pow] at e
    have e2 : ((∏ a, g a : ℝ) : ℂ) = 1 := by
      rw [Complex.ofReal_prod]
      exact e.symm
    exact_mod_cast e2
  have hhp : ∏ b, h b = 1 := by
    have e := hH.det_eq_prod_eigenvalues
    rw [det_mul, det_conjTranspose, Complex.star_def, Complex.mul_conj', hR, Complex.ofReal_one,
      one_pow] at e
    have e2 : ((∏ b, h b : ℝ) : ℂ) = 1 := by
      rw [Complex.ofReal_prod]
      exact e.symm
    exact_mod_cast e2
  have hA : Aᴴ * A = 1 := Unitary.coe_star_mul_self hG.eigenvectorUnitary
  have hB : Bᴴ * B = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
  set w : n → p → ℝ := fun a b => ∑ j, ‖(Aᴴ * M j * B) a b‖ ^ 2
  have hw0 : ∀ a b, 0 ≤ w a b := fun a b => Finset.sum_nonneg fun _ _ => sq_nonneg _
  set T := ∑ j, frobeniusSq (L * M j * R)
  have hT : T = ∑ a, ∑ b, g a * h b * w a b := by
    simp only [T, frobeniusSq_mul_mul_eq _ _ _ g h hGs hHs, w, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun _ _ => frobeniusSq_nonneg _
  have hterm : ∀ a b, g a * h b * w a b ≤ T := fun a b => by
    rw [hT]
    exact (Finset.single_le_sum (f := fun b => g a * h b * w a b)
      (fun b _ => mul_nonneg (mul_nonneg (hg0 a) (hh0 b)) (hw0 a b))
      (Finset.mem_univ b)).trans
      (Finset.single_le_sum (f := fun a => ∑ b, g a * h b * w a b)
        (fun a _ => Finset.sum_nonneg fun b _ =>
          mul_nonneg (mul_nonneg (hg0 a) (hh0 b)) (hw0 a b)) (Finset.mem_univ a))
  have hσ : ∀ σ : p ≃ n, ∏ b, w (σ b) b ≤ T ^ Fintype.card p := by
    intro σ
    have e1 : ∏ b, w (σ b) b = ∏ b, (g (σ b) * h b * w (σ b) b) := by
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Equiv.prod_comp σ g, hgp, hhp,
        one_mul, one_mul]
    rw [e1]
    calc ∏ b, (g (σ b) * h b * w (σ b) b) ≤ ∏ _b : p, T :=
          Finset.prod_le_prod₀ (fun b _ => mul_nonneg (mul_nonneg (hg0 _) (hh0 _)) (hw0 _ _))
            (fun b _ => hterm _ _)
      _ = T ^ Fintype.card p := by rw [Finset.prod_const, Finset.card_univ]
  have h1 : c₀ ≤ Fintype.card (p ≃ n) * T ^ Fintype.card p := by
    calc c₀ ≤ ∑ σ : p ≃ n, ∏ b, w (σ b) b := hF A B hA hB
      _ ≤ ∑ _σ : p ≃ n, T ^ Fintype.card p := Finset.sum_le_sum fun σ _ => hσ σ
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h2 : c₀ / Fintype.card (p ≃ n) ≤ T ^ Fintype.card p := by
    rw [div_le_iff₀ (Nat.cast_pos.2 he)]
    linarith
  by_cases hT1 : 1 ≤ T
  · exact (min_le_left _ _).trans hT1
  · exact (min_le_right _ _).trans (h2.trans (pow_le_of_le_one hT0 (le_of_not_ge hT1) hN))

end B0120
