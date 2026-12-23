module

public import B0073.Matrix.Feasible
public import B0079.Rank.Basic
public import Mathlib.Combinatorics.Hall.Basic
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.Order.Compact

@[expose] public section

namespace B0079

open B0073 Finset Matrix Module
open scoped ComplexOrder

variable {n : Type*} [Fintype n] [DecidableEq n] {I G : Type*} [Fintype I] [Fintype G]

omit [DecidableEq n] in
theorem finrank_ker_funLeft (s : Finset n) :
    finrank ℂ (LinearMap.ker (LinearMap.funLeft ℂ ℂ (Subtype.val : s → n))) =
      Fintype.card n - s.card := by
  have h := LinearMap.finrank_range_add_finrank_ker (LinearMap.funLeft ℂ ℂ (Subtype.val : s → n))
  rw [LinearMap.range_eq_top.2 (LinearMap.funLeft_surjective_of_injective _ _ _
    Subtype.val_injective), finrank_top, Module.finrank_fintype_fun_eq_card,
    Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at h
  omega

omit [Fintype n] [DecidableEq n] in
theorem mem_ker_funLeft {s : Finset n} {x : n → ℂ} :
    x ∈ LinearMap.ker (LinearMap.funLeft ℂ ℂ (Subtype.val : s → n)) ↔ ∀ j ∈ s, x j = 0 := by
  rw [LinearMap.mem_ker]
  constructor
  · intro h j hj
    exact congrFun h ⟨j, hj⟩
  · intro h
    funext j
    exact h j j.2

theorem exists_perm_of_ncRank (B : I → Matrix n n ℂ)
    (hB : ncRank (fun a => Matrix.toLin' (B a)) = Fintype.card n) :
    ∃ σ : Equiv.Perm n, ∀ i, ∃ a, B a i (σ i) ≠ 0 := by
  classical
  let t : n → Finset n := fun i => univ.filter fun j => ∃ a, B a i j ≠ 0
  have hall : ∀ s : Finset n, s.card ≤ (s.biUnion t).card := by
    intro s
    set N := s.biUnion t
    have hmaps : ∀ a, ∀ x ∈ LinearMap.ker (LinearMap.funLeft ℂ ℂ (Subtype.val : N → n)),
        Matrix.toLin' (B a) x ∈ LinearMap.ker (LinearMap.funLeft ℂ ℂ (Subtype.val : s → n)) := by
      intro a x hx
      rw [mem_ker_funLeft] at hx ⊢
      intro i hi
      rw [Matrix.toLin'_apply, mulVec, dotProduct]
      refine Finset.sum_eq_zero fun j _ => ?_
      by_cases hb : B a i j = 0
      · rw [hb, zero_mul]
      · have hj : j ∈ N := Finset.mem_biUnion.2 ⟨i, hi, by simp [t]; exact ⟨a, hb⟩⟩
        rw [hx j hj, mul_zero]
    have h := ncRank_le_of_mapsTo _ _ _ hmaps
    rw [hB, Module.finrank_fintype_fun_eq_card, finrank_ker_funLeft, finrank_ker_funLeft] at h
    have h1 : N.card ≤ Fintype.card n := Finset.card_le_univ N
    have h2 : s.card ≤ Fintype.card n := Finset.card_le_univ s
    omega
  obtain ⟨f, hf, hft⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).1 hall
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.1 hf), fun i => ?_⟩
  have h := hft i
  simp only [t, Finset.mem_filter, Finset.mem_univ, true_and] at h
  exact h

omit [Fintype I] in
theorem ncRank_conj_eq (A : I → Matrix n n ℂ) {U V : Matrix n n ℂ} (hU : U * Uᴴ = 1)
    (hV : V * Vᴴ = 1) (hA : ncRank (fun a => Matrix.toLin' (A a)) = Fintype.card n) :
    ncRank (fun a => Matrix.toLin' (Uᴴ * A a * V)) = Fintype.card n := by
  refine le_antisymm ((ncRank_le_finrank_source _).trans
    (Module.finrank_fintype_fun_eq_card ℂ).le) ?_
  rw [← hA]
  refine le_trans (le_of_eq ?_) (ncRank_comp_le (fun a => Matrix.toLin' (Uᴴ * A a * V))
    (Matrix.toLin' Vᴴ) (Matrix.toLin' U))
  congr 1
  funext a
  rw [← Matrix.toLin'_mul, ← Matrix.toLin'_mul]
  congr 1
  simp only [← Matrix.mul_assoc, hU, Matrix.one_mul]
  rw [Matrix.mul_assoc, hV, Matrix.mul_one]

theorem norm_entry_le_one {U : Matrix n n ℂ} (hU : Uᴴ * U = 1) (i j : n) : ‖U i j‖ ≤ 1 := by
  have h := congrArg Complex.re (congrFun (congrFun hU j) j)
  rw [Matrix.mul_apply, Matrix.one_apply_eq, Complex.re_sum, Complex.one_re] at h
  have hs : ∀ k, (Uᴴ j k * U k j).re = ‖U k j‖ ^ 2 := fun k => by
    rw [Matrix.conjTranspose_apply, Complex.star_def, Complex.sq_norm, Complex.normSq_apply,
      Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  simp only [hs] at h
  have h2 : ‖U i j‖ ^ 2 ≤ 1 := h ▸ Finset.single_le_sum (fun k _ => sq_nonneg ‖U k j‖)
    (Finset.mem_univ i)
  nlinarith [norm_nonneg (U i j)]

theorem isCompact_unitary : IsCompact {U : Matrix n n ℂ | Uᴴ * U = 1} := by
  have hK : IsCompact ((Set.univ.pi fun _ : n => Set.univ.pi fun _ : n =>
      Metric.closedBall (0 : ℂ) 1 : Set (n → n → ℂ)) : Set (Matrix n n ℂ)) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall 0 1
  refine hK.of_isClosed_subset ?_ ?_
  · exact isClosed_eq (Continuous.matrix_mul continuous_id.matrix_conjTranspose continuous_id)
      continuous_const
  · intro U hU
    simp only [Set.mem_pi, Set.mem_univ, true_implies, Metric.mem_closedBall, dist_zero_right]
    exact fun i j => norm_entry_le_one hU i j

omit [DecidableEq n] in
theorem mul_mul_apply_eq_dotProduct (U A V : Matrix n n ℂ) (i j : n) :
    (Uᴴ * A * V) i j = star (fun k => U k i) ⬝ᵥ (A *ᵥ fun k => V k j) := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct, mulVec, Pi.star_apply]
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [mul_assoc]

omit [DecidableEq n] in
theorem hermitianForm_le_sum {R : G → Matrix n n ℂ} (hR : ∀ w, (R w).PosSemidef) (w : G)
    (x : n → ℂ) : hermitianForm (R w) x ≤ hermitianForm (∑ w, R w) x := by
  rw [hermitianForm_sum]
  exact Finset.single_le_sum (fun w _ => hermitianForm_nonneg (hR w) x) (Finset.mem_univ w)

theorem det_re_eq_prod {R : Matrix n n ℂ} (hR : R.PosSemidef) :
    R.det.re = ∏ i, hR.isHermitian.eigenvalues i := by
  rw [hR.isHermitian.det_eq_prod_eigenvalues]
  simp only [ofReal_complex]
  rw [← Complex.ofReal_prod, Complex.ofReal_re]

theorem hermitianForm_eigenvector {R : Matrix n n ℂ} (hR : R.PosSemidef) (i : n) :
    hermitianForm R (fun k => (hR.isHermitian.eigenvectorUnitary : Matrix n n ℂ) k i) =
      hR.isHermitian.eigenvalues i :=
  (hR.isHermitian.eigenvalues_eq i).symm

omit [DecidableEq n] in
theorem prod_entry_le (A : I → Matrix n n ℂ) (grp : I → G) {R L : G → Matrix n n ℂ}
    (hR : ∀ w, (R w).PosSemidef) (hL : ∀ w, (L w).PosSemidef)
    (hRL : ∀ a, IsFeasiblePair (A a) (R (grp a)) (L (grp a))) (U V : Matrix n n ℂ)
    (ρ μ : n → ℝ) (hρ : ∀ i, hermitianForm (∑ w, R w) (fun k => U k i) = ρ i)
    (hμ : ∀ j, hermitianForm (∑ w, L w) (fun k => V k j) = μ j) (σ : Equiv.Perm n) :
    ∏ i, ∑ a, ‖(Uᴴ * A a * V) i (σ i)‖ ^ 2 ≤
      ((Fintype.card I : ℝ) + 1) ^ Fintype.card n * ((∏ i, ρ i) * ∏ j, μ j) := by
  have hRp : (∑ w, R w).PosSemidef := posSemidef_sum univ fun w _ => hR w
  have hLp : (∑ w, L w).PosSemidef := posSemidef_sum univ fun w _ => hL w
  have hρ0 : ∀ i, 0 ≤ ρ i := fun i => hρ i ▸ hermitianForm_nonneg hRp _
  have hμ0 : ∀ j, 0 ≤ μ j := fun j => hμ j ▸ hermitianForm_nonneg hLp _
  have hentry : ∀ i j, ∑ a, ‖(Uᴴ * A a * V) i j‖ ^ 2 ≤
      ((Fintype.card I : ℝ) + 1) * (ρ i * μ j) := by
    intro i j
    have h1 : ∀ a, ‖(Uᴴ * A a * V) i j‖ ^ 2 ≤ ρ i * μ j := by
      intro a
      rw [mul_mul_apply_eq_dotProduct, ← hρ i, ← hμ j]
      exact ((hRL a).2.2 _ _).trans (mul_le_mul (hermitianForm_le_sum hR _ _)
        (hermitianForm_le_sum hL _ _) (hermitianForm_nonneg (hL _) _)
        (hermitianForm_nonneg hRp _))
    calc ∑ a, ‖(Uᴴ * A a * V) i j‖ ^ 2 ≤ ∑ _a : I, ρ i * μ j :=
          Finset.sum_le_sum fun a _ => h1 a
      _ = (Fintype.card I : ℝ) * (ρ i * μ j) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ ((Fintype.card I : ℝ) + 1) * (ρ i * μ j) :=
        mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (hρ0 i) (hμ0 j))
  refine (Finset.prod_le_prod₀ (fun i _ => Finset.sum_nonneg fun a _ => sq_nonneg _)
    fun i _ => hentry i (σ i)).trans (le_of_eq ?_)
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Finset.prod_mul_distrib,
    Equiv.prod_comp σ μ]

theorem conjTranspose_mul_eigenvectorUnitary {R : Matrix n n ℂ} (hR : R.PosSemidef) :
    (hR.isHermitian.eigenvectorUnitary : Matrix n n ℂ)ᴴ *
      (hR.isHermitian.eigenvectorUnitary : Matrix n n ℂ) = 1 := by
  rw [← star_eq_conjTranspose]
  exact Matrix.mem_unitaryGroup_iff'.1 hR.isHermitian.eigenvectorUnitary.2

theorem exists_det_lower_bound (A : I → Matrix n n ℂ) (grp : I → G)
    (hA : ncRank (fun a => Matrix.toLin' (A a)) = Fintype.card n) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ R L : G → Matrix n n ℂ, (∀ w, (R w).PosSemidef) →
      (∀ w, (L w).PosSemidef) → (∀ a, IsFeasiblePair (A a) (R (grp a)) (L (grp a))) →
      κ ≤ (∑ w, R w).det.re * (∑ w, L w).det.re := by
  classical
  let S : Set (Matrix n n ℂ) := {U | Uᴴ * U = 1}
  let f : Matrix n n ℂ × Matrix n n ℂ → ℝ := fun p =>
    ∑ σ : Equiv.Perm n, ∏ i, ∑ a, ‖(p.1ᴴ * A a * p.2) i (σ i)‖ ^ 2
  have hf : Continuous f := by
    refine continuous_finsetSum _ fun σ _ => continuous_finsetProd _ fun i _ =>
      continuous_finsetSum _ fun a _ => ?_
    exact ((((continuous_fst.matrix_conjTranspose.matrix_mul continuous_const).matrix_mul
      continuous_snd).matrix_elem i (σ i)).norm).pow 2
  have hpos : ∀ p ∈ S ×ˢ S, 0 < f p := by
    rintro ⟨U, V⟩ ⟨hU, hV⟩
    have hU' : U * Uᴴ = 1 := mul_eq_one_comm.1 hU
    have hV' : V * Vᴴ = 1 := mul_eq_one_comm.1 hV
    obtain ⟨σ, hσ⟩ := exists_perm_of_ncRank _ (ncRank_conj_eq A hU' hV' hA)
    refine Finset.sum_pos' (fun τ _ => Finset.prod_nonneg fun i _ =>
      Finset.sum_nonneg fun a _ => sq_nonneg _) ⟨σ, Finset.mem_univ σ, ?_⟩
    refine Finset.prod_pos fun i _ => ?_
    obtain ⟨a, ha⟩ := hσ i
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun a _ => sq_nonneg
      ‖(Uᴴ * A a * V) i (σ i)‖) (Finset.mem_univ a))
    exact pow_pos (norm_pos_iff.2 ha) 2
  have hne : (S ×ˢ S).Nonempty := ⟨(1, 1), by simp [S], by simp [S]⟩
  obtain ⟨p₀, hp₀, hmin⟩ := (isCompact_unitary.prod isCompact_unitary).exists_isMinOn hne
    hf.continuousOn
  have hδ : 0 < f p₀ := hpos p₀ hp₀
  have hc : 0 < (Fintype.card (Equiv.Perm n) : ℝ) * ((Fintype.card I : ℝ) + 1) ^
      Fintype.card n := mul_pos (Nat.cast_pos.2 Fintype.card_pos) (pow_pos (by positivity) _)
  refine ⟨f p₀ / ((Fintype.card (Equiv.Perm n) : ℝ) * ((Fintype.card I : ℝ) + 1) ^
    Fintype.card n), div_pos hδ hc, fun R L hR hL hRL => ?_⟩
  have hRp : (∑ w, R w).PosSemidef := posSemidef_sum univ fun w _ => hR w
  have hLp : (∑ w, L w).PosSemidef := posSemidef_sum univ fun w _ => hL w
  have hfUV : f p₀ ≤ f ((hRp.isHermitian.eigenvectorUnitary : Matrix n n ℂ),
      (hLp.isHermitian.eigenvectorUnitary : Matrix n n ℂ)) :=
    hmin ⟨conjTranspose_mul_eigenvectorUnitary hRp, conjTranspose_mul_eigenvectorUnitary hLp⟩
  have hterm := prod_entry_le A grp hR hL hRL _ _ _ _ (hermitianForm_eigenvector hRp)
    (hermitianForm_eigenvector hLp)
  rw [← det_re_eq_prod hRp, ← det_re_eq_prod hLp] at hterm
  have hsum := hfUV.trans (Finset.sum_le_sum fun σ (_ : σ ∈ univ) => hterm σ)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  rw [div_le_iff₀ hc]
  calc f p₀ ≤ _ := hsum
    _ = (∑ w, R w).det.re * (∑ w, L w).det.re * ((Fintype.card (Equiv.Perm n) : ℝ) *
        ((Fintype.card I : ℝ) + 1) ^ Fintype.card n) := by ring

end B0079
