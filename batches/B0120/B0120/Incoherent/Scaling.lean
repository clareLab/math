module

public import B0120.Incoherent.Capacity

@[expose] public section

namespace B0120

open Module Matrix ComplexConjugate

section Inequalities

theorem le_of_forall_add_le_mul_add_div {x y : ℝ} (h : ∀ u : ℝ, 0 < u → x + y ≤ u * x + y / u) :
    y ≤ x := by
  have h1 : ∀ ε : ℝ, 0 < ε → y ≤ x * (1 + ε) := by
    intro ε hε
    have ht : (0 : ℝ) < 1 + ε := by linarith
    have h' := mul_le_mul_of_nonneg_right (h (1 + ε) ht) ht.le
    rw [add_mul (_ * x), div_mul_cancel₀ _ ht.ne'] at h'
    by_contra hc
    push Not at hc
    nlinarith
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  rcases le_or_gt x 0 with hx | hx
  · have := h1 1 one_pos
    nlinarith
  · have := h1 (δ / x) (div_pos hδ hx)
    rwa [mul_add, mul_one, mul_div_cancel₀ _ hx.ne'] at this

theorem eq_of_forall_add_le_mul_add_div {x y : ℝ}
    (h : ∀ u : ℝ, 0 < u → x + y ≤ u * x + y / u) : x = y := by
  refine le_antisymm (le_of_forall_add_le_mul_add_div fun u hu => ?_)
    (le_of_forall_add_le_mul_add_div h)
  have h' := h u⁻¹ (inv_pos.2 hu)
  rw [div_inv_eq_mul, inv_mul_eq_div] at h'
  linarith

end Inequalities

section Diagonal

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem re_trace_diagonal_mul_mul_diagonal (s : n → ℝ) (W : Matrix n n ℂ) :
    (diagonal (fun c => (s c : ℂ)) * W * diagonal (fun c => (s c : ℂ))).trace.re =
      ∑ c, s c ^ 2 * (W c c).re := by
  simp only [trace, diag, mul_diagonal, diagonal_mul, Complex.re_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Complex.re_mul_ofReal, Complex.re_ofReal_mul]
  ring

omit [Fintype n] in
theorem conjTranspose_diagonal_ofReal (s : n → ℝ) :
    (diagonal (fun c => (s c : ℂ)))ᴴ = diagonal (fun c => (s c : ℂ)) := by
  rw [diagonal_conjTranspose]
  congr 1
  funext c
  simp

theorem norm_det_eq_one_of_conjTranspose_mul_self {U : Matrix n n ℂ} (hU : Uᴴ * U = 1) :
    ‖U.det‖ = 1 := by
  have h := congrArg det hU
  rw [det_mul, det_conjTranspose, det_one, Complex.star_def, Complex.conj_mul'] at h
  have h2 : ‖U.det‖ ^ 2 = 1 := by exact_mod_cast h
  nlinarith [norm_nonneg U.det]

theorem exists_eq_smul_one_of_forall_norm_det {Z : Matrix n n ℂ} (hZ : Z.IsHermitian)
    (h : ∀ L : Matrix n n ℂ, ‖L.det‖ = 1 → Z.trace.re ≤ (L * Z * Lᴴ).trace.re) :
    ∃ c : ℝ, Z = (c : ℂ) • 1 := by
  set U : Matrix n n ℂ := (hZ.eigenvectorUnitary : Matrix n n ℂ)
  set e := hZ.eigenvalues
  have hZs : Z = U * diagonal (fun a => (e a : ℂ)) * Uᴴ :=
    hZ.spectral_theorem.trans (Unitary.conjStarAlgAut_apply _ _)
  have hU : Uᴴ * U = 1 := Unitary.coe_star_mul_self hZ.eigenvectorUnitary
  have hU' : U * Uᴴ = 1 := mul_eq_one_comm.mp hU
  have htr : Z.trace.re = ∑ c, e c := by
    rw [hZ.trace_eq_sum_eigenvalues, Complex.re_sum]
    rfl
  have heq : ∀ a b, e a = e b := by
    intro a b
    by_cases hab : a = b
    · rw [hab]
    refine eq_of_forall_add_le_mul_add_div fun u hu => ?_
    set s : n → ℝ := fun c => if c = a then Real.sqrt u else if c = b then (Real.sqrt u)⁻¹ else 1
    have hsq : 0 < Real.sqrt u := Real.sqrt_pos.2 hu
    have hs : ∏ c, s c = 1 := by
      rw [Fintype.prod_eq_mul a b hab fun c hc => by simp [s, hc.1, hc.2]]
      simp [s, Ne.symm hab, hsq.ne']
    have hL : ‖(diagonal (fun c => (s c : ℂ)) * Uᴴ).det‖ = 1 := by
      rw [det_mul, norm_mul, det_conjTranspose, norm_star,
        norm_det_eq_one_of_conjTranspose_mul_self hU, mul_one, det_diagonal,
        ← Complex.ofReal_prod, hs, Complex.ofReal_one, norm_one]
    have h1 := h _ hL
    have e1 : diagonal (fun c => (s c : ℂ)) * Uᴴ * Z * (diagonal (fun c => (s c : ℂ)) * Uᴴ)ᴴ =
        diagonal (fun c => (s c : ℂ)) * diagonal (fun a => (e a : ℂ)) *
          diagonal (fun c => (s c : ℂ)) := by
      rw [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_diagonal_ofReal, hZs]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Uᴴ U, hU, Matrix.one_mul, ← Matrix.mul_assoc Uᴴ U, hU,
        Matrix.one_mul]
    rw [e1, re_trace_diagonal_mul_mul_diagonal, htr] at h1
    simp only [diagonal_apply_eq, Complex.ofReal_re] at h1
    have e2 : ∑ c, s c ^ 2 * e c - ∑ c, e c = (u - 1) * e a + (u⁻¹ - 1) * e b := by
      rw [← Finset.sum_sub_distrib, Fintype.sum_eq_add a b hab fun c hc => by
        simp [s, hc.1, hc.2]]
      have hsa : s a = Real.sqrt u := ite_eq_left rfl
      have hsb : s b = (Real.sqrt u)⁻¹ := by simp [s, Ne.symm hab]
      rw [hsa, hsb, inv_pow, Real.sq_sqrt hu.le]
      ring
    rw [div_eq_mul_inv]
    linarith
  by_cases hn : IsEmpty n
  · exact ⟨0, Subsingleton.elim _ _⟩
  · obtain ⟨a⟩ := not_isEmpty_iff.1 hn
    refine ⟨e a, ?_⟩
    have hd : diagonal (fun c => (e c : ℂ)) = (e a : ℂ) • 1 := by
      rw [smul_one_eq_diagonal]
      congr 1
      funext c
      rw [heq c a]
    rw [hZs, hd, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hU']

theorem eq_of_forall_isUnit_det {α β : Matrix n n ℂ} (hα : α.IsHermitian) (hβ : β.IsHermitian)
    (h : ∀ S : Matrix n n ℂ, IsUnit S.det →
      α.trace.re + β.trace.re ≤ (Sᴴ * α * S).trace.re + (S⁻¹ * β * S⁻¹ᴴ).trace.re) :
    α = β := by
  have hγ : (α - β).IsHermitian := hα.sub hβ
  set U : Matrix n n ℂ := (hγ.eigenvectorUnitary : Matrix n n ℂ)
  set e := hγ.eigenvalues
  have hγs : α - β = U * diagonal (fun a => (e a : ℂ)) * Uᴴ :=
    hγ.spectral_theorem.trans (Unitary.conjStarAlgAut_apply _ _)
  have hU : Uᴴ * U = 1 := Unitary.coe_star_mul_self hγ.eigenvectorUnitary
  have hU' : U * Uᴴ = 1 := mul_eq_one_comm.mp hU
  have htr : ∀ W : Matrix n n ℂ, W.trace.re = ∑ c, ((Uᴴ * W * U) c c).re := by
    intro W
    rw [← Complex.re_sum]
    congr 1
    change W.trace = (Uᴴ * W * U).trace
    rw [Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc, hU', Matrix.mul_one]
  have e3 : ∀ W : Matrix n n ℂ, (U * W * Uᴴ).trace.re = W.trace.re := fun W => by
    rw [Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc, hU, Matrix.mul_one]
  have hdiag : ∀ a, ((Uᴴ * α * U) a a).re = ((Uᴴ * β * U) a a).re := by
    intro a
    refine eq_of_forall_add_le_mul_add_div fun u hu => ?_
    set s : n → ℝ := fun c => if c = a then Real.sqrt u else 1
    set s' : n → ℝ := fun c => if c = a then (Real.sqrt u)⁻¹ else 1
    have hsq : 0 < Real.sqrt u := Real.sqrt_pos.2 hu
    have hDD : diagonal (fun c => (s' c : ℂ)) * diagonal (fun c => (s c : ℂ)) = 1 := by
      rw [diagonal_mul_diagonal, ← diagonal_one]
      congr 1
      funext c
      by_cases hc : c = a
      · simp [s, s', hc, hsq.ne']
      · simp [s, s', hc]
    have hleft : U * diagonal (fun c => (s' c : ℂ)) * Uᴴ *
        (U * diagonal (fun c => (s c : ℂ)) * Uᴴ) = 1 := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Uᴴ U, hU, Matrix.one_mul,
        ← Matrix.mul_assoc (diagonal fun c => (s' c : ℂ)) (diagonal fun c => (s c : ℂ)), hDD,
        Matrix.one_mul, hU']
    have hinv := inv_eq_left_inv hleft
    have h1 := h _ (isUnit_det_of_left_inverse hleft)
    have e1 : (U * diagonal (fun c => (s c : ℂ)) * Uᴴ)ᴴ * α *
        (U * diagonal (fun c => (s c : ℂ)) * Uᴴ) =
        U * (diagonal (fun c => (s c : ℂ)) * (Uᴴ * α * U) * diagonal (fun c => (s c : ℂ))) *
          Uᴴ := by
      rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
        conjTranspose_diagonal_ofReal]
      simp only [Matrix.mul_assoc]
    have e2 : (U * diagonal (fun c => (s c : ℂ)) * Uᴴ)⁻¹ * β *
        (U * diagonal (fun c => (s c : ℂ)) * Uᴴ)⁻¹ᴴ =
        U * (diagonal (fun c => (s' c : ℂ)) * (Uᴴ * β * U) * diagonal (fun c => (s' c : ℂ))) *
          Uᴴ := by
      rw [hinv, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
        conjTranspose_diagonal_ofReal]
      simp only [Matrix.mul_assoc]
    rw [e1, e2, e3, e3, re_trace_diagonal_mul_mul_diagonal,
      re_trace_diagonal_mul_mul_diagonal, htr α, htr β] at h1
    have e4 : ∑ c, s c ^ 2 * ((Uᴴ * α * U) c c).re - ∑ c, ((Uᴴ * α * U) c c).re =
        (u - 1) * ((Uᴴ * α * U) a a).re := by
      rw [← Finset.sum_sub_distrib, Fintype.sum_eq_single a fun c hc => by simp [s, hc]]
      simp only [s, ite_eq_left rfl, Real.sq_sqrt hu.le]
      ring
    have e5 : ∑ c, s' c ^ 2 * ((Uᴴ * β * U) c c).re - ∑ c, ((Uᴴ * β * U) c c).re =
        (u⁻¹ - 1) * ((Uᴴ * β * U) a a).re := by
      rw [← Finset.sum_sub_distrib, Fintype.sum_eq_single a fun c hc => by simp [s', hc]]
      simp only [s', ite_eq_left rfl, inv_pow, Real.sq_sqrt hu.le]
      ring
    rw [div_eq_mul_inv]
    linarith
  have he : ∀ a, e a = 0 := by
    intro a
    have h1 : Uᴴ * (α - β) * U = diagonal (fun a => (e a : ℂ)) := by
      rw [hγs]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Uᴴ U, hU, Matrix.one_mul, Matrix.mul_one]
    have h2 := congrArg (fun W => (W a a).re) h1
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_apply, Complex.sub_re,
      diagonal_apply_eq, Complex.ofReal_re] at h2
    rw [hdiag a, sub_self] at h2
    exact h2.symm
  have h0 : α - β = 0 := by
    rw [hγs]
    have h3 : (fun a => (e a : ℂ)) = 0 := by
      funext a
      simp [he a]
    rw [h3]
    simp
  exact sub_eq_zero.1 h0

end Diagonal
section Orbit

variable {n p J : Type*} [Fintype n] [Fintype p] [Fintype J] [DecidableEq n] [DecidableEq p]

noncomputable def scalingAction (L : Matrix n n ℂ) (R : Matrix p p ℂ) (T : J → Matrix p p ℂ)
    (z : (J → Matrix n p ℂ) × (J → Matrix p p ℂ)) : (J → Matrix n p ℂ) × (J → Matrix p p ℂ) :=
  (fun j => L * z.1 j * T j, fun j => R * z.2 j * (T j)⁻¹ᴴ)

noncomputable def scalingOrbit (P : J → Matrix n p ℂ) (Q : J → Matrix p p ℂ) :
    Set ((J → Matrix n p ℂ) × (J → Matrix p p ℂ)) :=
  {z | ∃ (L : Matrix n n ℂ) (R : Matrix p p ℂ) (T : J → Matrix p p ℂ), ‖L.det‖ = 1 ∧
    ‖R.det‖ = 1 ∧ (∀ j, IsUnit (T j).det) ∧ z = scalingAction L R T (P, Q)}

noncomputable def pairFrobeniusSq (z : (J → Matrix n p ℂ) × (J → Matrix p p ℂ)) : ℝ :=
  ∑ j, (frobeniusSq (z.1 j) + frobeniusSq (z.2 j))

omit [Fintype J] [DecidableEq n] in
theorem scalingAction_scalingAction (L L₀ : Matrix n n ℂ) (R R₀ : Matrix p p ℂ)
    (T T₀ : J → Matrix p p ℂ) (z : (J → Matrix n p ℂ) × (J → Matrix p p ℂ)) :
    scalingAction L₀ R₀ T₀ (scalingAction L R T z) =
      scalingAction (L₀ * L) (R₀ * R) (fun j => T j * T₀ j) z := by
  simp only [scalingAction, Matrix.mul_inv_rev, conjTranspose_mul, Matrix.mul_assoc]

omit [Fintype J] in
theorem mapsTo_scalingAction {L₀ : Matrix n n ℂ} {R₀ : Matrix p p ℂ} {T₀ : J → Matrix p p ℂ}
    (hL₀ : ‖L₀.det‖ = 1) (hR₀ : ‖R₀.det‖ = 1) (hT₀ : ∀ j, IsUnit (T₀ j).det)
    (P : J → Matrix n p ℂ) (Q : J → Matrix p p ℂ) :
    Set.MapsTo (scalingAction L₀ R₀ T₀) (scalingOrbit P Q) (scalingOrbit P Q) := by
  rintro _ ⟨L, R, T, hL, hR, hT, rfl⟩
  refine ⟨L₀ * L, R₀ * R, fun j => T j * T₀ j, ?_, ?_, fun j => ?_,
    scalingAction_scalingAction _ _ _ _ _ _ _⟩
  · rw [det_mul, norm_mul, hL₀, hL, one_mul]
  · rw [det_mul, norm_mul, hR₀, hR, one_mul]
  · rw [det_mul]
    exact (hT j).mul (hT₀ j)

omit [Fintype J] [DecidableEq n] in
theorem continuous_scalingAction (L : Matrix n n ℂ) (R : Matrix p p ℂ) (T : J → Matrix p p ℂ) :
    Continuous (scalingAction L R T) := by
  refine Continuous.prodMk (continuous_pi fun j => ?_) (continuous_pi fun j => ?_)
  · exact (continuous_const.matrix_mul ((continuous_apply j).comp continuous_fst)).matrix_mul
      continuous_const
  · exact (continuous_const.matrix_mul ((continuous_apply j).comp continuous_snd)).matrix_mul
      continuous_const

omit [DecidableEq n] [DecidableEq p] in
theorem continuous_frobeniusSq {m q : Type*} [Fintype m] [Fintype q] :
    Continuous (frobeniusSq : Matrix m q ℂ → ℝ) := by
  have h : ∀ (a : m) (b : q), Continuous fun A : Matrix m q ℂ => ‖A a b‖ ^ 2 := fun a b =>
    (continuous_id.matrix_elem a b).norm.pow 2
  unfold frobeniusSq
  fun_prop

omit [DecidableEq n] [DecidableEq p] in
theorem continuous_pairFrobeniusSq :
    Continuous (pairFrobeniusSq : (J → Matrix n p ℂ) × (J → Matrix p p ℂ) → ℝ) := by
  have h1 : ∀ j : J, Continuous fun z : (J → Matrix n p ℂ) × (J → Matrix p p ℂ) =>
      frobeniusSq (z.1 j) := fun j =>
    continuous_frobeniusSq.comp ((continuous_apply j).comp continuous_fst)
  have h2 : ∀ j : J, Continuous fun z : (J → Matrix n p ℂ) × (J → Matrix p p ℂ) =>
      frobeniusSq (z.2 j) := fun j =>
    continuous_frobeniusSq.comp ((continuous_apply j).comp continuous_snd)
  unfold pairFrobeniusSq
  fun_prop

omit [DecidableEq n] [DecidableEq p] in
theorem frobeniusSq_fst_le_pairFrobeniusSq (z : (J → Matrix n p ℂ) × (J → Matrix p p ℂ))
    (j : J) : frobeniusSq (z.1 j) ≤ pairFrobeniusSq z :=
  (le_add_of_nonneg_right (frobeniusSq_nonneg _)).trans
    (Finset.single_le_sum (f := fun j => frobeniusSq (z.1 j) + frobeniusSq (z.2 j))
      (fun _ _ => add_nonneg (frobeniusSq_nonneg _) (frobeniusSq_nonneg _)) (Finset.mem_univ j))

omit [DecidableEq n] [DecidableEq p] in
theorem frobeniusSq_snd_le_pairFrobeniusSq (z : (J → Matrix n p ℂ) × (J → Matrix p p ℂ))
    (j : J) : frobeniusSq (z.2 j) ≤ pairFrobeniusSq z :=
  (le_add_of_nonneg_left (frobeniusSq_nonneg _)).trans
    (Finset.single_le_sum (f := fun j => frobeniusSq (z.1 j) + frobeniusSq (z.2 j))
      (fun _ _ => add_nonneg (frobeniusSq_nonneg _) (frobeniusSq_nonneg _)) (Finset.mem_univ j))

omit [DecidableEq n] [DecidableEq p] in
theorem exists_isMinOn_closure_pairFrobeniusSq
    {O : Set ((J → Matrix n p ℂ) × (J → Matrix p p ℂ))} (hO : O.Nonempty) :
    ∃ z ∈ closure O, ∀ w ∈ closure O, pairFrobeniusSq z ≤ pairFrobeniusSq w := by
  obtain ⟨z₀, hz₀⟩ := hO
  set c := pairFrobeniusSq z₀
  have hle : ∀ x : ℝ, 0 ≤ x → x ^ 2 ≤ c → x ≤ c + 1 := fun x hx h => by nlinarith
  have hB : IsCompact ((Set.univ.pi fun _ : J => Set.univ.pi fun _ : n => Set.univ.pi
      fun _ : p => Metric.closedBall (0 : ℂ) (c + 1)) ×ˢ (Set.univ.pi fun _ : J =>
      Set.univ.pi fun _ : p => Set.univ.pi fun _ : p => Metric.closedBall (0 : ℂ) (c + 1))) :=
    (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_univ_pi fun _ =>
      isCompact_closedBall _ _).prod
    (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_univ_pi fun _ =>
      isCompact_closedBall _ _)
  have hK : IsCompact (closure O ∩ {w | pairFrobeniusSq w ≤ c}) := by
    refine hB.of_isClosed_subset
      (isClosed_closure.inter (isClosed_le continuous_pairFrobeniusSq continuous_const)) ?_
    rintro w ⟨-, hw⟩
    refine Set.mem_prod.2 ⟨fun j _ a _ b _ => ?_, fun j _ a _ b _ => ?_⟩
    · show w.1 j a b ∈ Metric.closedBall (0 : ℂ) _
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hle _ (norm_nonneg _) (((norm_sq_le_frobeniusSq _ a b).trans
        (frobeniusSq_fst_le_pairFrobeniusSq w j)).trans hw)
    · show w.2 j a b ∈ Metric.closedBall (0 : ℂ) _
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hle _ (norm_nonneg _) (((norm_sq_le_frobeniusSq _ a b).trans
        (frobeniusSq_snd_le_pairFrobeniusSq w j)).trans hw)
  obtain ⟨z, hz, hmin⟩ := hK.exists_isMinOn ⟨z₀, subset_closure hz₀, le_refl c⟩
    continuous_pairFrobeniusSq.continuousOn
  refine ⟨z, hz.1, fun w hw => ?_⟩
  by_cases hwc : pairFrobeniusSq w ≤ c
  · exact isMinOn_iff.1 hmin w ⟨hw, hwc⟩
  · exact (isMinOn_iff.1 hmin z₀ ⟨subset_closure hz₀, le_refl c⟩).trans (le_of_not_ge hwc)

omit [DecidableEq n] [DecidableEq p] in
theorem frobeniusSq_mul_conjTranspose_le {m q r : Type*} [Fintype m] [Fintype q] [Fintype r]
    (X : Matrix m q ℂ) (Y : Matrix r q ℂ) :
    frobeniusSq (X * Yᴴ) ≤ frobeniusSq X * frobeniusSq Y := by
  have h : ∀ a b, ‖(X * Yᴴ) a b‖ ^ 2 ≤ (∑ c, ‖X a c‖ ^ 2) * ∑ c, ‖Y b c‖ ^ 2 := by
    intro a b
    have h1 : ‖(X * Yᴴ) a b‖ ≤ ∑ c, ‖X a c‖ * ‖Y b c‖ := by
      rw [Matrix.mul_apply]
      refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun c _ => ?_))
      rw [norm_mul, conjTranspose_apply, norm_star]
    exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)
  calc frobeniusSq (X * Yᴴ) ≤ ∑ a, ∑ b, (∑ c, ‖X a c‖ ^ 2) * ∑ c, ‖Y b c‖ ^ 2 :=
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => h a b
    _ = frobeniusSq X * frobeniusSq Y := by
        rw [frobeniusSq, frobeniusSq, Finset.sum_mul_sum]

theorem exists_pos_le_pairFrobeniusSq [Nonempty p] (hcard : Fintype.card p = Fintype.card n)
    (P : J → Matrix n p ℂ) (Q : J → Matrix p p ℂ)
    (hM : ∀ U : Submodule ℂ (p → ℂ),
      finrank ℂ U ≤ finrank ℂ ↥(⨆ j, U.map (P j * (Q j)ᴴ).mulVecLin)) :
    ∃ c > 0, ∀ z ∈ scalingOrbit P Q, c ≤ pairFrobeniusSq z := by
  obtain ⟨c, hc, hle⟩ := exists_pos_le_sum_frobeniusSq hcard (fun j => P j * (Q j)ᴴ) hM
  refine ⟨min 1 (4 * c), lt_min one_pos (by positivity), ?_⟩
  rintro _ ⟨L, R, T, hL, hR, hT, rfl⟩
  set z := scalingAction L R T (P, Q)
  have hprod : ∀ j, z.1 j * (z.2 j)ᴴ = L * (P j * (Q j)ᴴ) * Rᴴ := by
    intro j
    simp only [z, scalingAction, conjTranspose_mul, conjTranspose_conjTranspose,
      Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (T j) (T j)⁻¹, mul_nonsing_inv _ (hT j), Matrix.one_mul]
  have h1 := hle L Rᴴ hL (by rw [det_conjTranspose, norm_star, hR])
  set Ψ := pairFrobeniusSq z
  have hΨ : Ψ = ∑ j, frobeniusSq (z.1 j) + ∑ j, frobeniusSq (z.2 j) := Finset.sum_add_distrib
  have h2 : ∑ j, frobeniusSq (L * (P j * (Q j)ᴴ) * Rᴴ) ≤
      (∑ j, frobeniusSq (z.1 j)) * ∑ j, frobeniusSq (z.2 j) := by
    calc ∑ j, frobeniusSq (L * (P j * (Q j)ᴴ) * Rᴴ)
        ≤ ∑ j, frobeniusSq (z.1 j) * frobeniusSq (z.2 j) := Finset.sum_le_sum fun j _ => by
          rw [← hprod j]
          exact frobeniusSq_mul_conjTranspose_le _ _
      _ ≤ ∑ j, frobeniusSq (z.1 j) * ∑ j, frobeniusSq (z.2 j) :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
            (Finset.single_le_sum (f := fun j => frobeniusSq (z.2 j))
              (fun _ _ => frobeniusSq_nonneg _) (Finset.mem_univ j)) (frobeniusSq_nonneg _)
      _ = _ := (Finset.sum_mul _ _ _).symm
  have hx := Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => frobeniusSq_nonneg (z.1 j)
  have hy := Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => frobeniusSq_nonneg (z.2 j)
  have h3 : 4 * c ≤ Ψ ^ 2 := by
    rw [hΨ]
    nlinarith [sq_nonneg (∑ j, frobeniusSq (z.1 j) - ∑ j, frobeniusSq (z.2 j))]
  have hΨ0 : 0 ≤ Ψ := by rw [hΨ]; positivity
  by_cases hΨ1 : 1 ≤ Ψ
  · exact (min_le_left _ _).trans hΨ1
  · refine (min_le_right _ _).trans (h3.trans ?_)
    nlinarith

end Orbit

end B0120
