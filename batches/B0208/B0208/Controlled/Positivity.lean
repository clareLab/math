module

public import B0208.Controlled.AlignedEntropy

@[expose] public section

namespace B0208

open Finset Matrix B0077
open scoped ComplexOrder

section Rank

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

theorem rank_le_one_of_vonNeumannEntropy_eq_zero {ρ : Matrix κ κ ℂ} (hρ : ρ.PosSemidef)
    (htr : ρ.trace = 1) (h0 : vonNeumannEntropy ρ = 0) : ρ.rank ≤ 1 := by
  have hsum : ∑ i, hρ.1.eigenvalues i = 1 := by
    rw [← re_trace_eq_sum_eigenvalues hρ.1, htr, Complex.one_re]
  have hle : ∀ i, hρ.1.eigenvalues i ≤ 1 := fun i => by
    rw [← hsum]
    exact Finset.single_le_sum (fun j _ => hρ.eigenvalues_nonneg j) (mem_univ i)
  rw [vonNeumannEntropy_eq hρ.1, ← Finset.sum_div, div_eq_zero_iff] at h0
  have h1 : ∑ i, Real.negMulLog (hρ.1.eigenvalues i) = 0 :=
    h0.resolve_right (Real.log_pos one_lt_two).ne'
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
    Real.negMulLog_nonneg (hρ.eigenvalues_nonneg i) (hle i)).mp h1
  have h3 : ∀ i, hρ.1.eigenvalues i ≠ 0 → hρ.1.eigenvalues i = 1 := by
    intro i hi
    by_contra h1'
    have hpos : 0 < hρ.1.eigenvalues i := lt_of_le_of_ne (hρ.eigenvalues_nonneg i) (Ne.symm hi)
    have hlt : hρ.1.eigenvalues i < 1 := lt_of_le_of_ne (hle i) h1'
    have hneg := Real.mul_log_neg hpos hlt
    have h := h2 i (mem_univ i)
    rw [Real.negMulLog, neg_mul] at h
    linarith
  rw [hρ.1.rank_eq_card_non_zero_eigs, Fintype.card_subtype]
  have hcard : ((univ.filter fun i => hρ.1.eigenvalues i ≠ 0).card : ℝ) = 1 := by
    have e := Finset.sum_filter_ne_zero (s := univ) (f := fun i => hρ.1.eigenvalues i)
    rw [← hsum, ← e, Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
    exact Finset.sum_congr rfl fun i hi => (h3 i (mem_filter.mp hi).2).symm
  exact_mod_cast hcard.le

theorem minor_eq_of_rank_le_one {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    [DecidableEq β] {M : Matrix α β ℂ} (hM : M.rank ≤ 1) (a a' : α) (z z' : β) :
    M a z * M a' z' = M a z' * M a' z := by
  by_contra h
  let P : Matrix (Fin 2) α ℂ := Matrix.of fun i x => if x = ![a, a'] i then 1 else 0
  let Q : Matrix β (Fin 2) ℂ := Matrix.of fun y j => if y = ![z, z'] j then 1 else 0
  have hPM : ∀ i y, (P * M) i y = M (![a, a'] i) y := fun i y => by
    simp [P, Matrix.mul_apply]
  have hPMQ : ∀ i j, (P * M * Q) i j = M (![a, a'] i) (![z, z'] j) := fun i j => by
    rw [Matrix.mul_apply]
    simp [hPM, Q]
  have hB : P * M * Q = !![M a z, M a z'; M a' z, M a' z'] := by
    ext i j
    rw [hPMQ]
    fin_cases i <;> fin_cases j <;> rfl
  have hdet : (P * M * Q).det ≠ 0 := by
    rw [hB, det_fin_two_of]
    exact sub_ne_zero.mpr h
  have hrank : (P * M * Q).rank = 2 := by
    rw [rank_of_isUnit _ ((isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet)),
      Fintype.card_fin]
  have hle : (P * M * Q).rank ≤ M.rank := (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
  omega

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem mul_eq_of_rank_matricization_le_one {S : Finset ι} {ψ : (ι → Fin 2) → ℂ}
    (h : (matricization (D := fun _ => 2) ψ S).rank ≤ 1) (w w' : ι → Fin 2) :
    ψ w * ψ w' = ψ (fun s => if s ∈ S then w s else w' s) *
      ψ (fun s => if s ∈ S then w' s else w s) := by
  have hm := minor_eq_of_rank_le_one h (fun s => w s.1) (fun s => w' s.1) (fun s => w s.1)
    (fun s => w' s.1)
  have e : ∀ u u' : ι → Fin 2, (Equiv.piEquivPiSubtypeProd (· ∈ S) (fun i => Fin 2)).symm
      (fun s => u s.1, fun s => u' s.1) = fun s => if s ∈ S then u s else u' s := by
    intro u u'
    funext s
    by_cases hs : s ∈ S <;> simp [Equiv.piEquivPiSubtypeProd_symm_apply, hs]
  have e' : ∀ u : ι → Fin 2, (fun s => if s ∈ S then u s else u s) = u := fun u => by
    funext s
    exact ite_self _
  simp only [matricization, e, e'] at hm
  exact hm

theorem vonNeumannEntropy_pos_of_mul_ne_zero {ψ : (ι → Fin 2) → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1)
    (S : Finset ι) (w w' : ι → Fin 2) (h₁ : ψ w ≠ 0) (h₂ : ψ w' ≠ 0)
    (h₃ : ψ (fun s => if s ∈ S then w s else w' s) = 0) :
    0 < vonNeumannEntropy (reducedState (D := fun _ => 2) ψ S) := by
  refine lt_of_le_of_ne (vonNeumannEntropy_reducedState_nonneg ψ hψ S) fun he => ?_
  have hrank : (matricization (D := fun _ => 2) ψ S).rank ≤ 1 := by
    rw [← rank_self_mul_conjTranspose, ← reducedState_eq_mul_conjTranspose]
    exact rank_le_one_of_vonNeumannEntropy_eq_zero (posSemidef_reducedState ψ S)
      ((trace_reducedState ψ S).trans hψ) he.symm
  have hm := mul_eq_of_rank_matricization_le_one hrank w w'
  rw [h₃, zero_mul] at hm
  exact mul_ne_zero h₁ h₂ hm

end Rank

section JordanWigner

variable {K : ℕ}

theorem jordanWignerOperator_apply_eq_zero_of_eq {l : Fin K} {y x : Fin K → Fin 2}
    (h : y l = x l) : jordanWignerOperator l y x = 0 := by
  rw [jordanWignerOperator, productOperator]
  refine Finset.prod_eq_zero (mem_univ l) ?_
  simp only [jordanWignerFactor, lt_irrefl, ite_false, ite_true]
  rw [h]
  generalize x l = a
  fin_cases a <;> simp [pauliX]

theorem jordanWignerOperator_apply_eq_zero_of_ne {l s : Fin K} {y x : Fin K → Fin 2}
    (hs : s ≠ l) (h : y s ≠ x s) : jordanWignerOperator l y x = 0 := by
  rw [jordanWignerOperator, productOperator]
  refine Finset.prod_eq_zero (mem_univ s) ?_
  revert h
  generalize y s = a
  generalize x s = b
  intro h
  by_cases hlt : s < l
  · simp only [jordanWignerFactor, hlt, ite_true]
    fin_cases a <;> fin_cases b <;> simp_all [pauliZ]
  · simp only [jordanWignerFactor, hlt, hs, ite_false]
    fin_cases a <;> fin_cases b <;> simp_all

theorem jordanWignerOperator_single_zero (l : Fin K) :
    jordanWignerOperator l (Pi.single l 1) 0 = 1 := by
  rw [jordanWignerOperator, productOperator]
  refine Finset.prod_eq_one fun t _ => ?_
  by_cases htl : t = l
  · subst htl
    simp [jordanWignerFactor, pauliX]
  · by_cases hlt : t < l
    · simp [jordanWignerFactor, hlt, htl, pauliZ]
    · simp only [jordanWignerFactor, hlt, htl, ite_false]
      rw [Matrix.one_apply, Pi.single_eq_of_ne htl, Pi.zero_apply, ite_eq_left rfl]

theorem jordanWignerOperator_zero_single (l : Fin K) :
    jordanWignerOperator l 0 (Pi.single l 1) = 1 := by
  rw [jordanWignerOperator, productOperator]
  refine Finset.prod_eq_one fun t _ => ?_
  by_cases htl : t = l
  · subst htl
    simp [jordanWignerFactor, pauliX]
  · by_cases hlt : t < l
    · simp [jordanWignerFactor, hlt, htl, pauliZ]
    · simp only [jordanWignerFactor, hlt, htl, ite_false]
      rw [Matrix.one_apply, Pi.single_eq_of_ne htl, Pi.zero_apply, ite_eq_left rfl]

theorem sum_jordanWignerOperator_single_zero (l₀ : Fin K) :
    ∑ l, jordanWignerOperator l (Pi.single l₀ 1) 0 = 1 := by
  rw [Finset.sum_eq_single l₀ (fun l _ hl => jordanWignerOperator_apply_eq_zero_of_ne
    (s := l₀) (Ne.symm hl) (by simp)) (by simp), jordanWignerOperator_single_zero]

theorem sum_jordanWignerOperator_zero_single (l₀ : Fin K) :
    ∑ l, jordanWignerOperator l 0 (Pi.single l₀ 1) = 1 := by
  rw [Finset.sum_eq_single l₀ (fun l _ hl => jordanWignerOperator_apply_eq_zero_of_ne
    (s := l₀) (Ne.symm hl) (by simp)) (by simp), jordanWignerOperator_zero_single]

theorem sum_jordanWignerOperator_self (τ : Fin K → Fin 2) :
    ∑ l, jordanWignerOperator l τ τ = 0 :=
  Finset.sum_eq_zero fun _ _ => jordanWignerOperator_apply_eq_zero_of_eq rfl

theorem sum_jordanWignerOperator_pair_zero {l₀ l₂ : Fin K} (h : l₀ ≠ l₂) :
    ∑ l, jordanWignerOperator l (Function.update (Pi.single l₀ 1) l₂ 1) 0 = 0 := by
  refine Finset.sum_eq_zero fun l _ => ?_
  by_cases hl : l = l₀
  · subst hl
    exact jordanWignerOperator_apply_eq_zero_of_ne (s := l₂) (Ne.symm h) (by simp)
  · exact jordanWignerOperator_apply_eq_zero_of_ne (s := l₀) (Ne.symm hl) (by simp [h])

end JordanWigner

section Witness

theorem exists_signMatrix_det_ne_zero (r : ℕ) :
    ∃ X : Fin r → Fin r → Fin 2, (signMatrix X).det ≠ 0 := by
  by_contra h
  push Not at h
  have hs := sum_det_signMatrix_sq r
  rw [Finset.sum_eq_zero fun X _ => by rw [h X]; ring] at hs
  have : (0 : ℝ) < 2 ^ (r * r) * r.factorial :=
    mul_pos (by positivity) (by exact_mod_cast Nat.factorial_pos r)
  linarith

noncomputable def nonsingularSignMatrix (r : ℕ) : Fin r → Fin r → Fin 2 :=
  Classical.choose (exists_signMatrix_det_ne_zero r)
theorem det_nonsingularSignMatrix_ne_zero (r : ℕ) :
    (signMatrix (nonsingularSignMatrix r)).det ≠ 0 :=
  Classical.choose_spec (exists_signMatrix_det_ne_zero r)

noncomputable def witnessControls (r : ℕ) : Fin (r ^ 10) → Fin r → Fin r → Fin 2 :=
  fun _ => nonsingularSignMatrix r

theorem exists_blockUnitary_witnessControls {r : ℕ} (hr : 1 ≤ r) :
    ∃ κ : ℂ, κ ≠ 0 ∧ ∀ τ' τ : Fin (r ^ 10) → Fin 2,
      blockUnitary (witnessControls r) τ' τ = κ * ∑ l, jordanWignerOperator l τ' τ := by
  set d := detAmplitude (nonsingularSignMatrix r) with hd
  have hd0 : d ≠ 0 := by
    rw [hd, detAmplitude]
    exact div_ne_zero (det_nonsingularSignMatrix_ne_zero r)
      (Real.sqrt_pos.mpr (by exact_mod_cast Nat.factorial_pos r)).ne'
  have hK : (0 : ℝ) < ((r ^ 10 : ℕ) : ℝ) := by exact_mod_cast pow_pos (by omega) 10
  have hms : meanSquare (witnessControls r) = d ^ 2 := by
    rw [meanSquare]
    simp only [witnessControls, ← hd, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    field_simp
  have hms0 : meanSquare (witnessControls r) ≠ 0 := by
    rw [hms]
    exact pow_ne_zero 2 hd0
  refine ⟨((1 / Real.sqrt (meanSquare (witnessControls r)) : ℝ) : ℂ) *
      ((d / Real.sqrt ((r ^ 10 : ℕ) : ℝ) : ℝ) : ℂ), ?_, fun τ' τ => ?_⟩
  · refine mul_ne_zero ?_ ?_
    · rw [Complex.ofReal_ne_zero]
      exact one_div_ne_zero (Real.sqrt_pos.mpr (lt_of_le_of_ne (meanSquare_nonneg _)
        (Ne.symm hms0))).ne'
    · rw [Complex.ofReal_ne_zero]
      exact div_ne_zero hd0 (Real.sqrt_pos.mpr hK).ne'
  · rw [blockUnitary, ite_eq_right hms0, Matrix.smul_apply, blockOperator, Matrix.sum_apply,
      smul_eq_mul]
    simp only [Matrix.smul_apply, smul_eq_mul, witnessControls, ← hd]
    rw [← Finset.mul_sum, mul_assoc]

variable {r : ℕ} (hn : r ^ 10 * (r * r) + r ^ 10 = r ^ 10 * (r ^ 2 + 1)) (k : ℕ)

noncomputable def witnessConfiguration (τ : Fin (r ^ 10) → Fin 2) :
    Fin (k + r ^ 10 * (r ^ 2 + 1)) → Fin 2 :=
  (controlSplitEquiv k _).symm ((configurationEquiv hn).symm (τ, witnessControls r), 0)

noncomputable def targetSite (l : Fin (r ^ 10)) : Fin (k + r ^ 10 * (r ^ 2 + 1)) :=
  Fin.natAdd k (qubitEquiv hn (Sum.inr l))

theorem targetSite_injective : Function.Injective (targetSite hn k) := by
  intro l l' h
  rw [targetSite, targetSite, Fin.natAdd_inj] at h
  simpa using (qubitEquiv hn).injective h

theorem witnessConfiguration_targetSite (τ : Fin (r ^ 10) → Fin 2) (l : Fin (r ^ 10)) :
    witnessConfiguration hn k τ (targetSite hn k l) = τ l := by
  rw [witnessConfiguration, targetSite, ← finSumFinEquiv_apply_right,
    controlSplitEquiv_symm_apply_finSumFinEquiv]
  simp [configurationEquiv]

theorem witnessConfiguration_eq_of_forall (τ τ' : Fin (r ^ 10) → Fin 2)
    (m : Fin (k + r ^ 10 * (r ^ 2 + 1))) (h : ∀ l, m = targetSite hn k l → τ l = τ' l) :
    witnessConfiguration hn k τ m = witnessConfiguration hn k τ' m := by
  obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective m
  rw [witnessConfiguration, witnessConfiguration, controlSplitEquiv_symm_apply_finSumFinEquiv,
    controlSplitEquiv_symm_apply_finSumFinEquiv]
  rcases s with i | q
  · rfl
  · obtain ⟨p, rfl⟩ := (qubitEquiv hn).surjective q
    rcases p with ⟨l, i, j⟩ | l
    · simp [configurationEquiv]
    · have := h l (by rw [targetSite, finSumFinEquiv_apply_right])
      simp [configurationEquiv, this]

theorem controlledUnitary_witnessConfiguration (τ' τ : Fin (r ^ 10) → Fin 2) :
    controlledUnitary k (determinantUnitary hn) (witnessConfiguration hn k τ')
        (witnessConfiguration hn k τ) = blockUnitary (witnessControls r) τ' τ := by
  rw [witnessConfiguration, witnessConfiguration, controlledUnitary_apply_zero]
  simp [determinantUnitary, blockDiagonal_apply_eq]

theorem choiVector_controlled_witness (τ τ' : Fin (r ^ 10) → Fin 2) :
    choiVector (controlledUnitary k (determinantUnitary hn))
        (Sum.elim (witnessConfiguration hn k τ) (witnessConfiguration hn k τ')) =
      blockUnitary (witnessControls r) τ' τ /
        (Real.sqrt (2 ^ (k + r ^ 10 * (r ^ 2 + 1))) : ℂ) := by
  rw [choiVector_apply_two]
  exact congrArg (· / _) (controlledUnitary_witnessConfiguration hn k τ' τ)

end Witness

section Average

theorem iInf_pos_of_forall_pos {α : Type*} [Finite α] [Nonempty α] {f : α → ℝ}
    (h : ∀ a, 0 < f a) : 0 < ⨅ a, f a := by
  obtain ⟨a, ha⟩ := Finite.exists_min f
  exact lt_of_lt_of_le (h a) (le_ciInf ha)

theorem averageLeastChoiEntropy_pos_of_forall {n : ℕ}
    {U : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ} (hU : U ∈ unitaryGroup (Fin n → Fin 2) ℂ)
    (I₀ : Finset (Fin n))
    (h : ∀ J : Finset (Fin n),
      0 < vonNeumannEntropy (reducedState (D := fun _ => 2) (choiVector U) (I₀.disjSum J))) :
    0 < B0150.averageLeastChoiEntropy U := by
  unfold B0150.averageLeastChoiEntropy
  apply div_pos _ (by positivity)
  apply lt_of_lt_of_le (iInf_pos_of_forall_pos h)
  apply Finset.single_le_sum (fun I _ => ?_) (mem_univ I₀)
  exact le_ciInf fun J => vonNeumannEntropy_nonneg (posSemidef_reducedState _ _)
    (by rw [trace_reducedState, choiVector_norm two_pos hU])

end Average

section Positive

variable {r k : ℕ} (hn : r ^ 10 * (r * r) + r ^ 10 = r ^ 10 * (r ^ 2 + 1))

theorem vonNeumannEntropy_choiVector_controlled_targetSite_pos (hr : 2 ≤ r) (l₀ : Fin (r ^ 10))
    (J : Finset (Fin (k + r ^ 10 * (r ^ 2 + 1)))) :
    0 < vonNeumannEntropy (reducedState (D := fun _ => 2)
      (choiVector (controlledUnitary k (determinantUnitary hn)))
        (({targetSite hn k l₀} : Finset _).disjSum J)) := by
  obtain ⟨κ, hκ, hblock⟩ := exists_blockUnitary_witnessControls (r := r) (by omega)
  have hV := controlledUnitary_mem_unitaryGroup k (determinantUnitary_mem_unitaryGroup hn)
  have hψ := choiVector_norm two_pos hV
  have hs : ((Real.sqrt (2 ^ (k + r ^ 10 * (r ^ 2 + 1))) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
  have hval : ∀ τ τ', choiVector (controlledUnitary k (determinantUnitary hn))
      (Sum.elim (witnessConfiguration hn k τ) (witnessConfiguration hn k τ')) =
      κ * (∑ l, jordanWignerOperator l τ' τ) /
        (Real.sqrt (2 ^ (k + r ^ 10 * (r ^ 2 + 1))) : ℂ) := fun τ τ' => by
    rw [choiVector_controlled_witness, hblock]
  have hnz : ∀ τ τ', ∑ l, jordanWignerOperator l τ' τ = 1 →
      choiVector (controlledUnitary k (determinantUnitary hn))
        (Sum.elim (witnessConfiguration hn k τ) (witnessConfiguration hn k τ')) ≠ 0 :=
    fun τ τ' h => by
      rw [hval, h, mul_one]
      exact div_ne_zero hκ hs
  have hz : ∀ τ τ', ∑ l, jordanWignerOperator l τ' τ = 0 →
      choiVector (controlledUnitary k (determinantUnitary hn))
        (Sum.elim (witnessConfiguration hn k τ) (witnessConfiguration hn k τ')) = 0 :=
    fun τ τ' h => by rw [hval, h, mul_zero, zero_div]
  have hK : 1 < Fintype.card (Fin (r ^ 10)) := by
    rw [Fintype.card_fin]
    calc 1 < 2 ^ 10 := by norm_num
      _ ≤ r ^ 10 := Nat.pow_le_pow_left hr 10
  obtain ⟨l₂, hl₂⟩ := Fintype.exists_ne_of_one_lt_card hK l₀
  set t := targetSite hn k l₀ with ht
  have memIn : ∀ m, Sum.inl m ∈ ({t} : Finset _).disjSum J ↔ m = t := fun m => by
    rw [Finset.inl_mem_disjSum, Finset.mem_singleton]
  have memOut : ∀ m, Sum.inr m ∈ ({t} : Finset _).disjSum J ↔ m ∈ J := fun m =>
    Finset.inr_mem_disjSum
  have hsingle : ∀ (l₁ : Fin (r ^ 10)) (m : Fin (k + r ^ 10 * (r ^ 2 + 1))),
      m ≠ targetSite hn k l₁ →
      witnessConfiguration hn k (Pi.single l₁ 1) m = witnessConfiguration hn k 0 m :=
    fun l₁ m hm => witnessConfiguration_eq_of_forall hn k _ _ m fun l hl => by
      have : l ≠ l₁ := fun h' => hm (h' ▸ hl)
      simp [this]
  by_cases hA : t ∈ J
  · by_cases hB : ∃ l, l ≠ l₀ ∧ targetSite hn k l ∉ J
    · obtain ⟨l₂, hl₂0, hl₂J⟩ := hB
      refine vonNeumannEntropy_pos_of_mul_ne_zero hψ _
        (Sum.elim (witnessConfiguration hn k 0) (witnessConfiguration hn k (Pi.single l₀ 1)))
        (Sum.elim (witnessConfiguration hn k 0) (witnessConfiguration hn k (Pi.single l₂ 1)))
        (hnz _ _ (sum_jordanWignerOperator_single_zero l₀))
        (hnz _ _ (sum_jordanWignerOperator_single_zero l₂)) ?_
      have hmix : (fun s => if s ∈ ({t} : Finset _).disjSum J then
          Sum.elim (witnessConfiguration hn k 0) (witnessConfiguration hn k (Pi.single l₀ 1)) s
          else Sum.elim (witnessConfiguration hn k 0)
            (witnessConfiguration hn k (Pi.single l₂ 1)) s) =
          Sum.elim (witnessConfiguration hn k 0)
            (witnessConfiguration hn k (Function.update (Pi.single l₀ 1) l₂ 1)) := by
        funext s
        rcases s with m | m
        · simp only [Sum.elim_inl, ite_self]
        · simp only [Sum.elim_inr, memOut]
          split_ifs with hm
          · refine witnessConfiguration_eq_of_forall hn k _ _ m fun l hl => ?_
            have : l ≠ l₂ := by
              rintro rfl
              exact hl₂J (hl ▸ hm)
            simp [this]
          · refine witnessConfiguration_eq_of_forall hn k _ _ m fun l hl => ?_
            have h0 : l ≠ l₀ := by
              intro h'
              rw [h'] at hl
              exact hm (hl ▸ hA)
            by_cases h2 : l = l₂
            · subst h2
              simp
            · simp [h0, h2]
      rw [hmix]
      exact hz _ _ (sum_jordanWignerOperator_pair_zero (Ne.symm hl₂0))
    · push Not at hB
      have hall : ∀ l, targetSite hn k l ∈ J := fun l => by
        by_cases h : l = l₀
        · rw [h]
          exact hA
        · exact hB l h
      refine vonNeumannEntropy_pos_of_mul_ne_zero hψ _
        (Sum.elim (witnessConfiguration hn k 0) (witnessConfiguration hn k (Pi.single l₂ 1)))
        (Sum.elim (witnessConfiguration hn k (Pi.single l₂ 1)) (witnessConfiguration hn k 0))
        (hnz _ _ (sum_jordanWignerOperator_single_zero l₂))
        (hnz _ _ (sum_jordanWignerOperator_zero_single l₂)) ?_
      have hmix : (fun s => if s ∈ ({t} : Finset _).disjSum J then
          Sum.elim (witnessConfiguration hn k 0) (witnessConfiguration hn k (Pi.single l₂ 1)) s
          else Sum.elim (witnessConfiguration hn k (Pi.single l₂ 1))
            (witnessConfiguration hn k 0) s) =
          Sum.elim (witnessConfiguration hn k (Pi.single l₂ 1))
            (witnessConfiguration hn k (Pi.single l₂ 1)) := by
        funext s
        rcases s with m | m
        · simp only [Sum.elim_inl, memIn]
          split_ifs with hm
          · rw [hm, ht]
            exact (hsingle l₂ _ fun h' => hl₂ ((targetSite_injective hn k h').symm)).symm
          · rfl
        · simp only [Sum.elim_inr, memOut]
          split_ifs with hm
          · rfl
          · exact (hsingle l₂ m fun h' => hm (h' ▸ hall l₂)).symm
      rw [hmix]
      exact hz _ _ (sum_jordanWignerOperator_self _)
  · refine vonNeumannEntropy_pos_of_mul_ne_zero hψ _
      (Sum.elim (witnessConfiguration hn k 0) (witnessConfiguration hn k (Pi.single l₀ 1)))
      (Sum.elim (witnessConfiguration hn k (Pi.single l₀ 1)) (witnessConfiguration hn k 0))
      (hnz _ _ (sum_jordanWignerOperator_single_zero l₀))
      (hnz _ _ (sum_jordanWignerOperator_zero_single l₀)) ?_
    have hmix : (fun s => if s ∈ ({t} : Finset _).disjSum J then
        Sum.elim (witnessConfiguration hn k 0) (witnessConfiguration hn k (Pi.single l₀ 1)) s
        else Sum.elim (witnessConfiguration hn k (Pi.single l₀ 1))
          (witnessConfiguration hn k 0) s) =
        Sum.elim (witnessConfiguration hn k 0) (witnessConfiguration hn k 0) := by
      funext s
      rcases s with m | m
      · simp only [Sum.elim_inl, memIn]
        split_ifs with hm
        · rfl
        · exact hsingle l₀ m hm
      · simp only [Sum.elim_inr, memOut]
        split_ifs with hm
        · exact hsingle l₀ m fun h' => hA (by rw [ht, ← h']; exact hm)
        · rfl
    rw [hmix]
    exact hz _ _ (sum_jordanWignerOperator_self _)

theorem averageLeastChoiEntropy_controlled_pos (hr : 2 ≤ r) :
    0 < B0150.averageLeastChoiEntropy (controlledUnitary k (determinantUnitary hn)) :=
  averageLeastChoiEntropy_pos_of_forall
    (controlledUnitary_mem_unitaryGroup k (determinantUnitary_mem_unitaryGroup hn))
    {targetSite hn k ⟨0, pow_pos (by omega) 10⟩}
    fun J => vonNeumannEntropy_choiVector_controlled_targetSite_pos hn hr _ J

end Positive

end B0208
