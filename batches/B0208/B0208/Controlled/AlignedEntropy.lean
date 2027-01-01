module

public import B0208.Controlled.Aligned
public import B0208.Controlled.Compression

@[expose] public section

namespace B0208

open Finset Matrix B0077
open scoped ComplexOrder

section Matricization

variable {k N : ℕ} (A : Finset (Fin (k + N)))

open scoped Classical in
theorem identityComponentOutside_eq_mul :
    identityComponentOutside A = fun w =>
      (if InsideDiagonal A w then (1 : ℂ) else 0) *
        (if ExistsNonzeroControlNotIn A w ∧ OutsideDiagonal A w then
          ((Real.sqrt (2 ^ (k + N)) : ℂ))⁻¹ else 0) := by
  funext w
  simp only [identityComponentOutside, choiVector_one_apply, forall_diagonal_iff (A := A)]
  by_cases h1 : ExistsNonzeroControlNotIn A w <;> by_cases h2 : InsideDiagonal A w <;>
    by_cases h3 : OutsideDiagonal A w <;> simp [h1, h2, h3]

open scoped Classical in
theorem identityComponentInside_eq_mul :
    identityComponentInside A = fun w =>
      (if ExistsNonzeroControlIn A w ∧ InsideDiagonal A w then (1 : ℂ) else 0) *
        (if ¬ExistsNonzeroControlNotIn A w ∧ OutsideDiagonal A w then
          ((Real.sqrt (2 ^ (k + N)) : ℂ))⁻¹ else 0) := by
  funext w
  simp only [identityComponentInside, choiVector_one_apply, forall_diagonal_iff (A := A)]
  by_cases h1 : ExistsNonzeroControlNotIn A w <;> by_cases h2 : ExistsNonzeroControlIn A w <;>
    by_cases h3 : InsideDiagonal A w <;> by_cases h4 : OutsideDiagonal A w <;>
    simp [h1, h2, h3, h4]

theorem rank_matricization_identityComponentOutside :
    (matricization (D := fun _ => 2) (identityComponentOutside A) (A.disjSum A)).rank ≤ 1 := by
  classical
  rw [identityComponentOutside_eq_mul]
  refine rank_matricization_mul_le_one _ _ (fun w w' h => ?_) (fun w w' h => ?_)
  · simp only [insideDiagonal_congr h]
  · simp only [existsNonzeroControlNotIn_congr h, outsideDiagonal_congr h]

theorem rank_matricization_identityComponentInside :
    (matricization (D := fun _ => 2) (identityComponentInside A) (A.disjSum A)).rank ≤ 1 := by
  classical
  rw [identityComponentInside_eq_mul]
  refine rank_matricization_mul_le_one _ _ (fun w w' h => ?_) (fun w w' h => ?_)
  · simp only [existsNonzeroControlIn_congr h, insideDiagonal_congr h]
  · simp only [existsNonzeroControlNotIn_congr h, outsideDiagonal_congr h]

theorem matricization_mul_conjTranspose_eq_zero (U : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ) :
    matricization (D := fun _ => 2) (identityComponentOutside A) (A.disjSum A) *
      (matricization (D := fun _ => 2) (identityComponentInside A) (A.disjSum A) +
        matricization (D := fun _ => 2) (unitaryComponent k U) (A.disjSum A))ᴴ = 0 := by
  refine mul_conjTranspose_eq_zero_of_columns fun z => ?_
  have hcongr : ∀ a, ExistsNonzeroControlNotIn A
      ((Equiv.piEquivPiSubtypeProd (· ∈ A.disjSum A) (fun _ => Fin 2)).symm (a, z)) ↔
      ExistsNonzeroControlNotIn A
        ((Equiv.piEquivPiSubtypeProd (· ∈ A.disjSum A) (fun _ => Fin 2)).symm
          (fun _ => 0, z)) :=
    fun a => existsNonzeroControlNotIn_congr fun s hs => by
      rw [piEquivPiSubtypeProd_symm_apply_of_not_mem _ _ hs,
        piEquivPiSubtypeProd_symm_apply_of_not_mem _ _ hs]
  by_cases hz : ExistsNonzeroControlNotIn A
      ((Equiv.piEquivPiSubtypeProd (· ∈ A.disjSum A) (fun _ => Fin 2)).symm (fun _ => 0, z))
  · right
    intro a
    have h := (hcongr a).mpr hz
    rw [Matrix.add_apply]
    simp only [matricization, identityComponentInside, unitaryComponent]
    rw [ite_eq_right (not_and_of_not_left _ (not_not_intro h)),
      ite_eq_right (not_controlsZero_of_existsNonzeroControlNotIn h), add_zero]
  · left
    intro a
    simp only [matricization, identityComponentOutside]
    rw [ite_eq_right (fun h' => hz ((hcongr a).mp h'))]

theorem conjTranspose_matricization_mul_eq_zero
    (U : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ) :
    (matricization (D := fun _ => 2) (identityComponentInside A) (A.disjSum A))ᴴ *
      matricization (D := fun _ => 2) (unitaryComponent k U) (A.disjSum A) = 0 := by
  refine conjTranspose_mul_eq_zero_of_rows fun a => ?_
  have hcongr : ∀ z, ExistsNonzeroControlIn A
      ((Equiv.piEquivPiSubtypeProd (· ∈ A.disjSum A) (fun _ => Fin 2)).symm (a, z)) ↔
      ExistsNonzeroControlIn A
        ((Equiv.piEquivPiSubtypeProd (· ∈ A.disjSum A) (fun _ => Fin 2)).symm
          (a, fun _ => 0)) :=
    fun z => existsNonzeroControlIn_congr fun s hs => by
      rw [piEquivPiSubtypeProd_symm_apply_of_mem _ _ hs,
        piEquivPiSubtypeProd_symm_apply_of_mem _ _ hs]
  by_cases ha : ExistsNonzeroControlIn A
      ((Equiv.piEquivPiSubtypeProd (· ∈ A.disjSum A) (fun _ => Fin 2)).symm (a, fun _ => 0))
  · right
    intro z
    simp only [matricization, unitaryComponent]
    rw [ite_eq_right (not_controlsZero_of_existsNonzeroControlIn ((hcongr z).mpr ha))]
  · left
    intro z
    simp only [matricization, identityComponentInside]
    rw [ite_eq_right (not_and_of_not_right _ (fun h => ha ((hcongr z).mp h)))]

theorem sum_norm_sq_components (U : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ)
    (hV : controlledUnitary k U ∈ unitaryGroup (Fin (k + N) → Fin 2) ℂ) :
    frobeniusNorm (matricization (D := fun _ => 2) (identityComponentOutside A) (A.disjSum A)) ^ 2 +
      frobeniusNorm (matricization (D := fun _ => 2) (identityComponentInside A)
        (A.disjSum A)) ^ 2 +
      frobeniusNorm (matricization (D := fun _ => 2) (unitaryComponent k U) (A.disjSum A)) ^ 2 =
      1 := by
  rw [frobeniusNorm_matricization, frobeniusNorm_matricization, frobeniusNorm_matricization,
    euclideanNorm_sq, euclideanNorm_sq, euclideanNorm_sq, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  have h1 : ∑ w, ‖choiVector (controlledUnitary k U) w‖ ^ 2 = 1 := by
    rw [← euclideanNorm_sq, euclideanNorm_sq_eq_re, choiVector_norm two_pos hV, Complex.one_re]
  refine Eq.trans ?_ h1
  rw [choiVector_controlledUnitary_eq U A]
  refine Finset.sum_congr rfl fun w _ => ?_
  simp only [Pi.add_apply, identityComponentOutside, identityComponentInside, unitaryComponent]
  by_cases h₁ : ExistsNonzeroControlNotIn A w
  · simp [h₁, not_controlsZero_of_existsNonzeroControlNotIn h₁]
  · by_cases h₂ : ExistsNonzeroControlIn A w
    · simp [h₁, h₂, not_controlsZero_of_existsNonzeroControlIn h₂]
    · simp [h₁, h₂]

def systemSet (A : Finset (Fin (k + N))) : Finset (Fin N) :=
  univ.filter fun j => Fin.natAdd k j ∈ A

theorem mem_systemSet_disjSum_iff (j : Fin N ⊕ Fin N) :
    j ∈ (systemSet A).disjSum (systemSet A) ↔ systemEmbedding k j ∈ A.disjSum A := by
  rcases j with j | j <;> simp [systemSet, systemEmbedding]

theorem not_mem_systemSet_disjSum_iff (j : Fin N ⊕ Fin N) :
    j ∉ (systemSet A).disjSum (systemSet A) ↔ systemEmbedding k j ∉ A.disjSum A :=
  not_congr (mem_systemSet_disjSum_iff A j)

theorem controlsZero_iff (a : ∀ _ : {s // s ∈ A.disjSum A}, Fin 2)
    (z : ∀ _ : {s // s ∉ A.disjSum A}, Fin 2) :
    ControlsZero ((Equiv.piEquivPiSubtypeProd (· ∈ A.disjSum A) (fun _ => Fin 2)).symm (a, z)) ↔
      ControlFree a ∧ ControlFree z := by
  constructor
  · intro h0
    refine ⟨fun s hs => ?_, fun s hs => ?_⟩
    · obtain ⟨i, hi | hi⟩ := (not_exists_systemEmbedding_iff s.1).mp hs
      · have h := (h0 i).1
        rw [← hi, piEquivPiSubtypeProd_symm_apply_of_mem _ _ s.2] at h
        exact h
      · have h := (h0 i).2
        rw [← hi, piEquivPiSubtypeProd_symm_apply_of_mem _ _ s.2] at h
        exact h
    · obtain ⟨i, hi | hi⟩ := (not_exists_systemEmbedding_iff s.1).mp hs
      · have h := (h0 i).1
        rw [← hi, piEquivPiSubtypeProd_symm_apply_of_not_mem _ _ s.2] at h
        exact h
      · have h := (h0 i).2
        rw [← hi, piEquivPiSubtypeProd_symm_apply_of_not_mem _ _ s.2] at h
        exact h
  · rintro ⟨ha, hz⟩ i
    have hf : ∀ s, (s = Sum.inl (Fin.castAdd N i) ∨ s = Sum.inr (Fin.castAdd N i)) →
        (Equiv.piEquivPiSubtypeProd (· ∈ A.disjSum A) (fun _ => Fin 2)).symm (a, z) s = 0 := by
      intro s hs
      have hne : ¬∃ j, systemEmbedding k j = s := (not_exists_systemEmbedding_iff s).mpr ⟨i, hs⟩
      by_cases hS : s ∈ A.disjSum A
      · rw [piEquivPiSubtypeProd_symm_apply_of_mem _ _ hS]
        exact ha ⟨s, hS⟩ hne
      · rw [piEquivPiSubtypeProd_symm_apply_of_not_mem _ _ hS]
        exact hz ⟨s, hS⟩ hne
    exact ⟨hf _ (Or.inl rfl), hf _ (Or.inr rfl)⟩

theorem piEquivPiSubtypeProd_symm_restrictConfiguration (a : ∀ _ : {s // s ∈ A.disjSum A}, Fin 2)
    (z : ∀ _ : {s // s ∉ A.disjSum A}, Fin 2) (v : Fin N ⊕ Fin N) :
    (Equiv.piEquivPiSubtypeProd (· ∈ (systemSet A).disjSum (systemSet A)) (fun _ => Fin 2)).symm
        (restrictConfiguration (mem_systemSet_disjSum_iff A) a,
          restrictConfiguration (not_mem_systemSet_disjSum_iff A) z) v =
      (Equiv.piEquivPiSubtypeProd (· ∈ A.disjSum A) (fun _ => Fin 2)).symm (a, z)
        (systemEmbedding k v) := by
  by_cases h : v ∈ (systemSet A).disjSum (systemSet A)
  · rw [piEquivPiSubtypeProd_symm_apply_of_mem _ _ h,
      piEquivPiSubtypeProd_symm_apply_of_mem _ _ ((mem_systemSet_disjSum_iff A v).mp h)]
    rfl
  · rw [piEquivPiSubtypeProd_symm_apply_of_not_mem _ _ h,
      piEquivPiSubtypeProd_symm_apply_of_not_mem _ _ ((not_mem_systemSet_disjSum_iff A v).mp h)]
    rfl

theorem matricization_unitaryComponent_eq (U : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ) :
    matricization (D := fun _ => 2) (unitaryComponent k U) (A.disjSum A) =
      (Real.sqrt (2 ^ N) / Real.sqrt (2 ^ (k + N))) •
        (embeddingMatrix (p := (· ∈ A.disjSum A)) (mem_systemSet_disjSum_iff A) *
          matricization (D := fun _ => 2) (choiVector U) ((systemSet A).disjSum (systemSet A)) *
          (embeddingMatrix (p := (· ∉ A.disjSum A)) (not_mem_systemSet_disjSum_iff A))ᴴ) := by
  ext a z
  rw [Matrix.smul_apply, embeddingMatrix_mul_mul_conjTranspose_apply]
  simp only [matricization, unitaryComponent]
  by_cases h : ControlFree a ∧ ControlFree z
  · rw [ite_eq_left ((controlsZero_iff A a z).mpr h), ite_eq_left h, choiVector_apply_two]
    simp only [piEquivPiSubtypeProd_symm_restrictConfiguration, systemEmbedding, Sum.map_inl,
      Sum.map_inr]
    have h₁ : ((Real.sqrt (2 ^ N) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
    have h₂ : ((Real.sqrt (2 ^ (k + N)) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
    rw [Complex.real_smul]
    push_cast
    field_simp
  · rw [ite_eq_right (fun h' => h ((controlsZero_iff A a z).mp h')), ite_eq_right h, smul_zero]

theorem vonNeumannEntropy_matricization_unitaryComponent
    (U : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ) (hU : U ∈ unitaryGroup (Fin N → Fin 2) ℂ) :
    vonNeumannEntropy (matricization (D := fun _ => 2) (unitaryComponent k U) (A.disjSum A) *
        (matricization (D := fun _ => 2) (unitaryComponent k U) (A.disjSum A))ᴴ) =
      (2 ^ k)⁻¹ * vonNeumannEntropy (reducedState (D := fun _ => 2) (choiVector U)
        ((systemSet A).disjSum (systemSet A))) + Real.negMulLog ((2 ^ k)⁻¹) / Real.log 2 ∧
    frobeniusNorm (matricization (D := fun _ => 2) (unitaryComponent k U) (A.disjSum A)) ^ 2 =
      (2 ^ k)⁻¹ := by
  have hE : (embeddingMatrix (p := (· ∈ A.disjSum A)) (mem_systemSet_disjSum_iff A))ᴴ *
      embeddingMatrix (p := (· ∈ A.disjSum A)) (mem_systemSet_disjSum_iff A) = 1 :=
    conjTranspose_embeddingMatrix_mul_self (mem_systemSet_disjSum_iff A)
  have hF : (embeddingMatrix (p := (· ∉ A.disjSum A)) (not_mem_systemSet_disjSum_iff A))ᴴ *
      embeddingMatrix (p := (· ∉ A.disjSum A)) (not_mem_systemSet_disjSum_iff A) = 1 :=
    conjTranspose_embeddingMatrix_mul_self (not_mem_systemSet_disjSum_iff A)
  have hr : Real.sqrt (2 ^ N) / Real.sqrt (2 ^ (k + N)) *
      (Real.sqrt (2 ^ N) / Real.sqrt (2 ^ (k + N))) = (2 ^ k)⁻¹ := by
    rw [div_mul_div_comm, Real.mul_self_sqrt (by positivity), Real.mul_self_sqrt (by positivity),
      pow_add]
    have : (0 : ℝ) < 2 ^ N := by positivity
    field_simp
  have hM : matricization (D := fun _ => 2) (unitaryComponent k U) (A.disjSum A) *
      (matricization (D := fun _ => 2) (unitaryComponent k U) (A.disjSum A))ᴴ =
      (Real.sqrt (2 ^ N) / Real.sqrt (2 ^ (k + N)) *
        (Real.sqrt (2 ^ N) / Real.sqrt (2 ^ (k + N)))) •
        ((embeddingMatrix (p := (· ∈ A.disjSum A)) (mem_systemSet_disjSum_iff A) *
          matricization (D := fun _ => 2) (choiVector U) ((systemSet A).disjSum (systemSet A))) *
        (embeddingMatrix (p := (· ∈ A.disjSum A)) (mem_systemSet_disjSum_iff A) *
          matricization (D := fun _ => 2) (choiVector U)
            ((systemSet A).disjSum (systemSet A)))ᴴ) := by
    rw [matricization_unitaryComponent_eq, conjTranspose_smul, star_trivial, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul]
    congr 1
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc
      (embeddingMatrix (p := (· ∉ A.disjSum A)) (not_mem_systemSet_disjSum_iff A))ᴴ, hF,
      Matrix.one_mul]
  have hMu : frobeniusNorm (matricization (D := fun _ => 2) (choiVector U)
      ((systemSet A).disjSum (systemSet A))) ^ 2 = 1 := by
    rw [frobeniusNorm_matricization, euclideanNorm_sq_eq_re, choiVector_norm two_pos hU,
      Complex.one_re]
  have hEMu : frobeniusNorm
      (embeddingMatrix (p := (· ∈ A.disjSum A)) (mem_systemSet_disjSum_iff A) *
      matricization (D := fun _ => 2) (choiVector U) ((systemSet A).disjSum (systemSet A))) ^ 2 =
      1 := by
    rw [frobeniusNorm_sq_eq_re_trace, conjTranspose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc
        (embeddingMatrix (p := (· ∈ A.disjSum A)) (mem_systemSet_disjSum_iff A))ᴴ, hE,
      Matrix.one_mul, ← frobeniusNorm_sq_eq_re_trace, hMu]
  have htr : ((embeddingMatrix (p := (· ∈ A.disjSum A)) (mem_systemSet_disjSum_iff A) *
      matricization (D := fun _ => 2) (choiVector U) ((systemSet A).disjSum (systemSet A))) *
      (embeddingMatrix (p := (· ∈ A.disjSum A)) (mem_systemSet_disjSum_iff A) *
        matricization (D := fun _ => 2) (choiVector U)
          ((systemSet A).disjSum (systemSet A)))ᴴ).trace.re = 1 := by
    rw [re_trace_mul_conjTranspose, hEMu]
  constructor
  · rw [hM, vonNeumannEntropy_smul (isHermitian_mul_conjTranspose_self _), htr,
      vonNeumannEntropy_isometry_mul _ hE, hr, mul_one, reducedState_eq_mul_conjTranspose]
  · rw [← re_trace_mul_conjTranspose, hM, Matrix.trace_smul, Complex.smul_re, htr, hr,
      smul_eq_mul, mul_one]

theorem vonNeumannEntropy_choiVector_controlledUnitary_le
    (U : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ) (hU : U ∈ unitaryGroup (Fin N → Fin 2) ℂ) :
    vonNeumannEntropy (reducedState (D := fun _ => 2) (choiVector (controlledUnitary k U))
        (A.disjSum A)) ≤
      Real.logb 2 3 + vonNeumannEntropy (reducedState (D := fun _ => 2) (choiVector U)
        ((systemSet A).disjSum (systemSet A))) / 2 ^ k := by
  have hV := controlledUnitary_mem_unitaryGroup k hU
  rw [reducedState_eq_mul_conjTranspose, choiVector_controlledUnitary_eq U A, matricization_add,
    matricization_add]
  have hmain := vonNeumannEntropy_mul_conjTranspose_add_le _ _ _
    (matricization_mul_conjTranspose_eq_zero A U) (conjTranspose_matricization_mul_eq_zero A U)
    (rank_matricization_identityComponentOutside A) (rank_matricization_identityComponentInside A)
  obtain ⟨h₃, hn₃⟩ := vonNeumannEntropy_matricization_unitaryComponent A U hU
  have hsum := sum_norm_sq_components A U hV
  rw [h₃] at hmain
  rw [hn₃] at hsum
  have hlog3 : Real.negMulLog (frobeniusNorm (matricization (D := fun _ => 2)
        (identityComponentOutside A) (A.disjSum A)) ^ 2) +
      Real.negMulLog (frobeniusNorm (matricization (D := fun _ => 2)
        (identityComponentInside A) (A.disjSum A)) ^ 2) +
      Real.negMulLog ((2 ^ k)⁻¹) ≤ Real.log 3 := by
    have hp : ∀ i, 0 ≤ ![frobeniusNorm (matricization (D := fun _ => 2)
        (identityComponentOutside A) (A.disjSum A)) ^ 2,
        frobeniusNorm (matricization (D := fun _ => 2)
          (identityComponentInside A) (A.disjSum A)) ^ 2, ((2 : ℝ) ^ k)⁻¹] i := by
      intro i
      fin_cases i <;> simp <;> positivity
    have h := sum_negMulLog_le_log_card _ hp (by simp [Fin.sum_univ_three]; linarith) (N := 3)
      ((card_filter_le _ _).trans (by simp))
    simpa [Fin.sum_univ_three] using h
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h4 := div_le_div_of_nonneg_right hlog3 hl.le
  rw [Real.logb]
  calc _ ≤ _ := hmain
    _ = (Real.negMulLog (frobeniusNorm (matricization (D := fun _ => 2)
          (identityComponentOutside A) (A.disjSum A)) ^ 2) +
        Real.negMulLog (frobeniusNorm (matricization (D := fun _ => 2)
          (identityComponentInside A) (A.disjSum A)) ^ 2) +
        Real.negMulLog ((2 ^ k)⁻¹)) / Real.log 2 +
        vonNeumannEntropy (reducedState (D := fun _ => 2) (choiVector U)
          ((systemSet A).disjSum (systemSet A))) / 2 ^ k := by ring
    _ ≤ _ := by linarith

end Matricization

section Numerics

theorem logb_two_three_le : Real.logb 2 3 ≤ 8 / 5 := by
  rw [Real.logb, div_le_iff₀ (Real.log_pos one_lt_two)]
  have h := Real.log_le_log (by norm_num) (show (3 : ℝ) ^ 5 ≤ 2 ^ 8 by norm_num)
  rw [Real.log_pow, Real.log_pow] at h
  push_cast at h
  linarith

theorem sq_le_two_pow {r : ℕ} (hr : 4 ≤ r) : r ^ 2 ≤ 2 ^ r := by
  induction r, hr using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have h1 : (n + 1) ^ 2 ≤ 2 * n ^ 2 := by nlinarith
    calc (n + 1) ^ 2 ≤ 2 * n ^ 2 := h1
      _ ≤ 2 * 2 ^ n := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (n + 1) := by ring

theorem logb_two_le_half {r : ℕ} (hr : 4 ≤ r) : Real.logb 2 r ≤ r / 2 := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hsq : ((r : ℝ)) ^ 2 ≤ 2 ^ r := by exact_mod_cast sq_le_two_pow hr
  rw [Real.logb, div_le_iff₀ (Real.log_pos one_lt_two)]
  have h := Real.log_le_log (by positivity) hsq
  rw [Real.log_pow, Real.log_pow] at h
  push_cast at h
  linarith

theorem twenty_logb_add_le {r : ℕ} (hr : 2 ≤ r) : 20 * Real.logb 2 r + 12 ≤ 87 / 5 * r := by
  rcases (by omega : r = 2 ∨ r = 3 ∨ 4 ≤ r) with h | h | h
  · subst h
    rw [show ((2 : ℕ) : ℝ) = 2 by norm_num, Real.logb_self_eq_one one_lt_two]
    norm_num
  · subst h
    have := logb_two_three_le
    push_cast
    linarith
  · have := logb_two_le_half h
    have h4 : (4 : ℝ) ≤ r := by exact_mod_cast h
    linarith

end Numerics

section Determinant

variable {r k : ℕ}

theorem vonNeumannEntropy_choiVector_controlled_le (hr : 2 ≤ r) (hk : 2 ^ k ≤ r)
    (hn : r ^ 10 * (r * r) + r ^ 10 = r ^ 10 * (r ^ 2 + 1))
    (A : Finset (Fin (k + r ^ 10 * (r ^ 2 + 1)))) :
    vonNeumannEntropy (reducedState (D := fun _ => 2)
        (choiVector (controlledUnitary k (determinantUnitary hn))) (A.disjSum A)) ≤
      25 * r / 2 ^ k := by
  have h1 := vonNeumannEntropy_choiVector_controlledUnitary_le A _
    (determinantUnitary_mem_unitaryGroup hn)
  have h2 := vonNeumannEntropy_choiVector_determinantUnitary_le hr hn (systemSet A)
  have h3 := logb_two_three_le
  have h4 := twenty_logb_add_le hr
  have hkpos : (0 : ℝ) < 2 ^ k := by positivity
  have hk' : (2 : ℝ) ^ k ≤ r := by exact_mod_cast hk
  calc _ ≤ _ := h1
    _ ≤ 8 / 5 + (6 * r + 20 * Real.logb 2 r + 12) / 2 ^ k :=
        add_le_add h3 (div_le_div_of_nonneg_right h2 hkpos.le)
    _ ≤ 25 * r / 2 ^ k := by
        rw [le_div_iff₀ hkpos, add_mul, div_mul_cancel₀ _ hkpos.ne']
        linarith

theorem averageLeastChoiEntropy_controlled_le (hr : 2 ≤ r) (hk : 2 ^ k ≤ r)
    (hn : r ^ 10 * (r * r) + r ^ 10 = r ^ 10 * (r ^ 2 + 1)) :
    B0150.averageLeastChoiEntropy (controlledUnitary k (determinantUnitary hn)) ≤
      25 * r / 2 ^ k := by
  rw [B0150.averageLeastChoiEntropy, div_le_iff₀ (by positivity)]
  calc ∑ I : Finset (Fin (k + r ^ 10 * (r ^ 2 + 1))), ⨅ J : Finset (Fin (k + r ^ 10 * (r ^ 2 + 1))),
        vonNeumannEntropy (reducedState (D := fun _ => 2)
          (choiVector (controlledUnitary k (determinantUnitary hn))) (I.disjSum J)) ≤
        ∑ I : Finset (Fin (k + r ^ 10 * (r ^ 2 + 1))), vonNeumannEntropy (reducedState
          (D := fun _ => 2) (choiVector (controlledUnitary k (determinantUnitary hn)))
            (I.disjSum I)) :=
        Finset.sum_le_sum fun I _ => ciInf_le (Set.finite_range _).bddBelow I
    _ ≤ ∑ _I : Finset (Fin (k + r ^ 10 * (r ^ 2 + 1))), (25 * r / 2 ^ k : ℝ) :=
        Finset.sum_le_sum fun I _ => vonNeumannEntropy_choiVector_controlled_le hr hk hn I
    _ = 25 * r / 2 ^ k * 2 ^ (k + r ^ 10 * (r ^ 2 + 1)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_finset, Fintype.card_fin,
          nsmul_eq_mul]
        push_cast
        ring

end Determinant

end B0208
