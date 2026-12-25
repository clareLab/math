module

public import B0122.States.BlockProduct

@[expose] public section

namespace B0122

open B0077 hiding ampliation
open Matrix Polynomial
open scoped ComplexOrder

section Powers

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem pow_sum_of_mul_eq_zero {J : Type*} (s : Finset J) (M : J → Matrix n n ℂ)
    (h : ∀ j ∈ s, ∀ k ∈ s, j ≠ k → M j * M k = 0) (m : ℕ) (hm : 1 ≤ m) :
    (∑ j ∈ s, M j) ^ m = ∑ j ∈ s, M j ^ m := by
  induction m, hm using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [pow_succ, ih, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mul_sum, Finset.sum_eq_single j]
    · rw [pow_succ]
    · intro k hk hkj
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      rw [pow_succ, Matrix.mul_assoc, h j hj k hk (Ne.symm hkj), Matrix.mul_zero]
    · intro hj'
      exact absurd hj hj'

theorem cfc_sum_of_mul_eq_zero {J : Type*} [Fintype J] (M : J → Matrix n n ℂ)
    (hM : ∀ j, (M j).IsHermitian) (hS : (∑ j, M j).IsHermitian)
    (h : ∀ j k, j ≠ k → M j * M k = 0) (f : ℝ → ℝ) (hf : f 0 = 0) :
    hS.cfc f = ∑ j, (hM j).cfc f := by
  obtain ⟨p, hp⟩ := exists_polynomial_eval_eq (insert 0 (Finset.univ.image hS.eigenvalues ∪
    Finset.univ.biUnion fun j => Finset.univ.image (hM j).eigenvalues)) f
  have hc0 : p.coeff 0 = 0 := by
    rw [coeff_zero_eq_eval_zero, hp 0 (Finset.mem_insert_self _ _), hf]
  rw [cfc_eq_aeval _ hS (fun k => Finset.mem_insert_of_mem (Finset.mem_union_left _
    (Finset.mem_image_of_mem _ (Finset.mem_univ k)))) hp]
  have hj : ∀ j, (hM j).cfc f = aeval (M j) p := fun j =>
    cfc_eq_aeval _ (hM j) (fun k => Finset.mem_insert_of_mem (Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j,
        Finset.mem_image_of_mem _ (Finset.mem_univ k)⟩))) hp
  simp only [hj]
  have key : ∀ i ∈ Finset.range (p.natDegree + 1),
      p.coeff i • (∑ j, M j) ^ i = ∑ j, p.coeff i • M j ^ i := by
    intro i _
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · simp [hc0]
    · rw [pow_sum_of_mul_eq_zero _ _ (fun j _ k _ hjk => h j k hjk) i hi, Finset.smul_sum]
  rw [aeval_eq_sum_range, Finset.sum_congr rfl key, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [aeval_eq_sum_range]

theorem matrixRpow_sum_of_mul_eq_zero {J : Type*} [Fintype J] (M : J → Matrix n n ℂ)
    (hM : ∀ j, (M j).IsHermitian) (hS : (∑ j, M j).IsHermitian)
    (h : ∀ j k, j ≠ k → M j * M k = 0) {a : ℝ} (ha : 0 < a) :
    matrixRpow (∑ j, M j) a = ∑ j, matrixRpow (M j) a := by
  rw [matrixRpow, hS.cfc_eq,
    cfc_sum_of_mul_eq_zero M hM hS h (fun x : ℝ => x ^ a) (Real.zero_rpow ha.ne')]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [matrixRpow, (hM j).cfc_eq]

theorem matrixRpow_eq_mul {ρ : Matrix n n ℂ} (hρ : ρ.PosSemidef) {a : ℝ} (ha : 0 < a) :
    matrixRpow ρ a = ρ * matrixRpow ρ (a - 1) ∧ matrixRpow ρ a = matrixRpow ρ (a - 1) * ρ := by
  have he : ∀ k, (hρ.1.eigenvalues k) ^ a = hρ.1.eigenvalues k * hρ.1.eigenvalues k ^ (a - 1) := by
    intro k
    rcases (hρ.eigenvalues_nonneg k).eq_or_lt with h | h
    · rw [← h, Real.zero_rpow ha.ne', zero_mul]
    · rw [Real.rpow_sub_one h.ne']
      field_simp
  rw [matrixRpow, matrixRpow, hρ.1.cfc_eq, hρ.1.cfc_eq]
  constructor
  · calc hρ.1.cfc (fun x => x ^ a) = hρ.1.cfc (fun x => x * x ^ (a - 1)) :=
          cfc_congr_eigenvalues hρ.1 he
      _ = hρ.1.cfc (fun x => x) * hρ.1.cfc (fun x => x ^ (a - 1)) := (cfc_mul_cfc hρ.1 _ _).symm
      _ = ρ * hρ.1.cfc (fun x => x ^ (a - 1)) := by rw [cfc_id_eq]
  · calc hρ.1.cfc (fun x => x ^ a) = hρ.1.cfc (fun x => x ^ (a - 1) * x) :=
          cfc_congr_eigenvalues hρ.1 fun k => by rw [he k, mul_comm]
      _ = hρ.1.cfc (fun x => x ^ (a - 1)) * hρ.1.cfc (fun x => x) := (cfc_mul_cfc hρ.1 _ _).symm
      _ = hρ.1.cfc (fun x => x ^ (a - 1)) * ρ := by rw [cfc_id_eq]

end Powers

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem operatorExtension_apply_ne_zero {S : Finset ι}
    {M : Matrix ({i // i ∈ S} → Fin 2) ({i // i ∈ S} → Fin 2) ℂ} {c c' : ι → Fin 2}
    (h : operatorExtension S M c c' ≠ 0) : ∀ i, i ∉ S → c i = c' i := by
  intro i hi
  simp only [operatorExtension] at h
  split_ifs at h with h'
  · exact congrFun h' ⟨i, hi⟩
  · exact absurd rfl h

theorem operatorExtension_mulVec_support {S : Finset ι} {J : Type*} {r : (ι → Fin 2) → J}
    (hr : ∀ c c' : ι → Fin 2, (∀ i, i ∉ S → c i = c' i) → r c = r c')
    (M : Matrix ({i // i ∈ S} → Fin 2) ({i // i ∈ S} → Fin 2) ℂ) {v : (ι → Fin 2) → ℂ} {j : J}
    (hv : ∀ c, v c ≠ 0 → r c = j) (c : ι → Fin 2) (hc : (operatorExtension S M *ᵥ v) c ≠ 0) :
    r c = j := by
  by_contra hne
  apply hc
  simp only [mulVec, dotProduct]
  refine Finset.sum_eq_zero fun c' _ => ?_
  by_cases h1 : operatorExtension S M c c' = 0
  · rw [h1, zero_mul]
  · by_cases h2 : v c' = 0
    · rw [h2, mul_zero]
    · exact absurd ((hr c c' (operatorExtension_apply_ne_zero h1)).trans (hv c' h2)) hne

theorem qubitState_mulVec_support {S : Finset ι} {J : Type*} {r : (ι → Fin 2) → J}
    (hr : ∀ c c' : ι → Fin 2, (∀ i, i ∈ S → c i = c' i) → r c = r c')
    {β : (ι → Fin 2) → ℂ} {j : J} (hβ : ∀ c, β c ≠ 0 → r c = j) (v : (ι → Fin 2) → ℂ)
    (c : ι → Fin 2) (hc : (operatorExtension S (qubitState β S) *ᵥ v) c ≠ 0) : r c = j := by
  by_contra hne
  apply hc
  rw [operatorExtension_qubitState_apply]
  refine Finset.sum_eq_zero fun d _ => Finset.sum_eq_zero fun e _ => ?_
  split_ifs with hcond
  · by_cases hb : β e = 0
    · rw [hb, zero_mul, zero_mul]
    · exact absurd ((hr c e fun i hi => (hcond.2 i hi).symm).trans (hβ e hb)) hne
  · rfl

theorem qubitState_mulVec_eq_zero {S : Finset ι} {J : Type*} {r : (ι → Fin 2) → J}
    (hr : ∀ c c' : ι → Fin 2, (∀ i, i ∈ S → c i = c' i) → r c = r c')
    {β : (ι → Fin 2) → ℂ} {j : J} (hβ : ∀ c, β c ≠ 0 → r c = j) {v : (ι → Fin 2) → ℂ}
    (hv : ∀ c, r c = j → v c = 0) : operatorExtension S (qubitState β S) *ᵥ v = 0 := by
  funext c
  rw [operatorExtension_qubitState_apply]
  refine Finset.sum_eq_zero fun d _ => Finset.sum_eq_zero fun e _ => ?_
  split_ifs
  · by_cases hb : β (S.piecewise d e) = 0
    · rw [hb, star_zero, mul_zero, zero_mul]
    · have h1 := hβ _ hb
      have h2 : r (S.piecewise d e) = r d := hr _ _ fun i hi => Finset.piecewise_eq_of_mem _ _ _ hi
      rw [hv d (h2 ▸ h1), mul_zero]
  · rfl

omit [Fintype ι] in
theorem piEquivPiSubtypeProd_symm_eq_of_notMem {S : Finset ι} (x y : {i // i ∈ S} → Fin 2)
    (z : {i // i ∉ S} → Fin 2) (i : ι) (hi : i ∉ S) :
    (Equiv.piEquivPiSubtypeProd (· ∈ S) (fun _ => Fin 2)).symm (x, z) i =
      (Equiv.piEquivPiSubtypeProd (· ∈ S) (fun _ => Fin 2)).symm (y, z) i := by
  simp [hi]

omit [Fintype ι] in
theorem piEquivPiSubtypeProd_symm_eq_of_mem {S : Finset ι} (w : {i // i ∈ S} → Fin 2)
    (z z' : {i // i ∉ S} → Fin 2) (i : ι) (hi : i ∈ S) :
    (Equiv.piEquivPiSubtypeProd (· ∈ S) (fun _ => Fin 2)).symm (w, z) i =
      (Equiv.piEquivPiSubtypeProd (· ∈ S) (fun _ => Fin 2)).symm (w, z') i := by
  simp [hi]

theorem qubitState_sum {S : Finset ι} {J : Type*} [Fintype J] {r : (ι → Fin 2) → J}
    (hr : ∀ c c' : ι → Fin 2, (∀ i, i ∉ S → c i = c' i) → r c = r c')
    (β : J → (ι → Fin 2) → ℂ) (hβ : ∀ j c, β j c ≠ 0 → r c = j) :
    qubitState (∑ j, β j) S = ∑ j, qubitState (β j) S := by
  ext x y
  simp only [qubitState, reducedState, Matrix.sum_apply, Finset.sum_apply, star_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single j]
  · intro k _ hkj
    by_cases h1 : β j ((Equiv.piEquivPiSubtypeProd (· ∈ S) (fun _ => Fin 2)).symm (x, z)) = 0
    · rw [h1, zero_mul]
    · by_cases h2 : β k ((Equiv.piEquivPiSubtypeProd (· ∈ S) (fun _ => Fin 2)).symm (y, z)) = 0
      · rw [h2, star_zero, mul_zero]
      · exfalso
        apply hkj
        rw [← hβ k _ h2, ← hβ j _ h1]
        exact hr _ _ fun i hi => piEquivPiSubtypeProd_symm_eq_of_notMem y x z i hi
  · intro h
    exact absurd (Finset.mem_univ j) h

theorem qubitState_mul_eq_zero {S : Finset ι} {J : Type*} {r : (ι → Fin 2) → J}
    (hr : ∀ c c' : ι → Fin 2, (∀ i, i ∈ S → c i = c' i) → r c = r c')
    {β γ : (ι → Fin 2) → ℂ} {j k : J} (hjk : j ≠ k) (hβ : ∀ c, β c ≠ 0 → r c = j)
    (hγ : ∀ c, γ c ≠ 0 → r c = k) : qubitState β S * qubitState γ S = 0 := by
  ext x y
  simp only [qubitState, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun w _ => ?_
  by_cases hw : ∀ z, β ((Equiv.piEquivPiSubtypeProd (· ∈ S) (fun _ => Fin 2)).symm (w, z)) = 0
  · refine mul_eq_zero_of_left (Finset.sum_eq_zero fun z _ => ?_) _
    rw [hw z, star_zero, mul_zero]
  · push Not at hw
    obtain ⟨z, hz⟩ := hw
    have hrz := hβ _ hz
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun z' _ => ?_)
    by_cases h2 : γ ((Equiv.piEquivPiSubtypeProd (· ∈ S) (fun _ => Fin 2)).symm (w, z')) = 0
    · rw [h2, zero_mul]
    · exfalso
      apply hjk
      rw [← hrz, ← hγ _ h2]
      exact hr _ _ fun i hi => piEquivPiSubtypeProd_symm_eq_of_mem w z z' i hi

theorem operatorExtension_mul (S : Finset ι)
    (M N : Matrix ({i // i ∈ S} → Fin 2) ({i // i ∈ S} → Fin 2) ℂ) :
    operatorExtension S (M * N) = operatorExtension S M * operatorExtension S N := by
  simp only [operatorExtension_eq_ampliation, map_mul]

theorem operatorExtension_matrixRpow_sum {S : Finset ι} {J : Type*} [Fintype J]
    {rin rout : (ι → Fin 2) → J}
    (hin : ∀ c c' : ι → Fin 2, (∀ i, i ∈ S → c i = c' i) → rin c = rin c')
    (hout : ∀ c c' : ι → Fin 2, (∀ i, i ∉ S → c i = c' i) → rout c = rout c')
    (β : J → (ι → Fin 2) → ℂ) (hβ : ∀ j c, β j c ≠ 0 → rin c = j ∧ rout c = j) {a : ℝ}
    (ha : 0 < a) :
    operatorExtension S (matrixRpow (qubitState (∑ j, β j) S) a) =
      ∑ j, operatorExtension S (matrixRpow (qubitState (β j) S) a) := by
  have hsum := qubitState_sum hout β (fun j c h => (hβ j c h).2)
  have hH : (∑ j, qubitState (β j) S).IsHermitian := by
    rw [← hsum]
    exact isHermitian_qubitState _ _
  rw [hsum, matrixRpow_sum_of_mul_eq_zero (fun j => qubitState (β j) S)
    (fun j => isHermitian_qubitState _ _) hH (fun j k hjk => qubitState_mul_eq_zero hin hjk
      (fun c h => (hβ j c h).1) (fun c h => (hβ k c h).1)) ha]
  simp only [operatorExtension_eq_ampliation, map_sum]

theorem sum_mulVec_sum_eq {J : Type*} [Fintype J] {m : Type*} [Fintype m]
    (P : J → Matrix m m ℂ) (β : J → m → ℂ) (h : ∀ j k, j ≠ k → P j *ᵥ β k = 0) :
    (∑ j, P j) *ᵥ ∑ k, β k = ∑ j, P j *ᵥ β j := by
  rw [sum_mulVec_eq]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mulVec_sum, Finset.sum_eq_single j (fun k _ hkj => h j k hkj.symm)
    (fun hj => absurd (Finset.mem_univ j) hj)]

theorem star_sum_dotProduct_sum_of_support {J : Type*} [Fintype J] {r : (ι → Fin 2) → J}
    (x y : J → (ι → Fin 2) → ℂ) (hx : ∀ j c, x j c ≠ 0 → r c = j)
    (hy : ∀ j c, y j c ≠ 0 → r c = j) :
    star (∑ j, x j) ⬝ᵥ (∑ j, y j) = ∑ j, star (x j) ⬝ᵥ y j := by
  simp only [dotProduct, Finset.sum_apply, Pi.star_apply, star_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single j]
  · intro l _ hlj
    by_cases h1 : x j c = 0
    · rw [h1, star_zero, zero_mul]
    · by_cases h2 : y l c = 0
      · rw [h2, mul_zero]
      · exact absurd ((hy l c h2).symm.trans (hx j c h1)) hlj
  · intro h
    exact absurd (Finset.mem_univ j) h

theorem replicaOverlap_sum {S T : Finset ι} {J : Type*} [Fintype J] {rA rC : (ι → Fin 2) → J}
    (hAS : ∀ c c' : ι → Fin 2, (∀ i, i ∈ S → c i = c' i) → rA c = rA c')
    (hAT : ∀ c c' : ι → Fin 2, (∀ i, i ∉ T → c i = c' i) → rA c = rA c')
    (hCT : ∀ c c' : ι → Fin 2, (∀ i, i ∈ T → c i = c' i) → rC c = rC c')
    (hCS : ∀ c c' : ι → Fin 2, (∀ i, i ∉ S → c i = c' i) → rC c = rC c')
    (β : J → (ι → Fin 2) → ℂ) (hβ : ∀ j c, β j c ≠ 0 → rA c = j ∧ rC c = j)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    replicaOverlap (∑ j, β j) S T a b = ∑ j, replicaOverlap (β j) S T a b := by
  have hP : ∀ j k, j ≠ k →
      operatorExtension S (matrixRpow (qubitState (β j) S) a) *ᵥ β k = 0 := by
    intro j k hjk
    have hv : ∀ c, rA c = j → β k c = 0 := fun c hc => by
      by_contra h
      exact hjk (hc.symm.trans (hβ k c h).1)
    rw [(matrixRpow_eq_mul (posSemidef_reducedState (D := fun _ => 2) (β j) S) ha).2,
      operatorExtension_mul, ← mulVec_mulVec,
      qubitState_mulVec_eq_zero hAS (fun c h => (hβ j c h).1) hv, mulVec_zero]
  have hQ : ∀ j k, j ≠ k →
      operatorExtension T (matrixRpow (qubitState (β j) T) b) *ᵥ β k = 0 := by
    intro j k hjk
    have hv : ∀ c, rC c = j → β k c = 0 := fun c hc => by
      by_contra h
      exact hjk (hc.symm.trans (hβ k c h).2)
    rw [(matrixRpow_eq_mul (posSemidef_reducedState (D := fun _ => 2) (β j) T) hb).2,
      operatorExtension_mul, ← mulVec_mulVec,
      qubitState_mulVec_eq_zero hCT (fun c h => (hβ j c h).2) hv, mulVec_zero]
  have hx : ∀ j c, (operatorExtension S (matrixRpow (qubitState (β j) S) a) *ᵥ β j) c ≠ 0 →
      rC c = j := fun j c h =>
    operatorExtension_mulVec_support hCS _ (fun c h => (hβ j c h).2) c h
  have hy : ∀ j c, (operatorExtension T (matrixRpow (qubitState (β j) T) b) *ᵥ β j) c ≠ 0 →
      rC c = j := by
    intro j c h
    rw [(matrixRpow_eq_mul (posSemidef_reducedState (D := fun _ => 2) (β j) T) hb).1,
      operatorExtension_mul, ← mulVec_mulVec] at h
    exact qubitState_mulVec_support hCT (fun c h => (hβ j c h).2) _ c h
  rw [replicaOverlap_eq_dotProduct, operatorExtension_matrixRpow_sum hAS hCS β hβ ha,
    operatorExtension_matrixRpow_sum hCT hAT β (fun j c h => (hβ j c h).symm) hb,
    sum_mulVec_sum_eq _ _ hP, sum_mulVec_sum_eq _ _ hQ,
    star_sum_dotProduct_sum_of_support _ _ hx hy]
  simp only [replicaOverlap_eq_dotProduct]

theorem qubitState_smul (z : ℂ) (β : (ι → Fin 2) → ℂ) (S : Finset ι) :
    qubitState (z • β) S = (‖z‖ ^ 2 : ℝ) • qubitState β S := by
  have hz : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  ext x y
  simp only [qubitState, reducedState, Pi.smul_apply, smul_eq_mul, Matrix.smul_apply,
    Finset.smul_sum, Complex.real_smul]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [star_mul', ← hz]
  ring

theorem operatorExtension_matrixRpow_smul_mulVec (S : Finset ι)
    {ρ : Matrix ({i // i ∈ S} → Fin 2) ({i // i ∈ S} → Fin 2) ℂ} (hρ : ρ.PosSemidef) {t : ℝ}
    (ht : 0 ≤ t) (a : ℝ) (v : (ι → Fin 2) → ℂ) :
    operatorExtension S (matrixRpow (t • ρ) a) *ᵥ v =
      ((t ^ a : ℝ) : ℂ) • (operatorExtension S (matrixRpow ρ a) *ᵥ v) := by
  obtain ⟨μ, w, hμ, hw, rfl⟩ := exists_eigen_decomposition S hρ v
  have htρ : (t • ρ).IsHermitian := by
    rw [IsHermitian, conjTranspose_smul, star_trivial, hρ.1.eq]
  simp only [mulVec_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h1 : operatorExtension S (t • ρ) *ᵥ w k = ((t * μ k : ℝ) : ℂ) • w k := by
    rw [operatorExtension_eq_ampliation, map_smul, ← operatorExtension_eq_ampliation,
      smul_mulVec, hw k]
    ext c
    simp only [Pi.smul_apply, smul_eq_mul, Complex.real_smul]
    push_cast
    ring
  rw [operatorExtension_matrixRpow_mulVec S htρ h1,
    operatorExtension_matrixRpow_mulVec S hρ.1 (hw k),
    Real.mul_rpow ht (hμ k), smul_smul, Complex.ofReal_mul]

theorem replicaOverlap_smul (z : ℂ) (β : (ι → Fin 2) → ℂ) (S T : Finset ι) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) :
    replicaOverlap (z • β) S T a b =
      (((‖z‖ ^ 2) ^ (1 + a + b) : ℝ) : ℂ) * replicaOverlap β S T a b := by
  by_cases hz : z = 0
  · subst hz
    rw [norm_zero, zero_pow two_ne_zero, Real.zero_rpow (by linarith), Complex.ofReal_zero,
      zero_mul, zero_smul, replicaOverlap_eq_dotProduct, mulVec_zero, star_zero, zero_dotProduct]
  have ht : 0 < ‖z‖ ^ 2 := by positivity
  rw [replicaOverlap_eq_dotProduct, replicaOverlap_eq_dotProduct, qubitState_smul, qubitState_smul,
    operatorExtension_matrixRpow_smul_mulVec S (posSemidef_reducedState (D := fun _ => 2) β S)
      ht.le, operatorExtension_matrixRpow_smul_mulVec T
      (posSemidef_reducedState (D := fun _ => 2) β T) ht.le, mulVec_smul, mulVec_smul,
    star_smul, star_smul, smul_dotProduct, smul_dotProduct, dotProduct_smul, dotProduct_smul,
    Real.rpow_add ht, Real.rpow_add ht, Real.rpow_one]
  simp only [smul_eq_mul, Complex.star_def, Complex.conj_ofReal, Complex.ofReal_mul]
  have hzz' : (starRingEnd ℂ) z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [← hzz']
  ring

end B0122
