module

public import B0122.States.CubeRootState
public import B0122.States.Relabel

@[expose] public section

namespace B0122

open B0077 hiding ampliation
open Matrix

def markerBlock (i : Fin 6) : Bool := decide ((i : ℕ) < 2)

def siteQubit (k : Fin 4) : Fin 6 := ⟨k + 2, by have := k.isLt; omega⟩

def siteEquiv : Fin 4 ≃ {i : Fin 6 // markerBlock i = false} where
  toFun k := ⟨siteQubit k, decide_eq_false (show ¬ ((k : ℕ) + 2 < 2) by omega)⟩
  invFun i := ⟨(i.1 : ℕ) - 2, by have := i.1.isLt; omega⟩
  left_inv k := Fin.ext (show (k : ℕ) + 2 - 2 = k by omega)
  right_inv i := by
    have h2 : ¬ ((i.1 : ℕ) < 2) := of_decide_eq_false i.2
    exact Subtype.ext (Fin.ext (show (i.1 : ℕ) - 2 + 2 = i.1 by omega))

def markerFactor (ψ : (Fin 4 → Fin 2) → ℂ) : ∀ x : Bool, ({i // markerBlock i = x} → Fin 2) → ℂ
  | true => basisVector fun _ => 1
  | false => ψ ∘ (configurationEquiv siteEquiv).symm

noncomputable def markerBranch (s : ℝ) (ψ : (Fin 4 → Fin 2) → ℂ) :
    Fin 2 → (Fin 6 → Fin 2) → ℂ :=
  ![((Real.sqrt (1 - s) : ℝ) : ℂ) • basisVector 0,
    ((Real.sqrt s : ℝ) : ℂ) • blockProduct markerBlock (markerFactor ψ)]

noncomputable def markedVector (s : ℝ) (ψ : (Fin 4 → Fin 2) → ℂ) : (Fin 6 → Fin 2) → ℂ :=
  ∑ j, markerBranch s ψ j

theorem blockProduct_markerFactor_apply (ψ : (Fin 4 → Fin 2) → ℂ) (c : Fin 6 → Fin 2) :
    blockProduct markerBlock (markerFactor ψ) c =
      (if c 0 = 1 ∧ c 1 = 1 then 1 else 0) * ψ (fun k => c (siteQubit k)) := by
  simp only [blockProduct, Fintype.prod_bool]
  congr 1
  · simp only [markerFactor, basisVector]
    by_cases h : c 0 = 1 ∧ c 1 = 1
    · rw [ite_eq_left h, ite_eq_left]
      funext j
      obtain ⟨i, hi⟩ := j
      have hi' : (i : ℕ) < 2 := by simpa [markerBlock] using hi
      rcases (by omega : (i : ℕ) = 0 ∨ (i : ℕ) = 1) with h0 | h0
      · have hi0 : i = 0 := Fin.ext h0
        subst hi0
        exact h.1
      · have hi1 : i = 1 := Fin.ext h0
        subst hi1
        exact h.2
    · rw [ite_eq_right h, ite_eq_right]
      intro hc
      apply h
      exact ⟨congrFun hc ⟨0, by decide⟩, congrFun hc ⟨1, by decide⟩⟩

theorem markerBranch_support (s : ℝ) (ψ : (Fin 4 → Fin 2) → ℂ) (j : Fin 2) (c : Fin 6 → Fin 2)
    (h : markerBranch s ψ j c ≠ 0) : c 0 = j ∧ c 1 = j := by
  fin_cases j
  · have h0 : basisVector (0 : Fin 6 → Fin 2) c ≠ 0 := by
      intro h'
      apply h
      simp [markerBranch, h']
    have hc : c = 0 := by
      by_contra hne
      exact h0 (by simp [basisVector, hne])
    simp [hc]
  · have h1 : blockProduct markerBlock (markerFactor ψ) c ≠ 0 := by
      intro h'
      apply h
      simp [markerBranch, h']
    rw [blockProduct_markerFactor_apply] at h1
    by_cases hc : c 0 = 1 ∧ c 1 = 1
    · simpa using hc
    · rw [ite_eq_right hc, zero_mul] at h1
      exact absurd rfl h1

theorem norm_sq_sqrt_ofReal {x : ℝ} (hx : 0 ≤ x) : ‖((Real.sqrt x : ℝ) : ℂ)‖ ^ 2 = x := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg x),
    Real.sq_sqrt hx]

theorem replicaOverlap_markedVector {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (ψ : (Fin 4 → Fin 2) → ℂ) {S T : Finset (Fin 6)} (hS0 : 0 ∈ S) (hS1 : 1 ∉ S) (hT0 : 0 ∉ T)
    (hT1 : 1 ∈ T) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    replicaOverlap (markedVector s ψ) S T a b =
      (((1 - s) ^ (1 + a + b) : ℝ) : ℂ) + ((s ^ (1 + a + b) : ℝ) : ℂ) *
        replicaOverlap ψ (regionPreimage siteEquiv (blockSet markerBlock S false))
          (regionPreimage siteEquiv (blockSet markerBlock T false)) a b := by
  rw [markedVector, replicaOverlap_sum (rA := fun c => c 0) (rC := fun c => c 1)
    (fun c c' h => h 0 hS0) (fun c c' h => h 0 hT0) (fun c c' h => h 1 hT1)
    (fun c c' h => h 1 hS1) (markerBranch s ψ) (markerBranch_support s ψ) ha hb, Fin.sum_univ_two]
  have e0 : markerBranch s ψ 0 = ((Real.sqrt (1 - s) : ℝ) : ℂ) • basisVector 0 := rfl
  have e1 : markerBranch s ψ 1 =
      ((Real.sqrt s : ℝ) : ℂ) • blockProduct markerBlock (markerFactor ψ) := rfl
  rw [e0, e1, replicaOverlap_smul _ _ _ _ ha hb, replicaOverlap_smul _ _ _ _ ha hb,
    norm_sq_sqrt_ofReal (x := 1 - s) (by linarith), norm_sq_sqrt_ofReal hs0,
    replicaOverlap_basisVector,
    mul_one, replicaOverlap_blockProduct, Fintype.prod_bool]
  simp only [markerFactor, replicaOverlap_basisVector, one_mul]
  congr 2
  rw [← replicaOverlap_comp siteEquiv]
  congr 1

theorem regionPreimage_marker_zeroTwoThree :
    regionPreimage siteEquiv (blockSet markerBlock ({0, 2, 3} : Finset (Fin 6)) false) =
      qubitsZeroOne := by
  ext k
  rw [mem_regionPreimage, Finset.mem_subtype]
  fin_cases k <;> simp [siteEquiv, siteQubit, qubitsZeroOne]

theorem regionPreimage_marker_oneThreeFour :
    regionPreimage siteEquiv (blockSet markerBlock ({1, 3, 4} : Finset (Fin 6)) false) =
      qubitsOneTwo := by
  ext k
  rw [mem_regionPreimage, Finset.mem_subtype]
  fin_cases k <;> simp [siteEquiv, siteQubit, qubitsOneTwo]

theorem regionPreimage_marker_zeroTwoThreeFive :
    regionPreimage siteEquiv (blockSet markerBlock ({0, 2, 3, 5} : Finset (Fin 6)) false) =
      qubitsZeroOneThree := by
  ext k
  rw [mem_regionPreimage, Finset.mem_subtype]
  fin_cases k <;> simp [siteEquiv, siteQubit, qubitsZeroOneThree]

theorem primitiveCubeRoot_sq_add_add_one :
    primitiveCubeRoot ^ 2 + primitiveCubeRoot + 1 = 0 := by
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  apply Complex.ext <;> simp [primitiveCubeRoot, sq] <;> nlinarith [h3]

theorem star_primitiveCubeRoot : star primitiveCubeRoot = primitiveCubeRoot ^ 2 := by
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  apply Complex.ext <;> simp [primitiveCubeRoot, sq] <;> nlinarith [h3]

noncomputable def cubeRootNormalization : ℂ := ((Real.sqrt 6)⁻¹ : ℝ)

theorem cubeRootNormalization_sq : cubeRootNormalization ^ 2 = 1 / 6 := by
  have h : ((Real.sqrt 6)⁻¹ : ℝ) ^ 2 = 1 / 6 := by
    rw [inv_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  rw [cubeRootNormalization, ← Complex.ofReal_pow, h]
  norm_num

theorem star_cubeRootNormalization : star cubeRootNormalization = cubeRootNormalization :=
  star_ofReal_eq _

noncomputable def signedCubeRoot (σ : Bool) : ℂ :=
  if σ then primitiveCubeRoot else star primitiveCubeRoot

theorem signedCubeRoot_sq_add_add_one (σ : Bool) :
    signedCubeRoot σ ^ 2 + signedCubeRoot σ + 1 = 0 := by
  cases σ
  · have h := congrArg star primitiveCubeRoot_sq_add_add_one
    simpa [signedCubeRoot, star_add, star_pow] using h
  · simp only [signedCubeRoot, ↓reduceIte]
    exact primitiveCubeRoot_sq_add_add_one

theorem star_signedCubeRoot (σ : Bool) : star (signedCubeRoot σ) = signedCubeRoot σ ^ 2 := by
  obtain ⟨-, -, h4, -⟩ := cube_root_powers primitiveCubeRoot_sq_add_add_one
  cases σ
  · simp only [signedCubeRoot, Bool.false_eq_true, ↓reduceIte]
    rw [star_star, star_primitiveCubeRoot]
    linear_combination -h4
  · simp only [signedCubeRoot, ↓reduceIte]
    exact star_primitiveCubeRoot

theorem replicaOverlap_signedCubeRoot (σ : Bool) (a b : ℝ) :
    replicaOverlap (cubeRootVector (signedCubeRoot σ) cubeRootNormalization) qubitsZeroOne
        qubitsOneTwo a b =
      if σ then cubeRootOverlap a b else (starRingEnd ℂ) (cubeRootOverlap a b) := by
  rw [replicaOverlap_cubeRootVector (signedCubeRoot_sq_add_add_one σ) (star_signedCubeRoot σ)
    cubeRootNormalization_sq star_cubeRootNormalization]
  cases σ
  · simp [signedCubeRoot, cubeRootOverlap, map_add, map_mul, Complex.conj_ofReal]
  · simp [signedCubeRoot, cubeRootOverlap]

theorem replicaOverlap_signedCubeRoot_zeroOneThree (σ : Bool) (a b : ℝ) :
    replicaOverlap (cubeRootVector (signedCubeRoot σ) cubeRootNormalization)
        qubitsZeroOneThree qubitsOneTwo a b =
      (((1 / 2 : ℝ) ^ a * (((1 / 2 : ℝ) ^ b + (1 / 6 : ℝ) ^ b) / 2) : ℝ) : ℂ) :=
  replicaOverlap_cubeRootVector_zeroOneThree (signedCubeRoot_sq_add_add_one σ)
    (star_signedCubeRoot σ) cubeRootNormalization_sq star_cubeRootNormalization a b

noncomputable def markedCubeRootVector (s : ℝ) (σ : Bool) : (Fin 6 → Fin 2) → ℂ :=
  markedVector s (cubeRootVector (signedCubeRoot σ) cubeRootNormalization)

theorem replicaOverlap_markedCubeRootVector {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (σ : Bool)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    replicaOverlap (markedCubeRootVector s σ) {0, 2, 3} {1, 3, 4} a b =
      markedOverlap a b s σ := by
  rw [markedCubeRootVector, replicaOverlap_markedVector (S := {0, 2, 3}) (T := {1, 3, 4}) hs0 hs1
    _ (by decide) (by decide) (by decide) (by decide) ha hb, regionPreimage_marker_zeroTwoThree,
    regionPreimage_marker_oneThreeFour, replicaOverlap_signedCubeRoot, markedOverlap]

theorem replicaOverlap_markedCubeRootVector_zeroTwoThreeFive {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (σ : Bool) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    replicaOverlap (markedCubeRootVector s σ) {0, 2, 3, 5} {1, 3, 4} a b =
      (((1 - s) ^ (1 + a + b) + s ^ (1 + a + b) *
        ((1 / 2 : ℝ) ^ a * (((1 / 2 : ℝ) ^ b + (1 / 6 : ℝ) ^ b) / 2)) : ℝ) : ℂ) := by
  rw [markedCubeRootVector, replicaOverlap_markedVector (S := {0, 2, 3, 5}) (T := {1, 3, 4}) hs0
    hs1 _ (by decide) (by decide) (by decide) (by decide) ha hb,
    regionPreimage_marker_zeroTwoThreeFive, regionPreimage_marker_oneThreeFour,
    replicaOverlap_signedCubeRoot_zeroOneThree]
  simp only [Complex.ofReal_add, Complex.ofReal_mul]

theorem markedCubeRootVector_zeroTwoThreeFive_pos {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 < (1 - s) ^ (1 + a + b) + s ^ (1 + a + b) *
      ((1 / 2 : ℝ) ^ a * (((1 / 2 : ℝ) ^ b + (1 / 6 : ℝ) ^ b) / 2)) := by
  have hq : 0 < (1 / 2 : ℝ) ^ a * (((1 / 2 : ℝ) ^ b + (1 / 6 : ℝ) ^ b) / 2) := by positivity
  have h2 : 0 ≤ (1 - s) ^ (1 + a + b) := Real.rpow_nonneg (by linarith) _
  rcases eq_or_lt_of_le hs0 with h | h
  · subst h
    simp only [sub_zero, Real.one_rpow, Real.zero_rpow (by linarith : (1 + a + b) ≠ 0),
      zero_mul, add_zero]
    exact one_pos
  · have h1 : 0 < s ^ (1 + a + b) := Real.rpow_pos_of_pos h _
    have := mul_pos h1 hq
    linarith

end B0122
