module

public import B0207.Block.Space
public import B0207.Recovery.LOneEmbedding
public import B0207.Main.Props

@[expose] public section

namespace B0207

noncomputable section

open MeasureTheory Set B0207 B0207.DiscreteHeisenberg Statements
open scoped RealInnerProductSpace

theorem abs_inner_blockPoint_horizontal_le {K : ℕ} {D : ℝ} (hD : 0 < D) {a : BlockHilbert K}
    (ha : IsNormingFunctional K D a) (x : ℝ × ℝ × ℝ) (i : Fin 2) (t : ℝ) :
    |⟪a, blockPoint K (heisenbergMul x (horizontalStep i t))⟫ - ⟪a, blockPoint K x⟫| ≤
      D * |t| := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (x := 0) (y := t)
    (f := fun t => ⟪a, blockPoint K (heisenbergMul x (horizontalStep i t))⟫)
    (fun s _ => (hasDerivAt_inner_blockPoint K a x i s).hasDerivWithinAt)
    (fun s _ => by rw [Real.norm_eq_abs]; exact ha.abs_inner_le hD _ i) convex_univ
    (mem_univ _) (mem_univ _)
  simpa using h

theorem abs_inner_blockPoint_path_le {K : ℕ} {D : ℝ} (hD : 0 < D) {a : BlockHilbert K}
    (ha : IsNormingFunctional K D a) (p : List (Fin 2 × ℝ)) (x : ℝ × ℝ × ℝ) :
    |⟪a, blockPoint K (heisenbergMul x (pathProduct p))⟫ - ⟪a, blockPoint K x⟫| ≤
      D * pathLength p := by
  induction p generalizing x with
  | nil => simp
  | cons s p ih =>
    rw [pathProduct_cons, ← heisenbergMul_assoc, pathLength_cons]
    calc _ ≤ |⟪a, blockPoint K (heisenbergMul (heisenbergMul x (horizontalStep s.1 s.2))
            (pathProduct p))⟫ - ⟪a, blockPoint K (heisenbergMul x (horizontalStep s.1 s.2))⟫| +
          |⟪a, blockPoint K (heisenbergMul x (horizontalStep s.1 s.2))⟫ -
            ⟪a, blockPoint K x⟫| := abs_sub_le _ _ _
      _ ≤ D * pathLength p + D * |s.2| :=
          add_le_add (ih _) (abs_inner_blockPoint_horizontal_le hD ha x s.1 s.2)
      _ = D * (|s.2| + pathLength p) := by ring

theorem abs_inner_blockPoint_sub_le {K : ℕ} {D : ℝ} (hD : 0 < D) {a : BlockHilbert K}
    (ha : IsNormingFunctional K D a) (x y : ℝ × ℝ × ℝ) :
    |⟪a, blockPoint K y⟫ - ⟪a, blockPoint K x⟫| ≤ D * heisenbergDist x y := by
  rw [← div_le_iff₀' hD]
  unfold heisenbergDist heisenbergNorm
  refine le_csInf (horizontalPathLengths_nonempty _) ?_
  rintro _ ⟨p, hp, rfl⟩
  rw [div_le_iff₀' hD]
  have h := abs_inner_blockPoint_path_le hD ha p x
  rwa [hp, heisenbergMul_inv_cancel_left] at h

theorem blockNorm_blockPoint_sub_le {K : ℕ} {D : ℝ} (hD : 0 < D) (x y : ℝ × ℝ × ℝ) :
    blockNorm K D (blockPoint K x - blockPoint K y) ≤ D * heisenbergDist x y := by
  refine blockNorm_le fun a ha => ?_
  rw [inner_sub_right, heisenbergDist_comm]
  exact (le_abs_self _).trans (abs_inner_blockPoint_sub_le hD ha y x)

theorem norm_blockVector_apply_sq (K : ℕ) (x : ℝ × ℝ × ℝ) (i : Fin 2) (e : Fin (K + 1)) :
    ‖blockVector K x i e‖ ^ 2 = ∫ w, horizontalDerivative i mollifier w ^ 2 := by
  simp only [blockVector, PiLp.toLp_apply]
  rw [norm_toLTwo_scaledTranslate_sq (by positivity) x
    (memLp_scaledTranslate (by positivity) x (isTestFunction_mollifier.horizontalDerivative i))]
  simp only [sq]

theorem inner_single_blockHilbert {K : ℕ} (e : Fin (K + 1)) (v : LTwo) (u : BlockHilbert K) :
    ⟪PiLp.single 2 e v, u⟫ = ⟪v, u e⟫ := by
  rw [PiLp.inner_apply, Finset.sum_eq_single e]
  · rw [PiLp.single_eq_same]
  · intro j _ hj
    rw [PiLp.single_eq_of_ne (p := 2) hj, inner_zero_left]
  · intro h
    exact absurd (Finset.mem_univ e) h

theorem isNormingFunctional_single {K : ℕ} {D : ℝ} (hD : 1 ≤ D) (e : Fin (K + 1)) (v : LTwo)
    (h : ‖v‖ ^ 2 * (1 + mollifierEnergy) ≤ 1) :
    IsNormingFunctional K D (PiLp.single 2 e v) := by
  intro y
  rw [PiLp.norm_single, Fin.sum_univ_two]
  have hb : ∀ i : Fin 2, (⟪PiLp.single 2 e v, blockVector K y i⟫ / D) ^ 2 ≤
      ‖v‖ ^ 2 * ∫ w, horizontalDerivative i mollifier w ^ 2 := by
    intro i
    rw [inner_single_blockHilbert, div_pow, ← norm_blockVector_apply_sq K y i e, ← mul_pow]
    have hD2 : 1 ≤ D ^ 2 := one_le_pow₀ hD
    calc ⟪v, blockVector K y i e⟫ ^ 2 / D ^ 2 ≤ ⟪v, blockVector K y i e⟫ ^ 2 :=
          div_le_self (sq_nonneg _) hD2
      _ = |⟪v, blockVector K y i e⟫| ^ 2 := (sq_abs _).symm
      _ ≤ (‖v‖ * ‖blockVector K y i e‖) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
  have expand : ‖v‖ ^ 2 * (1 + mollifierEnergy) = ‖v‖ ^ 2 +
      ‖v‖ ^ 2 * (∫ w, horizontalDerivative 0 mollifier w ^ 2) +
      ‖v‖ ^ 2 * ∫ w, horizontalDerivative 1 mollifier w ^ 2 := by
    simp only [mollifierEnergy, Fin.sum_univ_two]
    ring
  linarith [hb 0, hb 1]

theorem norm_blockPoint_apply_sq (K : ℕ) (x : ℝ × ℝ × ℝ) (e : Fin (K + 1)) :
    ‖blockPoint K x e‖ ^ 2 = ((2 : ℝ) ^ (e : ℕ)) ^ 2 := by
  simp only [blockPoint, PiLp.toLp_apply]
  rw [norm_smul, mul_pow, norm_toLTwo_scaledTranslate_sq (by positivity) x
    (memLp_scaledTranslate (by positivity) x isTestFunction_mollifier)]
  have h := integral_mollifier_sq
  simp only [sq] at h ⊢
  rw [h, Real.norm_eq_abs, abs_of_pos (by positivity)]
  ring

theorem inner_blockPoint_apply_eq_zero {K : ℕ} {e : Fin (K + 1)} {x y : ℝ × ℝ × ℝ}
    (h : (2 : ℝ) ^ (e : ℕ) ≤ heisenbergDist x y) :
    ⟪blockPoint K x e, blockPoint K y e⟫ = 0 := by
  set r : ℝ := 2 ^ (e : ℕ)
  have hr : 0 < r := by positivity
  simp only [blockPoint, PiLp.toLp_apply]
  rw [real_inner_smul_left, real_inner_smul_right,
    inner_toLTwo (memLp_scaledTranslate hr.ne' x isTestFunction_mollifier)
      (memLp_scaledTranslate hr.ne' y isTestFunction_mollifier)]
  have hz : ∀ z, scaledTranslate r x mollifier z * scaledTranslate r y mollifier z = 0 := by
    intro z
    have h0 := fun w (hw : 1 / 100 < homogeneousNorm w) =>
      isTestFunction_mollifier.eq_zero_of_homogeneousNorm hw
    by_cases hxz : 10 * (1 / 100) * r < heisenbergDist x z
    · rw [scaledTranslate_eq_zero hr h0 hxz, zero_mul]
    · have hyz : 10 * (1 / 100) * r < heisenbergDist y z := by
        have ht := heisenbergDist_triangle x z y
        rw [heisenbergDist_comm z y] at ht
        push Not at hxz
        linarith
      rw [scaledTranslate_eq_zero hr h0 hyz, mul_zero]
  simp [hz]

def lowerConstant : ℝ :=
  Real.sqrt (2 * (1 + mollifierEnergy))

theorem lowerConstant_pos : 0 < lowerConstant := by
  have := mollifierEnergy_nonneg
  exact Real.sqrt_pos.mpr (by positivity)

theorem lowerConstant_sq : lowerConstant ^ 2 = 2 * (1 + mollifierEnergy) := by
  have := mollifierEnergy_nonneg
  exact Real.sq_sqrt (by positivity)

theorem blockNorm_blockPoint_sub_ge {K : ℕ} {D : ℝ} (hD : 1 ≤ D) {x y : ℝ × ℝ × ℝ}
    (h1 : 1 ≤ heisenbergDist x y) (h2 : heisenbergDist x y < 2 ^ (K + 1)) :
    heisenbergDist x y ≤ lowerConstant * blockNorm K D (blockPoint K x - blockPoint K y) := by
  obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near h1 (one_lt_two (α := ℝ))
  have hnK : n < K + 1 := (pow_lt_pow_iff_right₀ (one_lt_two (α := ℝ))).mp (hn1.trans_lt h2)
  set e : Fin (K + 1) := ⟨n, hnK⟩
  set r : ℝ := 2 ^ n
  have hr : 0 < r := by positivity
  set S := lowerConstant
  have hS : 0 < S := lowerConstant_pos
  have hE := mollifierEnergy_nonneg
  set w := blockPoint K x e - blockPoint K y e
  have hw : ‖w‖ ^ 2 = 2 * r ^ 2 := by
    rw [norm_sub_sq_real, inner_blockPoint_apply_eq_zero (e := e) hn1, norm_blockPoint_apply_sq,
      norm_blockPoint_apply_sq]
    ring
  set v := (r * S)⁻¹ • w
  have hv : ‖v‖ ^ 2 = 2 / S ^ 2 := by
    rw [norm_smul, mul_pow, hw, Real.norm_eq_abs, abs_of_pos (by positivity)]
    field_simp
  have ha : IsNormingFunctional K D (PiLp.single 2 e v) := by
    refine isNormingFunctional_single hD e v ?_
    rw [hv, lowerConstant_sq]
    field_simp
    rfl
  have hin := inner_le_blockNorm ha (blockPoint K x - blockPoint K y)
  rw [inner_single_blockHilbert, PiLp.sub_apply, real_inner_smul_left,
    real_inner_self_eq_norm_sq, hw] at hin
  have hval : (r * S)⁻¹ * (2 * r ^ 2) = 2 * r / S := by
    field_simp
  rw [hval, div_le_iff₀ hS] at hin
  have : heisenbergDist x y < 2 * r := by
    rw [pow_succ] at hn2
    linarith
  nlinarith

def blockSubspace (Nk : ℕ → ℕ) (Dk : ℕ → ℝ) (k : ℕ) :
    Submodule ℝ (BlockSpace (Nk k) (Dk k)) :=
  Submodule.span ℝ ((fun g => toBlockSpace (Nk k) (Dk k)
    (blockPoint (Nk k) g - blockPoint (Nk k) 0)) '' (discreteBox (Nk k) : Set (ℝ × ℝ × ℝ)))

def blockSequence (Nk : ℕ → ℕ) (Dk : ℕ → ℝ) : FinDimBlocks where
  E k := blockSubspace Nk Dk k
  normedAddCommGroup _ := inferInstance
  normedSpace _ := inferInstance
  finiteDimensional _ := FiniteDimensional.span_of_finite ℝ ((Finset.finite_toSet _).image _)

theorem heisenbergDist_ofDiscrete_le_two_mul {N : ℕ} {g h : DiscreteHeisenberg}
    (hg : g ∈ wordBall N) (hh : h ∈ wordBall N) :
    heisenbergDist (ofDiscrete g) (ofDiscrete h) ≤ 2 * N := by
  have t := heisenbergDist_triangle (ofDiscrete g) 0 (ofDiscrete h)
  have a1 := heisenbergDist_le_wordDist 1 g
  have a2 := heisenbergDist_le_wordDist 1 h
  rw [ofDiscrete_one] at a1 a2
  rw [heisenbergDist_comm _ 0] at t
  have b1 : (wordDist 1 g : ℝ) ≤ N := by exact_mod_cast hg
  have b2 : (wordDist 1 h : ℝ) ≤ N := by exact_mod_cast hh
  linarith

theorem ballEmbedsWith_blockSequence (Nk : ℕ → ℕ) (Dk : ℕ → ℝ) (hD : ∀ k, 1 ≤ Dk k)
    (k N : ℕ) (hN : N ≤ Nk k) :
    BallEmbedsWith (lp (blockSequence Nk Dk).E 2) N (12 * lowerConstant * Dk k) := by
  classical
  set B := discreteBox (Nk k)
  let P : ℝ × ℝ × ℝ → BlockSpace (Nk k) (Dk k) := fun g =>
    toBlockSpace (Nk k) (Dk k) (blockPoint (Nk k) g - blockPoint (Nk k) 0)
  have hmem : ∀ g ∈ B, P g ∈ blockSubspace Nk Dk k := fun g hg =>
    Submodule.subset_span ⟨g, hg, rfl⟩
  let X : ℝ × ℝ × ℝ → (blockSequence Nk Dk).E k := fun g =>
    if hg : g ∈ B then ⟨P g, hmem g hg⟩ else 0
  let f : DiscreteHeisenberg → lp (blockSequence Nk Dk).E 2 := fun g =>
    lp.single 2 k (X (ofDiscrete g))
  have hX : ∀ g ∈ B, Subtype.val (X g) = P g := by
    intro g hg
    simp only [X, hg, ↓reduceDIte]
  have hball : ∀ g ∈ wordBall N, ofDiscrete g ∈ B := fun g hg =>
    ofDiscrete_mem_discreteBox (le_trans (Set.mem_ofPred.mp hg) hN)
  have hnorm : ∀ g ∈ wordBall N, ∀ h ∈ wordBall N, ‖f g - f h‖ =
      blockNorm (Nk k) (Dk k) (blockPoint (Nk k) (ofDiscrete g) -
        blockPoint (Nk k) (ofDiscrete h)) := by
    intro g hg h hh
    show ‖lp.single 2 k (X (ofDiscrete g)) - lp.single 2 k (X (ofDiscrete h))‖ = _
    rw [← lp.single_sub, lp.norm_single (by norm_num)]
    have hsub : P (ofDiscrete g) - P (ofDiscrete h) = toBlockSpace (Nk k) (Dk k)
        (blockPoint (Nk k) (ofDiscrete g) - blockPoint (Nk k) (ofDiscrete h)) := by
      simp only [P]
      rw [← map_sub, sub_sub_sub_cancel_right]
    show blockNorm (Nk k) (Dk k)
      (Subtype.val (X (ofDiscrete g)) - Subtype.val (X (ofDiscrete h))) = _
    rw [hX _ (hball g hg), hX _ (hball h hh)]
    exact congrArg (blockNorm (Nk k) (Dk k)) hsub
  have hS := lowerConstant_pos
  refine ⟨f, (12 * lowerConstant)⁻¹, by positivity, fun g hg h hh => ?_⟩
  simp only
  rw [hnorm g hg h hh]
  have hw := wordDist_le_heisenbergDist g h
  have hw' := heisenbergDist_le_wordDist g h
  have hD0 : 0 < Dk k := lt_of_lt_of_le one_pos (hD k)
  have hup := blockNorm_blockPoint_sub_le (K := Nk k) hD0 (ofDiscrete g) (ofDiscrete h)
  constructor
  · rcases eq_or_ne g h with rfl | hne
    · rw [heisenbergDist_self] at hw
      have h0 : (wordDist g g : ℝ) = 0 := le_antisymm (by linarith) (Nat.cast_nonneg _)
      rw [h0, mul_zero]
      exact blockNorm_nonneg _ _ _
    · have h1 := one_le_heisenbergDist_ofDiscrete hne
      have h2 : heisenbergDist (ofDiscrete g) (ofDiscrete h) < 2 ^ (Nk k + 1) := by
        have hlt : (Nk k : ℝ) < 2 ^ Nk k := by exact_mod_cast Nat.lt_two_pow_self
        have hN' : (N : ℝ) ≤ Nk k := by exact_mod_cast hN
        have := heisenbergDist_ofDiscrete_le_two_mul hg hh
        rw [pow_succ]
        linarith
      have hlow := blockNorm_blockPoint_sub_ge (hD k) h1 h2
      rw [inv_mul_le_iff₀ (by positivity)]
      nlinarith
  · have hdn := heisenbergDist_nonneg (ofDiscrete g) (ofDiscrete h)
    calc _ ≤ Dk k * heisenbergDist (ofDiscrete g) (ofDiscrete h) := hup
      _ ≤ Dk k * wordDist g h := mul_le_mul_of_nonneg_left hw' hD0.le
      _ = 12 * lowerConstant * Dk k * (12 * lowerConstant)⁻¹ * wordDist g h := by
          field_simp

end

end B0207
