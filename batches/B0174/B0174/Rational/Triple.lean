module

public import B0174.Rational.Basis
public import B0174.Graded.Main
public import B0174.Linear.Padding

@[expose] public section

namespace B0174

open Matrix Module B0038 Statements Polynomial

noncomputable section

variable {p : ℕ} [Fact p.Prime] {s h N : ℕ}

section Blocks

variable (K : Type*) [Field K]

theorem ratBlocks_zero : ratBlocks K p s h 0 = 1 := rfl

theorem ratBlocks_one : ratBlocks K p s h 1 =
    Matrix.of fun a b => if a.1 = b.1 then ratRep K (elemA p) a.2 b.2 else 0 := rfl

theorem ratBlocks_two : ratBlocks K p s h 2 =
    Matrix.of fun a b => if a.1 = b.1 then ratRep K (cycB p) a.2 b.2 else 0 := rfl

theorem ratBlocks_three : ratBlocks K p s h 3 =
    Matrix.of fun a b => if a.1 = b.1 then
      ratRep K (elementarySL 0 1 ((((a.1 : ℕ) + 1 : ℕ) : ZMod p))) a.2 b.2 else 0 := rfl

theorem ratBlocks_four : ratBlocks K p s h 4 =
    Matrix.of fun a b => if a.2 = b.2 then cauchyMat K h s a.1 b.1 else 0 := rfl

def blockIndexDiagonal (p : ℕ) [Fact p.Prime] (s : ℕ) :
    Matrix (Fin s × Fin (planeDim p)) (Fin s × Fin (planeDim p)) K :=
  Matrix.diagonal fun a => (((a.1 : ℕ) + 1 : ℕ) : K)

theorem diagonal_comm_of_blockDiagonal (d : Fin s → K)
    (B : Matrix (Fin s × Fin (planeDim p)) (Fin s × Fin (planeDim p)) K)
    (hB : ∀ a b, a.1 ≠ b.1 → B a b = 0) :
    Matrix.diagonal (fun a => d a.1) * B = B * Matrix.diagonal (fun a => d a.1) := by
  ext a b
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases hab : a.1 = b.1
  · rw [hab, mul_comm]
  · rw [hB a b hab, mul_zero, zero_mul]

theorem blockIndexDiagonal_comm (i : Fin 5) (hi : i ≠ 4) :
    blockIndexDiagonal K p s * ratBlocks K p s h i =
      ratBlocks K p s h i * blockIndexDiagonal K p s := by
  have hb : ∀ M : Fin s × Fin (planeDim p) → Fin s × Fin (planeDim p) → K,
      blockIndexDiagonal K p s * Matrix.of (fun a b => if a.1 = b.1 then M a b else 0) =
        Matrix.of (fun a b => if a.1 = b.1 then M a b else 0) * blockIndexDiagonal K p s := by
    intro M
    refine diagonal_comm_of_blockDiagonal K (fun i => (((i : ℕ) + 1 : ℕ) : K)) _ ?_
    intro a b hab
    simp [hab]
  have e0 : blockIndexDiagonal K p s * ratBlocks K p s h 0 =
      ratBlocks K p s h 0 * blockIndexDiagonal K p s := by
    rw [ratBlocks_zero, Matrix.mul_one, Matrix.one_mul]
  have e1 : blockIndexDiagonal K p s * ratBlocks K p s h 1 =
      ratBlocks K p s h 1 * blockIndexDiagonal K p s := hb _
  have e2 : blockIndexDiagonal K p s * ratBlocks K p s h 2 =
      ratBlocks K p s h 2 * blockIndexDiagonal K p s := hb _
  have e3 : blockIndexDiagonal K p s * ratBlocks K p s h 3 =
      ratBlocks K p s h 3 * blockIndexDiagonal K p s := hb _
  fin_cases i
  exacts [e0, e1, e2, e3, absurd rfl hi]

def crossMat (K : Type*) [Field K] (p : ℕ) [Fact p.Prime] (s h : ℕ) :
    Matrix (Fin s × Fin (planeDim p)) (Fin s × Fin (planeDim p)) K :=
  Matrix.of fun a b => if a.2 = b.2 ∧ ¬ ((a.1 : ℕ) < h ↔ (b.1 : ℕ) < h) then 1 else 0

theorem blockIndexDiagonal_commutator [CharZero K] :
    blockIndexDiagonal K p s * ratBlocks K p s h 4 -
        ratBlocks K p s h 4 * blockIndexDiagonal K p s =
      crossMat K p s h := by
  ext a b
  rw [Matrix.sub_apply, blockIndexDiagonal, Matrix.diagonal_mul, Matrix.mul_diagonal,
    ratBlocks_four]
  simp only [Matrix.of_apply, cauchyMat, crossMat]
  by_cases h2 : a.2 = b.2
  · by_cases hc : ((a.1 : ℕ) < h ↔ (b.1 : ℕ) < h)
    · simp [h2, hc]
    · have hne : ((a.1 : ℕ) : K) - ((b.1 : ℕ) : K) ≠ 0 := by
        intro e
        rw [sub_eq_zero, Nat.cast_inj] at e
        exact hc (by rw [e])
      simp only [h2, hc, ↓reduceIte, true_and, not_false_eq_true]
      push_cast
      field_simp
      ring
  · simp [h2]

end Blocks

section Cross

variable (K : Type*) [Field K]

def crossInclusion (p : ℕ) [Fact p.Prime] (s h : ℕ) :
    (Bool × Fin (planeDim p) → K) →ₗ[K] (Fin s × Fin (planeDim p) → K) where
  toFun u a := if (a.1 : ℕ) = 0 then u (true, a.2) else if (a.1 : ℕ) = h then u (false, a.2) else 0
  map_add' u v := by
    funext a
    simp only [Pi.add_apply]
    split_ifs <;> simp
  map_smul' c u := by
    funext a
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> simp

def crossFactor (p : ℕ) [Fact p.Prime] (s h : ℕ) :
    Matrix (Fin s × Fin (planeDim p)) (Bool × Fin (planeDim p)) K :=
  Matrix.of fun a c => if a.2 = c.2 ∧ c.1 ≠ decide ((a.1 : ℕ) < h) then 1 else 0

def crossSelect (p : ℕ) [Fact p.Prime] (s h : ℕ) :
    Matrix (Bool × Fin (planeDim p)) (Fin s × Fin (planeDim p)) K :=
  Matrix.of fun c b => if c.2 = b.2 ∧ c.1 = decide ((b.1 : ℕ) < h) then 1 else 0

theorem crossMat_eq_mul : crossMat K p s h = crossFactor K p s h * crossSelect K p s h := by
  ext a b
  rw [Matrix.mul_apply, Finset.sum_eq_single (decide ((b.1 : ℕ) < h), b.2)]
  · by_cases h2 : a.2 = b.2 <;> by_cases ha : (a.1 : ℕ) < h <;>
      by_cases hb : (b.1 : ℕ) < h <;> simp [crossMat, crossFactor, crossSelect, h2, ha, hb]
  · intro c _ hc
    simp only [crossSelect, Matrix.of_apply]
    rw [ite_eq_right, mul_zero]
    rintro ⟨e1, e2⟩
    exact hc (Prod.ext e2 e1)
  · intro hc
    exact absurd (Finset.mem_univ _) hc

theorem crossMat_mulVec_inclusion (h1 : 1 ≤ h) (hs : s = 2 * h) (u : Bool × Fin (planeDim p) → K)
    (a : Fin (planeDim p)) :
    (crossMat K p s h *ᵥ crossInclusion K p s h u) (⟨0, by omega⟩, a) = u (false, a) ∧
      (crossMat K p s h *ᵥ crossInclusion K p s h u) (⟨h, by omega⟩, a) = u (true, a) := by
  constructor
  · rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (⟨h, by omega⟩, a)]
    · simp [crossMat, crossInclusion, show h ≠ 0 by omega, show 0 < h by omega]
    · intro b _ hb
      simp only [crossMat, crossInclusion, Matrix.of_apply, LinearMap.coe_mk, AddHom.coe_mk]
      by_cases h2 : a = b.2
      · by_cases hb0 : (b.1 : ℕ) = 0
        · simp [hb0, show 0 < h by omega]
        · by_cases hbh : (b.1 : ℕ) = h
          · exact absurd (Prod.ext (Fin.ext hbh) h2.symm) hb
          · simp [hb0, hbh]
      · simp [h2]
    · intro hb
      exact absurd (Finset.mem_univ _) hb
  · rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (⟨0, by omega⟩, a)]
    · simp [crossMat, crossInclusion, show 0 < h by omega]
    · intro b _ hb
      simp only [crossMat, crossInclusion, Matrix.of_apply, LinearMap.coe_mk, AddHom.coe_mk]
      by_cases h2 : a = b.2
      · by_cases hb0 : (b.1 : ℕ) = 0
        · exact absurd (Prod.ext (Fin.ext hb0) h2.symm) hb
        · by_cases hbh : (b.1 : ℕ) = h
          · simp [hbh]
          · simp [hb0, hbh]
      · simp [h2]
    · intro hb
      exact absurd (Finset.mem_univ _) hb

theorem rank_crossMat (h1 : 1 ≤ h) (hs : s = 2 * h) :
    (crossMat K p s h).rank = 2 * planeDim p := by
  have hcard : Fintype.card (Bool × Fin (planeDim p)) = 2 * planeDim p := by simp
  apply le_antisymm
  · rw [crossMat_eq_mul, ← hcard]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_card_width _)
  · have hinj : Function.Injective (toLin' (crossMat K p s h) ∘ₗ crossInclusion K p s h) := by
      rw [← LinearMap.ker_eq_bot, eq_bot_iff]
      intro u hu
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Matrix.toLin'_apply] at hu
      rw [Submodule.mem_bot]
      funext c
      obtain ⟨b, a⟩ := c
      have h0 := crossMat_mulVec_inclusion K h1 hs u a
      rw [hu] at h0
      cases b
      · exact h0.1.symm
      · exact h0.2.symm
    have h2 := LinearMap.finrank_range_of_inj hinj
    rw [Module.finrank_fintype_fun_eq_card, hcard] at h2
    have h3 := rk_comp_le_left (crossInclusion K p s h) (toLin' (crossMat K p s h))
    unfold rk at h3
    rw [h2] at h3
    exact h3

end Cross

section Graded

variable (K : Type*) [Field K]

def gradedIndex (p : ℕ) [Fact p.Prime] (s N : ℕ) (hN : 11 * (s * planeDim p) = N) :
    Fin N ≃ Monomial × (Fin s × Fin (planeDim p)) :=
  (Fintype.equivFinOfCardEq (by rw [Fintype.card_prod, card_monomial, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin, hN])).symm

variable {K}

def gradedCoord (K : Type*) [Field K] (e : Fin N ≃ Monomial × (Fin s × Fin (planeDim p))) :
    (Fin N → K) ≃ₗ[K] (Monomial → Fin s × Fin (planeDim p) → K) :=
  (LinearEquiv.funCongrLeft K K e.symm).trans
    (LinearEquiv.curry K K Monomial (Fin s × Fin (planeDim p)))

theorem gradedCoord_apply (e : Fin N ≃ Monomial × (Fin s × Fin (planeDim p))) (v : Fin N → K)
    (t : Monomial) (a : Fin s × Fin (planeDim p)) : gradedCoord K e v t a = v (e.symm (t, a)) :=
  rfl

theorem gradedCoord_symm_apply (e : Fin N ≃ Monomial × (Fin s × Fin (planeDim p)))
    (w : Monomial → Fin s × Fin (planeDim p) → K) (i : Fin N) :
    (gradedCoord K e).symm w i = w (e i).1 (e i).2 :=
  rfl

def gradedMatrix (K : Type*) [Field K] (e : Fin N ≃ Monomial × (Fin s × Fin (planeDim p))) :
    Module.End K (Monomial → Fin s × Fin (planeDim p) → K) ≃ₐ[K] Matrix (Fin N) (Fin N) K :=
  ((gradedCoord K e).symm.conjAlgEquiv K).trans LinearMap.toMatrixAlgEquiv'

theorem toLin'_gradedMatrix (e : Fin N ≃ Monomial × (Fin s × Fin (planeDim p)))
    (F : Module.End K (Monomial → Fin s × Fin (planeDim p) → K)) :
    toLin' (gradedMatrix K e F) =
      (gradedCoord K e).symm.toLinearMap ∘ₗ F ∘ₗ (gradedCoord K e).toLinearMap := by
  show toLin' (LinearMap.toMatrix' ((gradedCoord K e).symm.conjAlgEquiv K F)) = _
  rw [Matrix.toLin'_toMatrix']
  rfl

theorem gradedMatrix_apply (e : Fin N ≃ Monomial × (Fin s × Fin (planeDim p)))
    (F : Module.End K (Monomial → Fin s × Fin (planeDim p) → K)) (i j : Fin N) :
    gradedMatrix K e F i j = F (gradedCoord K e (Pi.single j 1)) (e i).1 (e i).2 :=
  rfl

theorem rank_gradedMatrix (e : Fin N ≃ Monomial × (Fin s × Fin (planeDim p)))
    (F : Module.End K (Monomial → Fin s × Fin (planeDim p) → K)) :
    (gradedMatrix K e F).rank = rk F := by
  have h : (gradedMatrix K e F).rank = rk (toLin' (gradedMatrix K e F)) := rfl
  rw [h, toLin'_gradedMatrix]
  exact rk_comp_comp_eq _ (gradedCoord K e).symm.injective _ (gradedCoord K e).surjective F

theorem gradedMatrix_map [CharZero K] (e : Fin N ≃ Monomial × (Fin s × Fin (planeDim p)))
    (F : Module.End ℚ (Monomial → Fin s × Fin (planeDim p) → ℚ))
    (G : Module.End K (Monomial → Fin s × Fin (planeDim p) → K))
    (hFG : ∀ w, G (fun t a => algebraMap ℚ K (w t a)) = fun t a => algebraMap ℚ K (F w t a)) :
    (gradedMatrix ℚ e F).map (algebraMap ℚ K) = gradedMatrix K e G := by
  ext i j
  rw [Matrix.map_apply, gradedMatrix_apply, gradedMatrix_apply]
  have hs : gradedCoord K e (Pi.single j 1) =
      fun t a => algebraMap ℚ K (gradedCoord ℚ e (Pi.single j 1) t a) := by
    funext t a
    rw [gradedCoord_apply, gradedCoord_apply]
    by_cases hj : e.symm (t, a) = j
    · simp [hj]
    · simp [hj]
  rw [hs, hFG]

theorem toLin'_map_apply [CharZero K] {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℚ)
    (v : ι → ℚ) :
    toLin' (M.map (algebraMap ℚ K)) (fun a => algebraMap ℚ K (v a)) =
      fun a => algebraMap ℚ K (toLin' M v a) := by
  funext a
  rw [Matrix.toLin'_apply, Matrix.toLin'_apply, RingHom.map_mulVec]
  rfl

theorem diagMap_natural [CharZero K] {ι : Type*} (A : Module.End ℚ (ι → ℚ))
    (A' : Module.End K (ι → K))
    (hA : ∀ v, A' (fun a => algebraMap ℚ K (v a)) = fun a => algebraMap ℚ K (A v a))
    (w : Monomial → ι → ℚ) :
    diagMap A' (fun t a => algebraMap ℚ K (w t a)) =
      fun t a => algebraMap ℚ K (diagMap A w t a) := by
  funext t a
  simp only [diagMap_apply, hA]

theorem shiftX_natural [CharZero K] {ι : Type*} (B : Fin 5 → Module.End ℚ (ι → ℚ))
    (B' : Fin 5 → Module.End K (ι → K))
    (hB : ∀ i v, B' i (fun a => algebraMap ℚ K (v a)) = fun a => algebraMap ℚ K (B i v a))
    (w : Monomial → ι → ℚ) :
    shiftX B' (fun t a => algebraMap ℚ K (w t a)) =
      fun t a => algebraMap ℚ K (shiftX B w t a) := by
  funext t a
  cases t <;> simp only [shiftX_apply, shiftXFun, hB, Pi.add_apply, map_add, Pi.zero_apply,
    map_zero]

theorem shiftY_natural [CharZero K] {ι : Type*} (B : Fin 5 → Module.End ℚ (ι → ℚ))
    (B' : Fin 5 → Module.End K (ι → K))
    (hB : ∀ i v, B' i (fun a => algebraMap ℚ K (v a)) = fun a => algebraMap ℚ K (B i v a))
    (w : Monomial → ι → ℚ) :
    shiftY B' (fun t a => algebraMap ℚ K (w t a)) =
      fun t a => algebraMap ℚ K (shiftY B w t a) := by
  funext t a
  cases t <;> simp only [shiftY_apply, shiftYFun, hB, Pi.add_apply, map_add, Pi.zero_apply,
    map_zero]

theorem one_add_natural [CharZero K] {ι : Type*} (F : Module.End ℚ (Monomial → ι → ℚ))
    (G : Module.End K (Monomial → ι → K))
    (hFG : ∀ w, G (fun t a => algebraMap ℚ K (w t a)) = fun t a => algebraMap ℚ K (F w t a))
    (w : Monomial → ι → ℚ) :
    (1 + G) (fun t a => algebraMap ℚ K (w t a)) =
      fun t a => algebraMap ℚ K ((1 + F) w t a) := by
  funext t a
  simp only [LinearMap.add_apply, one_apply_eq_self, hFG, Pi.add_apply, map_add]

end Graded

section Triple

variable (K : Type*) [Field K]

def gradedBlocks (K : Type*) [Field K] (p : ℕ) [Fact p.Prime] (s h : ℕ) :
    Fin 5 → Module.End K (Fin s × Fin (planeDim p) → K) :=
  fun i => toLin' (ratBlocks K p s h i)

def tripleT (e : Fin N ≃ Monomial × (Fin s × Fin (planeDim p))) : Matrix (Fin N) (Fin N) K :=
  gradedMatrix K e (diagMap (toLin' (blockIndexDiagonal K p s)))

def tripleX (e : Fin N ≃ Monomial × (Fin s × Fin (planeDim p))) (h : ℕ) :
    Matrix (Fin N) (Fin N) K :=
  gradedMatrix K e (1 + shiftX (gradedBlocks K p s h))

def tripleY (e : Fin N ≃ Monomial × (Fin s × Fin (planeDim p))) (h : ℕ) :
    Matrix (Fin N) (Fin N) K :=
  gradedMatrix K e (1 + shiftY (gradedBlocks K p s h))

variable (e : Fin N ≃ Monomial × (Fin s × Fin (planeDim p)))

theorem ratRep_map [CharZero K] (g : Matrix.SpecialLinearGroup (Fin 3) (ZMod p)) :
    (ratRep ℚ g).map (algebraMap ℚ K) = ratRep K g := by
  ext k l
  simp only [ratRep, Matrix.map_apply, Matrix.of_apply, map_sub]
  split_ifs <;> simp

theorem ratBlocks_map [CharZero K] (i : Fin 5) :
    (ratBlocks ℚ p s h i).map (algebraMap ℚ K) = ratBlocks K p s h i := by
  have hr : ∀ g : Matrix.SpecialLinearGroup (Fin 3) (ZMod p), ∀ k l,
      algebraMap ℚ K (ratRep ℚ g k l) = ratRep K g k l := fun g k l => by
    rw [← ratRep_map K g, Matrix.map_apply]
  have e0 : (ratBlocks ℚ p s h 0).map (algebraMap ℚ K) = ratBlocks K p s h 0 := by
    rw [ratBlocks_zero, ratBlocks_zero, Matrix.map_one _ (map_zero _) (map_one _)]
  have e1 : (ratBlocks ℚ p s h 1).map (algebraMap ℚ K) = ratBlocks K p s h 1 := by
    ext a b
    rw [ratBlocks_one, ratBlocks_one]
    simp only [Matrix.map_apply, Matrix.of_apply]
    split_ifs <;> simp [hr]
  have e2 : (ratBlocks ℚ p s h 2).map (algebraMap ℚ K) = ratBlocks K p s h 2 := by
    ext a b
    rw [ratBlocks_two, ratBlocks_two]
    simp only [Matrix.map_apply, Matrix.of_apply]
    split_ifs <;> simp [hr]
  have e3 : (ratBlocks ℚ p s h 3).map (algebraMap ℚ K) = ratBlocks K p s h 3 := by
    ext a b
    rw [ratBlocks_three, ratBlocks_three]
    simp only [Matrix.map_apply, Matrix.of_apply]
    split_ifs <;> simp [hr]
  have e4 : (ratBlocks ℚ p s h 4).map (algebraMap ℚ K) = ratBlocks K p s h 4 := by
    ext a b
    rw [ratBlocks_four, ratBlocks_four]
    simp only [Matrix.map_apply, Matrix.of_apply, cauchyMat]
    split_ifs <;> simp
  fin_cases i
  exacts [e0, e1, e2, e3, e4]

theorem gradedBlocks_natural [CharZero K] (i : Fin 5) (v : Fin s × Fin (planeDim p) → ℚ) :
    gradedBlocks K p s h i (fun a => algebraMap ℚ K (v a)) =
      fun a => algebraMap ℚ K (gradedBlocks ℚ p s h i v a) := by
  rw [gradedBlocks, gradedBlocks, ← ratBlocks_map K i]
  exact toLin'_map_apply _ _

theorem blockIndexDiagonal_map [CharZero K] :
    (blockIndexDiagonal ℚ p s).map (algebraMap ℚ K) = blockIndexDiagonal K p s := by
  ext a b
  simp only [blockIndexDiagonal, Matrix.map_apply, Matrix.diagonal_apply]
  split_ifs <;> simp

theorem tripleT_map [CharZero K] : (tripleT ℚ e).map (algebraMap ℚ K) = tripleT K e := by
  refine gradedMatrix_map e _ _ fun w => diagMap_natural _ _ (fun v => ?_) w
  rw [← blockIndexDiagonal_map K]
  exact toLin'_map_apply _ _

theorem tripleX_map [CharZero K] : (tripleX ℚ e h).map (algebraMap ℚ K) = tripleX K e h :=
  gradedMatrix_map e _ _ fun w =>
    one_add_natural _ _ (fun w => shiftX_natural _ _ (gradedBlocks_natural K) w) w

theorem tripleY_map [CharZero K] : (tripleY ℚ e h).map (algebraMap ℚ K) = tripleY K e h :=
  gradedMatrix_map e _ _ fun w =>
    one_add_natural _ _ (fun w => shiftY_natural _ _ (gradedBlocks_natural K) w) w

theorem tripleT_eq_diagonal :
    tripleT K e = Matrix.diagonal fun k => ((((e k).2.1 : ℕ) + 1 : ℕ) : K) := by
  ext i j
  rw [tripleT, gradedMatrix_apply, diagMap_apply, Matrix.toLin'_apply, blockIndexDiagonal,
    Matrix.mulVec_diagonal]
  simp only [gradedCoord_apply, Prod.mk.eta, Equiv.symm_apply_apply, Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij
    simp
  · simp [hij]

theorem tripleX_sub_one : tripleX K e h - 1 = gradedMatrix K e (shiftX (gradedBlocks K p s h)) := by
  rw [tripleX, map_add, map_one, add_sub_cancel_left]

theorem tripleY_sub_one : tripleY K e h - 1 = gradedMatrix K e (shiftY (gradedBlocks K p s h)) := by
  rw [tripleY, map_add, map_one, add_sub_cancel_left]

theorem tripleX_sub_one_pow : (tripleX K e h - 1) ^ 5 = 0 := by
  rw [tripleX_sub_one, ← map_pow, shiftX_pow_five, map_zero]

theorem tripleY_sub_one_pow : (tripleY K e h - 1) ^ 5 = 0 := by
  rw [tripleY_sub_one, ← map_pow, shiftY_pow_five, map_zero]

theorem tripleX_mul_tripleY : tripleX K e h * tripleY K e h = tripleY K e h * tripleX K e h := by
  rw [tripleX, tripleY, ← map_mul, ← map_mul]
  congr 1
  have key := shiftX_mul_shiftY (gradedBlocks K p s h)
  simp only [add_mul, mul_add, one_mul, mul_one, key]
  abel

theorem gradedBlocks_comm (i : Fin 5) (hi : i ≠ 4) :
    toLin' (blockIndexDiagonal K p s) * gradedBlocks K p s h i =
      gradedBlocks K p s h i * toLin' (blockIndexDiagonal K p s) := by
  show toLin' (blockIndexDiagonal K p s) ∘ₗ toLin' (ratBlocks K p s h i) =
    toLin' (ratBlocks K p s h i) ∘ₗ toLin' (blockIndexDiagonal K p s)
  rw [← Matrix.toLin'_mul, ← Matrix.toLin'_mul, blockIndexDiagonal_comm K i hi]

theorem tripleT_mul_tripleY : tripleT K e * tripleY K e h = tripleY K e h * tripleT K e := by
  rw [tripleT, tripleY, ← map_mul, ← map_mul]
  congr 1
  have key := diagMap_mul_shiftY (gradedBlocks K p s h) _ (gradedBlocks_comm K 0 (by decide))
    (gradedBlocks_comm K 1 (by decide)) (gradedBlocks_comm K 2 (by decide))
    (gradedBlocks_comm K 3 (by decide))
  simp only [mul_add, add_mul, one_mul, mul_one, key]

theorem gradedBlocks_commutator [CharZero K] :
    toLin' (blockIndexDiagonal K p s) * gradedBlocks K p s h 4 -
        gradedBlocks K p s h 4 * toLin' (blockIndexDiagonal K p s) =
      toLin' (crossMat K p s h) := by
  rw [← blockIndexDiagonal_commutator K, map_sub, Matrix.toLin'_mul, Matrix.toLin'_mul]
  rfl

theorem tripleT_commutator [CharZero K] :
    tripleT K e * tripleX K e h - tripleX K e h * tripleT K e =
      gradedMatrix K e (topInclusion ∘ₗ toLin' (crossMat K p s h) ∘ₗ
        LinearMap.proj Monomial.x3) := by
  rw [tripleT, tripleX, ← map_mul, ← map_mul, ← map_sub, mul_add, add_mul, mul_one, one_mul,
    add_sub_add_left_eq_sub,
    diagMap_mul_shiftX_sub _ _ (gradedBlocks_comm K 1 (by decide))
      (gradedBlocks_comm K 2 (by decide)) (gradedBlocks_comm K 3 (by decide)),
    gradedBlocks_commutator]

theorem rank_tripleT_commutator [CharZero K] (h1 : 1 ≤ h) (hs : s = 2 * h) :
    (tripleT K e * tripleX K e h - tripleX K e h * tripleT K e).rank = 2 * planeDim p := by
  have hinj : Function.Injective
      (topInclusion (k := K) (V := Fin s × Fin (planeDim p) → K)) := by
    intro x y hxy
    simpa [topInclusion] using congrFun hxy Monomial.top
  have hsurj : Function.Surjective
      (LinearMap.proj (R := K) (φ := fun _ : Monomial => Fin s × Fin (planeDim p) → K)
        Monomial.x3) := fun v => ⟨fun _ => v, rfl⟩
  rw [tripleT_commutator, rank_gradedMatrix, rk_comp_comp_eq _ hinj _ hsurj]
  exact rank_crossMat K h1 hs

theorem isUnit_tripleT [CharZero K] : IsUnit (tripleT K e) := by
  rw [tripleT_eq_diagonal, Matrix.isUnit_diagonal, Pi.isUnit_iff]
  intro k
  exact isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))

theorem isUnit_tripleX : IsUnit (tripleX K e h) := by
  have hu := (show IsNilpotent (tripleX K e h - 1) from
    ⟨5, tripleX_sub_one_pow K e⟩).isUnit_one_add
  simpa using hu

theorem isUnit_tripleY : IsUnit (tripleY K e h) := by
  have hu := (show IsNilpotent (tripleY K e h - 1) from
    ⟨5, tripleY_sub_one_pow K e⟩).isUnit_one_add
  simpa using hu

end Triple

end

end B0174
