module

public import B0207.Group.Basic

@[expose] public section

namespace B0207

noncomputable section

def pathProduct : List (Fin 2 × ℝ) → ℝ × ℝ × ℝ
  | [] => 0
  | s :: p => heisenbergMul (horizontalStep s.1 s.2) (pathProduct p)

def pathLength (p : List (Fin 2 × ℝ)) : ℝ :=
  (p.map fun s => |s.2|).sum

def pathReverse (p : List (Fin 2 × ℝ)) : List (Fin 2 × ℝ) :=
  (p.map fun s => (s.1, -s.2)).reverse

def pathScale (r : ℝ) (p : List (Fin 2 × ℝ)) : List (Fin 2 × ℝ) :=
  p.map fun s => (s.1, r * s.2)

def horizontalPathLengths (g : ℝ × ℝ × ℝ) : Set ℝ :=
  {ℓ | ∃ p, pathProduct p = g ∧ pathLength p = ℓ}

def heisenbergNorm (g : ℝ × ℝ × ℝ) : ℝ :=
  sInf (horizontalPathLengths g)

def heisenbergDist (g h : ℝ × ℝ × ℝ) : ℝ :=
  heisenbergNorm (heisenbergMul (heisenbergInv g) h)

def homogeneousNorm (g : ℝ × ℝ × ℝ) : ℝ :=
  max (max |g.1| |g.2.1|) (Real.sqrt |g.2.2|)

@[simp]
theorem pathProduct_nil : pathProduct [] = 0 := rfl

@[simp]
theorem pathProduct_cons (s : Fin 2 × ℝ) (p : List (Fin 2 × ℝ)) :
    pathProduct (s :: p) = heisenbergMul (horizontalStep s.1 s.2) (pathProduct p) := rfl

@[simp]
theorem pathLength_nil : pathLength [] = 0 := rfl

@[simp]
theorem pathLength_cons (s : Fin 2 × ℝ) (p : List (Fin 2 × ℝ)) :
    pathLength (s :: p) = |s.2| + pathLength p := by
  simp [pathLength]

theorem pathLength_nonneg (p : List (Fin 2 × ℝ)) : 0 ≤ pathLength p := by
  induction p with
  | nil => simp
  | cons s p ih => rw [pathLength_cons]; positivity

theorem pathProduct_append (p q : List (Fin 2 × ℝ)) :
    pathProduct (p ++ q) = heisenbergMul (pathProduct p) (pathProduct q) := by
  induction p with
  | nil => simp
  | cons s p ih => simp [ih, heisenbergMul_assoc]

theorem pathLength_append (p q : List (Fin 2 × ℝ)) :
    pathLength (p ++ q) = pathLength p + pathLength q := by
  simp [pathLength]

theorem pathProduct_pathReverse (p : List (Fin 2 × ℝ)) :
    pathProduct (pathReverse p) = heisenbergInv (pathProduct p) := by
  induction p with
  | nil => simp [pathReverse]
  | cons s p ih =>
    have h : pathReverse (s :: p) = pathReverse p ++ [(s.1, -s.2)] := by
      simp [pathReverse]
    rw [h, pathProduct_append, ih]
    simp only [pathProduct_cons, pathProduct_nil, heisenbergMul_zero, heisenbergInv_mul_rev,
      heisenbergInv_horizontalStep]

theorem pathLength_pathReverse (p : List (Fin 2 × ℝ)) :
    pathLength (pathReverse p) = pathLength p := by
  induction p with
  | nil => simp [pathReverse]
  | cons s p ih =>
    have h : pathReverse (s :: p) = pathReverse p ++ [(s.1, -s.2)] := by
      simp [pathReverse]
    rw [h, pathLength_append, ih, pathLength_cons]
    simp [add_comm]

theorem pathProduct_pathScale (r : ℝ) (p : List (Fin 2 × ℝ)) :
    pathProduct (pathScale r p) = dilation r (pathProduct p) := by
  induction p with
  | nil => simp [pathScale]
  | cons s p ih =>
    simp only [pathScale, List.map_cons, pathProduct_cons] at ih ⊢
    rw [ih, dilation_heisenbergMul, dilation_horizontalStep]

theorem pathLength_pathScale (r : ℝ) (p : List (Fin 2 × ℝ)) :
    pathLength (pathScale r p) = |r| * pathLength p := by
  induction p with
  | nil => simp [pathScale]
  | cons s p ih =>
    simp only [pathScale, List.map_cons, pathLength_cons] at ih ⊢
    rw [ih, abs_mul]
    ring

theorem pathProduct_coordinates_le (p : List (Fin 2 × ℝ)) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a + b = pathLength p ∧ |(pathProduct p).1| ≤ a ∧
      |(pathProduct p).2.1| ≤ b ∧ |(pathProduct p).2.2| ≤ a * b := by
  induction p with
  | nil => exact ⟨0, 0, by simp⟩
  | cons s p ih =>
    obtain ⟨a, b, ha, hb, hab, hx, hy, hz⟩ := ih
    obtain ⟨i, t⟩ := s
    fin_cases i
    · refine ⟨a + |t|, b, by positivity, hb, by simp [← hab]; ring, ?_, ?_, ?_⟩
      · simp only [pathProduct_cons, heisenbergMul, horizontalStep]
        simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte]
        calc |t + (pathProduct p).1| ≤ |t| + |(pathProduct p).1| := abs_add_le _ _
          _ ≤ a + |t| := by linarith
      · simpa [pathProduct_cons, heisenbergMul, horizontalStep] using hy
      · simp only [pathProduct_cons, heisenbergMul, horizontalStep]
        simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte, zero_add]
        calc |(pathProduct p).2.2 + t * (pathProduct p).2.1|
            ≤ |(pathProduct p).2.2| + |t| * |(pathProduct p).2.1| := by
              rw [← abs_mul]; exact abs_add_le _ _
          _ ≤ a * b + |t| * b := by gcongr
          _ = (a + |t|) * b := by ring
    · refine ⟨a, b + |t|, ha, by positivity, by simp [← hab]; ring, ?_, ?_, ?_⟩
      · simpa [pathProduct_cons, heisenbergMul, horizontalStep] using hx
      · simp only [pathProduct_cons, heisenbergMul, horizontalStep]
        simp only [Fin.mk_one, Fin.isValue, one_ne_zero, ↓reduceIte]
        calc |t + (pathProduct p).2.1| ≤ |t| + |(pathProduct p).2.1| := abs_add_le _ _
          _ ≤ b + |t| := by linarith
      · simp only [pathProduct_cons, heisenbergMul, horizontalStep]
        simp only [Fin.mk_one, Fin.isValue, one_ne_zero, ↓reduceIte, zero_add, zero_mul,
          add_zero]
        calc |(pathProduct p).2.2| ≤ a * b := hz
          _ ≤ a * (b + |t|) := by gcongr; linarith [abs_nonneg t]

theorem homogeneousNorm_pathProduct_le (p : List (Fin 2 × ℝ)) :
    homogeneousNorm (pathProduct p) ≤ pathLength p := by
  obtain ⟨a, b, ha, hb, hab, hx, hy, hz⟩ := pathProduct_coordinates_le p
  refine max_le (max_le (by linarith) (by linarith)) ?_
  rw [Real.sqrt_le_left (pathLength_nonneg p)]
  calc |(pathProduct p).2.2| ≤ a * b := hz
    _ ≤ pathLength p ^ 2 := by rw [← hab]; nlinarith

def explicitPath (g : ℝ × ℝ × ℝ) : List (Fin 2 × ℝ) :=
  let τ := g.2.2 - g.1 * g.2.1
  let a := Real.sqrt |τ|
  [(0, g.1), (1, g.2.1), (0, a), (1, τ / a), (0, -a), (1, -(τ / a))]

theorem pathProduct_explicitPath (g : ℝ × ℝ × ℝ) : pathProduct (explicitPath g) = g := by
  have key : Real.sqrt |g.2.2 - g.1 * g.2.1| * ((g.2.2 - g.1 * g.2.1) /
      Real.sqrt |g.2.2 - g.1 * g.2.1|) = g.2.2 - g.1 * g.2.1 := by
    rcases eq_or_ne (g.2.2 - g.1 * g.2.1) 0 with h | h
    · rw [h]; simp
    · have : Real.sqrt |g.2.2 - g.1 * g.2.1| ≠ 0 := by
        rw [Real.sqrt_ne_zero']; exact abs_pos.mpr h
      field_simp
  simp only [explicitPath, pathProduct_cons, pathProduct_nil, heisenbergMul_zero]
  rw [commutator_horizontalStep, key]
  simp only [heisenbergMul, horizontalStep, centralElement]
  ext <;> simp

theorem pathLength_explicitPath (g : ℝ × ℝ × ℝ) :
    pathLength (explicitPath g) =
      |g.1| + |g.2.1| + 4 * Real.sqrt |g.2.2 - g.1 * g.2.1| := by
  have hσ : abs ((g.2.2 - g.1 * g.2.1) / Real.sqrt (abs (g.2.2 - g.1 * g.2.1))) =
      Real.sqrt (abs (g.2.2 - g.1 * g.2.1)) := by
    rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _), Real.div_sqrt]
  simp only [explicitPath, pathLength_cons, pathLength_nil, abs_neg, hσ,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  ring

theorem sqrt_abs_sub_mul_le (u v w : ℝ) :
    Real.sqrt |w - u * v| ≤ Real.sqrt |w| + (|u| + |v|) / 2 := by
  have h0 : 0 ≤ Real.sqrt |w| + (|u| + |v|) / 2 := by positivity
  rw [Real.sqrt_le_left h0]
  have hs := Real.sq_sqrt (abs_nonneg w)
  have hsn := Real.sqrt_nonneg |w|
  have h1 : |w - u * v| ≤ |w| + |u| * |v| := by
    rw [← abs_mul]; exact abs_sub _ _
  nlinarith [sq_nonneg (|u| - |v|), abs_nonneg u, abs_nonneg v]

theorem horizontalPathLengths_nonempty (g : ℝ × ℝ × ℝ) : (horizontalPathLengths g).Nonempty :=
  ⟨_, explicitPath g, pathProduct_explicitPath g, rfl⟩

theorem horizontalPathLengths_bddBelow (g : ℝ × ℝ × ℝ) : BddBelow (horizontalPathLengths g) :=
  ⟨0, by rintro _ ⟨p, -, rfl⟩; exact pathLength_nonneg p⟩

theorem heisenbergNorm_le_pathLength {g : ℝ × ℝ × ℝ} (p : List (Fin 2 × ℝ))
    (hp : pathProduct p = g) : heisenbergNorm g ≤ pathLength p :=
  csInf_le (horizontalPathLengths_bddBelow g) ⟨p, hp, rfl⟩

theorem homogeneousNorm_le_heisenbergNorm (g : ℝ × ℝ × ℝ) :
    homogeneousNorm g ≤ heisenbergNorm g := by
  refine le_csInf (horizontalPathLengths_nonempty g) ?_
  rintro _ ⟨p, rfl, rfl⟩
  exact homogeneousNorm_pathProduct_le p

theorem homogeneousNorm_nonneg (g : ℝ × ℝ × ℝ) : 0 ≤ homogeneousNorm g :=
  le_max_of_le_right (Real.sqrt_nonneg _)

theorem heisenbergNorm_nonneg (g : ℝ × ℝ × ℝ) : 0 ≤ heisenbergNorm g :=
  (homogeneousNorm_nonneg g).trans (homogeneousNorm_le_heisenbergNorm g)

theorem heisenbergNorm_le_explicit (g : ℝ × ℝ × ℝ) :
    heisenbergNorm g ≤ 3 * |g.1| + 3 * |g.2.1| + 4 * Real.sqrt |g.2.2| := by
  refine (heisenbergNorm_le_pathLength _ (pathProduct_explicitPath g)).trans ?_
  rw [pathLength_explicitPath]
  linarith [sqrt_abs_sub_mul_le g.1 g.2.1 g.2.2]

theorem heisenbergNorm_le_homogeneousNorm (g : ℝ × ℝ × ℝ) :
    heisenbergNorm g ≤ 10 * homogeneousNorm g := by
  refine (heisenbergNorm_le_explicit g).trans ?_
  have h1 : |g.1| ≤ homogeneousNorm g := le_max_of_le_left (le_max_left _ _)
  have h2 : |g.2.1| ≤ homogeneousNorm g := le_max_of_le_left (le_max_right _ _)
  have h3 : Real.sqrt |g.2.2| ≤ homogeneousNorm g := le_max_right _ _
  linarith

theorem heisenbergNorm_zero : heisenbergNorm 0 = 0 :=
  le_antisymm (heisenbergNorm_le_pathLength [] rfl) (heisenbergNorm_nonneg 0)

theorem heisenbergNorm_mul_le (g h : ℝ × ℝ × ℝ) :
    heisenbergNorm (heisenbergMul g h) ≤ heisenbergNorm g + heisenbergNorm h := by
  have key : ∀ p q : List (Fin 2 × ℝ), pathProduct p = g → pathProduct q = h →
      heisenbergNorm (heisenbergMul g h) ≤ pathLength p + pathLength q := by
    intro p q hp hq
    rw [← pathLength_append]
    exact heisenbergNorm_le_pathLength _ (by rw [pathProduct_append, hp, hq])
  have step : ∀ q : List (Fin 2 × ℝ), pathProduct q = h →
      heisenbergNorm (heisenbergMul g h) - pathLength q ≤ heisenbergNorm g := by
    intro q hq
    refine le_csInf (horizontalPathLengths_nonempty g) ?_
    rintro _ ⟨p, hp, rfl⟩
    linarith [key p q hp hq]
  have : heisenbergNorm (heisenbergMul g h) - heisenbergNorm g ≤ heisenbergNorm h := by
    refine le_csInf (horizontalPathLengths_nonempty h) ?_
    rintro _ ⟨q, hq, rfl⟩
    linarith [step q hq]
  linarith

theorem heisenbergNorm_inv_le (g : ℝ × ℝ × ℝ) :
    heisenbergNorm (heisenbergInv g) ≤ heisenbergNorm g := by
  refine le_csInf (horizontalPathLengths_nonempty g) ?_
  rintro _ ⟨p, rfl, rfl⟩
  rw [← pathLength_pathReverse]
  exact heisenbergNorm_le_pathLength _ (pathProduct_pathReverse p)

theorem heisenbergNorm_inv (g : ℝ × ℝ × ℝ) :
    heisenbergNorm (heisenbergInv g) = heisenbergNorm g := by
  refine le_antisymm (heisenbergNorm_inv_le g) ?_
  simpa using heisenbergNorm_inv_le (heisenbergInv g)

theorem heisenbergNorm_dilation_le {r : ℝ} (hr : 0 ≤ r) (g : ℝ × ℝ × ℝ) :
    heisenbergNorm (dilation r g) ≤ r * heisenbergNorm g := by
  rcases hr.eq_or_lt with rfl | hr
  · have : dilation 0 g = 0 := by simp [dilation]
    rw [this, heisenbergNorm_zero]; simp
  have : heisenbergNorm (dilation r g) / r ≤ heisenbergNorm g := by
    refine le_csInf (horizontalPathLengths_nonempty g) ?_
    rintro _ ⟨p, rfl, rfl⟩
    rw [div_le_iff₀ hr]
    have := heisenbergNorm_le_pathLength _ (pathProduct_pathScale r p)
    rw [pathLength_pathScale, abs_of_pos hr] at this
    linarith
  rw [div_le_iff₀ hr] at this
  linarith

theorem heisenbergNorm_dilation {r : ℝ} (hr : 0 < r) (g : ℝ × ℝ × ℝ) :
    heisenbergNorm (dilation r g) = r * heisenbergNorm g := by
  refine le_antisymm (heisenbergNorm_dilation_le hr.le g) ?_
  have h := heisenbergNorm_dilation_le (inv_nonneg.mpr hr.le) (dilation r g)
  rw [dilation_dilation, inv_mul_cancel₀ hr.ne', dilation_one] at h
  have := mul_le_mul_of_nonneg_left h hr.le
  rwa [← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul] at this

theorem heisenbergNorm_horizontalStep (i : Fin 2) (t : ℝ) :
    heisenbergNorm (horizontalStep i t) = |t| := by
  refine le_antisymm ?_ ?_
  · have := heisenbergNorm_le_pathLength (g := horizontalStep i t) [(i, t)] (by simp)
    simpa using this
  · refine le_trans ?_ (homogeneousNorm_le_heisenbergNorm _)
    fin_cases i
    · exact le_max_of_le_left (le_max_of_le_left (by simp [horizontalStep]))
    · exact le_max_of_le_left (le_max_of_le_right (by simp [horizontalStep]))

theorem heisenbergNorm_eq_zero {g : ℝ × ℝ × ℝ} (h : heisenbergNorm g = 0) : g = 0 := by
  have h1 := homogeneousNorm_le_heisenbergNorm g
  rw [h] at h1
  have hx : |g.1| ≤ 0 := le_trans (le_max_of_le_left (le_max_left _ _)) h1
  have hy : |g.2.1| ≤ 0 := le_trans (le_max_of_le_left (le_max_right _ _)) h1
  have hz : Real.sqrt |g.2.2| ≤ 0 := le_trans (le_max_right _ _) h1
  have hz' : |g.2.2| ≤ 0 := by
    rwa [Real.sqrt_le_left le_rfl, sq, zero_mul] at hz
  ext <;> simp only [Prod.fst_zero, Prod.snd_zero] <;> apply abs_nonpos_iff.mp <;> assumption

theorem heisenbergDist_nonneg (g h : ℝ × ℝ × ℝ) : 0 ≤ heisenbergDist g h :=
  heisenbergNorm_nonneg _

@[simp]
theorem heisenbergDist_self (g : ℝ × ℝ × ℝ) : heisenbergDist g g = 0 := by
  simp [heisenbergDist, heisenbergNorm_zero]

theorem heisenbergDist_comm (g h : ℝ × ℝ × ℝ) : heisenbergDist g h = heisenbergDist h g := by
  rw [heisenbergDist, heisenbergDist, ← heisenbergNorm_inv, heisenbergInv_mul_rev,
    heisenbergInv_inv]

theorem heisenbergDist_triangle (g h k : ℝ × ℝ × ℝ) :
    heisenbergDist g k ≤ heisenbergDist g h + heisenbergDist h k := by
  have : heisenbergMul (heisenbergInv g) k =
      heisenbergMul (heisenbergMul (heisenbergInv g) h) (heisenbergMul (heisenbergInv h) k) := by
    rw [heisenbergMul_assoc, heisenbergMul_inv_cancel_left]
  rw [heisenbergDist, this]
  exact heisenbergNorm_mul_le _ _

theorem heisenbergDist_mul_left (k g h : ℝ × ℝ × ℝ) :
    heisenbergDist (heisenbergMul k g) (heisenbergMul k h) = heisenbergDist g h := by
  rw [heisenbergDist, heisenbergDist, heisenbergInv_mul_mul]

theorem heisenbergDist_zero_left (g : ℝ × ℝ × ℝ) : heisenbergDist 0 g = heisenbergNorm g := by
  simp [heisenbergDist]

theorem heisenbergDist_dilation {r : ℝ} (hr : 0 < r) (g h : ℝ × ℝ × ℝ) :
    heisenbergDist (dilation r g) (dilation r h) = r * heisenbergDist g h := by
  rw [heisenbergDist, heisenbergDist, ← dilation_heisenbergInv, ← dilation_heisenbergMul,
    heisenbergNorm_dilation hr]

theorem heisenbergDist_horizontalStep (g : ℝ × ℝ × ℝ) (i : Fin 2) (t : ℝ) :
    heisenbergDist g (heisenbergMul g (horizontalStep i t)) = |t| := by
  rw [heisenbergDist, heisenbergInv_mul_cancel_left, heisenbergNorm_horizontalStep]

theorem heisenbergDist_eq_zero {g h : ℝ × ℝ × ℝ} (hd : heisenbergDist g h = 0) : g = h := by
  have := heisenbergNorm_eq_zero hd
  have h2 := congrArg (heisenbergMul g) this
  rwa [heisenbergMul_inv_cancel_left, heisenbergMul_zero, eq_comm] at h2

theorem homogeneousNorm_le_heisenbergDist (g h : ℝ × ℝ × ℝ) :
    homogeneousNorm (heisenbergMul (heisenbergInv g) h) ≤ heisenbergDist g h :=
  homogeneousNorm_le_heisenbergNorm _

theorem heisenbergDist_le_homogeneousNorm (g h : ℝ × ℝ × ℝ) :
    heisenbergDist g h ≤ 10 * homogeneousNorm (heisenbergMul (heisenbergInv g) h) :=
  heisenbergNorm_le_homogeneousNorm _

end

end B0207
