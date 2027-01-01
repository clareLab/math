module

public import B0197.Heis.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

@[expose] public section

namespace B0197

open Statements

noncomputable section

variable {k : ℕ}

def pathLengths (g h : Heis k) : Set ℝ :=
  {s | ∃ l : List ((Fin k → ℝ) × (Fin k → ℝ)),
    g * (l.map horiz).prod = h ∧ s = (l.map horizNorm).sum}

theorem heisDist_def (g h : Heis k) : heisDist g h = sInf (pathLengths g h) := rfl

theorem mem_pathLengths {g h : Heis k} {s : ℝ} :
    s ∈ pathLengths g h ↔ ∃ l, g * pathProd l = h ∧ s = pathLength l := Iff.rfl

theorem pathLengths_bddBelow (g h : Heis k) : BddBelow (pathLengths g h) :=
  ⟨0, fun _ hs => by
    obtain ⟨l, _, rfl⟩ := mem_pathLengths.1 hs
    exact pathLength_nonneg l⟩

theorem heisDist_nonneg (g h : Heis k) : 0 ≤ heisDist g h :=
  Real.sInf_nonneg fun _ hs => by
    obtain ⟨l, _, rfl⟩ := mem_pathLengths.1 hs
    exact pathLength_nonneg l

theorem heisDist_le_pathLength {g h : Heis k} (l : List ((Fin k → ℝ) × (Fin k → ℝ)))
    (hl : g * pathProd l = h) : heisDist g h ≤ pathLength l :=
  csInf_le (pathLengths_bddBelow g h) (mem_pathLengths.2 ⟨l, hl, rfl⟩)

theorem le_heisDist {g h : Heis k} {c : ℝ} (hne : (pathLengths g h).Nonempty)
    (hc : ∀ l : List ((Fin k → ℝ) × (Fin k → ℝ)), g * pathProd l = h → c ≤ pathLength l) :
    c ≤ heisDist g h :=
  le_csInf hne fun _ hs => by
    obtain ⟨l, hl, rfl⟩ := mem_pathLengths.1 hs
    exact hc l hl

theorem pathLengths_mul_left (a g h : Heis k) : pathLengths (a * g) (a * h) = pathLengths g h := by
  ext s
  simp only [mem_pathLengths, mul_assoc, mul_right_inj]

theorem heisDist_mul_left (a g h : Heis k) : heisDist (a * g) (a * h) = heisDist g h := by
  rw [heisDist_def, heisDist_def, pathLengths_mul_left]

theorem heisDist_eq_one_left (g h : Heis k) : heisDist g h = heisDist 1 (g⁻¹ * h) := by
  rw [← heisDist_mul_left g⁻¹ g h, inv_mul_cancel]

def reversePath (l : List ((Fin k → ℝ) × (Fin k → ℝ))) : List ((Fin k → ℝ) × (Fin k → ℝ)) :=
  (l.map Neg.neg).reverse

theorem pathProd_reversePath (l : List ((Fin k → ℝ) × (Fin k → ℝ))) :
    pathProd (reversePath l) = (pathProd l)⁻¹ := by
  rw [pathProd, pathProd, List.prod_inv_reverse, reversePath, List.map_reverse, List.map_map,
    List.map_map]
  congr 2
  exact List.map_congr_left fun p _ => horiz_neg p

theorem pathLength_reversePath (l : List ((Fin k → ℝ) × (Fin k → ℝ))) :
    pathLength (reversePath l) = pathLength l := by
  rw [pathLength, pathLength, reversePath, List.map_reverse, List.sum_reverse, List.map_map]
  congr 1
  exact List.map_congr_left fun p _ => horizNorm_neg p

theorem pathLengths_subset_symm (g h : Heis k) : pathLengths g h ⊆ pathLengths h g := by
  intro s hs
  obtain ⟨l, hl, rfl⟩ := mem_pathLengths.1 hs
  refine mem_pathLengths.2 ⟨reversePath l, ?_, (pathLength_reversePath l).symm⟩
  rw [pathProd_reversePath, ← hl, mul_inv_cancel_right]

theorem pathLengths_symm (g h : Heis k) : pathLengths g h = pathLengths h g :=
  Set.Subset.antisymm (pathLengths_subset_symm g h) (pathLengths_subset_symm h g)

theorem heisDist_comm (g h : Heis k) : heisDist g h = heisDist h g := by
  rw [heisDist_def, heisDist_def, pathLengths_symm]

theorem heisDist_self (g : Heis k) : heisDist g g = 0 :=
  le_antisymm (by simpa [pathLength_nil] using heisDist_le_pathLength [] (by simp [pathProd_nil]))
    (heisDist_nonneg g g)

theorem pathLengths_one_bound {g : Heis k} {s : ℝ} (hs : s ∈ pathLengths 1 g) :
    horizNorm (hproj g) ≤ s ∧ 4 * |g.t| ≤ s ^ 2 := by
  obtain ⟨l, hl, rfl⟩ := mem_pathLengths.1 hs
  rw [one_mul] at hl
  subst hl
  exact pathProd_bound l

def loopPath (p q : (Fin k → ℝ) × (Fin k → ℝ)) : List ((Fin k → ℝ) × (Fin k → ℝ)) :=
  [p, q, -p, -q]

theorem horiz_x (p : (Fin k → ℝ) × (Fin k → ℝ)) : (horiz p).x = p.1 := rfl

theorem horiz_y (p : (Fin k → ℝ) × (Fin k → ℝ)) : (horiz p).y = p.2 := rfl

theorem horiz_t (p : (Fin k → ℝ) × (Fin k → ℝ)) : (horiz p).t = 0 := rfl

theorem pathProd_loopPath (p q : (Fin k → ℝ) × (Fin k → ℝ)) :
    pathProd (loopPath p q) = ⟨0, 0, symp p.1 p.2 q.1 q.2⟩ := by
  simp only [loopPath, pathProd_cons, pathProd_nil, mul_one, horiz_mul, horiz_x, horiz_y,
    horiz_t, Prod.fst_neg, Prod.snd_neg]
  ext i
  · simp
  · simp
  · simp only [symp_add_right, symp_neg_left, symp_neg_right, symp_self, neg_neg]
    have := symp_comm p.1 p.2 q.1 q.2
    linarith

theorem pathLength_loopPath (p q : (Fin k → ℝ) × (Fin k → ℝ)) :
    pathLength (loopPath p q) = 2 * horizNorm p + 2 * horizNorm q := by
  simp only [loopPath, pathLength_cons, pathLength_nil, horizNorm_neg]
  ring

def basisVec (i : Fin k) : Fin k → ℝ := Pi.single i 1

theorem symp_basis (i : Fin k) (a b : ℝ) :
    symp (a • basisVec i) 0 0 (b • basisVec i) = a * b := by
  simp only [symp, basisVec, Pi.zero_apply, mul_zero, sub_zero, Pi.smul_apply,
    smul_eq_mul]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

theorem horizNorm_basis (i : Fin k) (a : ℝ) :
    horizNorm ((a • basisVec i, 0) : (Fin k → ℝ) × (Fin k → ℝ)) = |a| := by
  have : ((a • basisVec i, 0) : (Fin k → ℝ) × (Fin k → ℝ)) = a • (basisVec i, 0) := by simp
  rw [this, horizNorm_smul]
  unfold horizNorm
  rw [Finset.sum_eq_single i]
  · simp [basisVec]
  · intro j _ hj
    simp [basisVec, hj]
  · simp

theorem horizNorm_basis' (i : Fin k) (a : ℝ) :
    horizNorm ((0, a • basisVec i) : (Fin k → ℝ) × (Fin k → ℝ)) = |a| := by
  have h : horizNorm ((0, a • basisVec i) : (Fin k → ℝ) × (Fin k → ℝ)) =
      horizNorm ((a • basisVec i, 0) : (Fin k → ℝ) × (Fin k → ℝ)) := by
    unfold horizNorm
    congr 1
    exact Finset.sum_congr rfl fun j _ => by simp only [Pi.zero_apply]; ring
  rw [h, horizNorm_basis]

def centralPath (i : Fin k) (t : ℝ) : List ((Fin k → ℝ) × (Fin k → ℝ)) :=
  if 0 ≤ t then loopPath (√t • basisVec i, 0) (0, √t • basisVec i)
  else loopPath (0, √(-t) • basisVec i) (√(-t) • basisVec i, 0)

theorem pathProd_centralPath (i : Fin k) (t : ℝ) :
    pathProd (centralPath i t) = ⟨0, 0, t⟩ := by
  unfold centralPath
  split_ifs with ht
  · rw [pathProd_loopPath]
    simp only
    rw [symp_basis, Real.mul_self_sqrt ht]
  · rw [pathProd_loopPath]
    simp only
    have h := symp_comm (√(-t) • basisVec i) 0 0 (√(-t) • basisVec i)
    rw [symp_basis, Real.mul_self_sqrt (by linarith)] at h
    rw [h, neg_neg]

theorem pathLength_centralPath (i : Fin k) (t : ℝ) :
    pathLength (centralPath i t) = 4 * √|t| := by
  unfold centralPath
  split_ifs with ht
  · rw [pathLength_loopPath, horizNorm_basis, horizNorm_basis', abs_of_nonneg ht,
      abs_of_nonneg (Real.sqrt_nonneg _)]
    ring
  · rw [pathLength_loopPath, horizNorm_basis, horizNorm_basis', abs_of_neg (not_le.1 ht),
      abs_of_nonneg (Real.sqrt_nonneg _)]
    ring

def boxPath (i : Fin k) (g : Heis k) : List ((Fin k → ℝ) × (Fin k → ℝ)) :=
  hproj g :: centralPath i g.t

theorem pathProd_boxPath (i : Fin k) (g : Heis k) : pathProd (boxPath i g) = g := by
  rw [boxPath, pathProd_cons, pathProd_centralPath, horiz_mul]
  ext j
  · simp [hproj]
  · simp [hproj]
  · simp [symp_zero_right]

theorem pathLength_boxPath (i : Fin k) (g : Heis k) :
    pathLength (boxPath i g) = horizNorm (hproj g) + 4 * √|g.t| := by
  rw [boxPath, pathLength_cons, pathLength_centralPath]

theorem pathLengths_nonempty (hk : 0 < k) (g h : Heis k) : (pathLengths g h).Nonempty :=
  ⟨_, mem_pathLengths.2 ⟨boxPath ⟨0, hk⟩ (g⁻¹ * h), by rw [pathProd_boxPath, mul_inv_cancel_left],
    rfl⟩⟩

theorem heisDist_one_le (hk : 0 < k) (g : Heis k) :
    heisDist 1 g ≤ horizNorm (hproj g) + 4 * √|g.t| := by
  rw [← pathLength_boxPath ⟨0, hk⟩ g]
  exact heisDist_le_pathLength _ (by rw [one_mul, pathProd_boxPath])

theorem horizNorm_le_heisDist (hk : 0 < k) (g : Heis k) : horizNorm (hproj g) ≤ heisDist 1 g :=
  le_csInf (pathLengths_nonempty hk 1 g) fun _ hs => (pathLengths_one_bound hs).1

theorem four_abs_t_le_heisDist_sq (hk : 0 < k) (g : Heis k) : 4 * |g.t| ≤ heisDist 1 g ^ 2 := by
  have h : 2 * √|g.t| ≤ heisDist 1 g := by
    refine le_csInf (pathLengths_nonempty hk 1 g) fun s hs => ?_
    have h1 := (pathLengths_one_bound hs).2
    have h0 : 0 ≤ s := (horizNorm_nonneg _).trans (pathLengths_one_bound hs).1
    have h2 : 2 * √|g.t| = √(4 * |g.t|) := by
      rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    rw [h2, Real.sqrt_le_left h0]
    exact h1
  have h0 : 0 ≤ 2 * √|g.t| := by positivity
  have := mul_le_mul h h h0 (heisDist_nonneg 1 g)
  have e : (2 * √|g.t|) * (2 * √|g.t|) = 4 * |g.t| := by
    rw [show (2 * √|g.t|) * (2 * √|g.t|) = 4 * (√|g.t| * √|g.t|) by ring,
      Real.mul_self_sqrt (abs_nonneg _)]
  nlinarith

theorem two_sqrt_le_heisDist (hk : 0 < k) (g : Heis k) : 2 * √|g.t| ≤ heisDist 1 g := by
  have h := four_abs_t_le_heisDist_sq hk g
  have e : 2 * √|g.t| = √(4 * |g.t|) := by
    rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  rw [e, Real.sqrt_le_left (heisDist_nonneg 1 g)]
  exact h

theorem heisDist_triangle (hk : 0 < k) (a b c : Heis k) :
    heisDist a c ≤ heisDist a b + heisDist b c := by
  have key : ∀ l₁ l₂ : List ((Fin k → ℝ) × (Fin k → ℝ)), a * pathProd l₁ = b →
      b * pathProd l₂ = c → heisDist a c ≤ pathLength l₁ + pathLength l₂ := by
    intro l₁ l₂ h₁ h₂
    rw [← pathLength_append]
    exact heisDist_le_pathLength _ (by rw [pathProd_append, ← mul_assoc, h₁, h₂])
  have h1 : heisDist a c - heisDist b c ≤ heisDist a b := by
    refine le_heisDist (pathLengths_nonempty hk a b) fun l₁ h₁ => ?_
    have : heisDist b c ≥ heisDist a c - pathLength l₁ :=
      le_heisDist (pathLengths_nonempty hk b c) fun l₂ h₂ => by
        have := key l₁ l₂ h₁ h₂
        linarith
    linarith
  linarith

theorem eq_of_heisDist_eq_zero (hk : 0 < k) {g h : Heis k} (hgh : heisDist g h = 0) : g = h := by
  rw [heisDist_eq_one_left] at hgh
  have h1 := horizNorm_le_heisDist hk (g⁻¹ * h)
  have h2 := four_abs_t_le_heisDist_sq hk (g⁻¹ * h)
  rw [hgh] at h1 h2
  have ht : (g⁻¹ * h).t = 0 := by
    have := abs_nonneg (g⁻¹ * h).t
    have : |(g⁻¹ * h).t| = 0 := by nlinarith
    exact abs_eq_zero.1 this
  have hv : ∑ i, ((g⁻¹ * h).x i ^ 2 + (g⁻¹ * h).y i ^ 2) = 0 := by
    have h3 := horizNorm_sq (hproj (g⁻¹ * h))
    have h4 := horizNorm_nonneg (hproj (g⁻¹ * h))
    have : horizNorm (hproj (g⁻¹ * h)) = 0 := le_antisymm h1 h4
    rw [this] at h3
    simpa [hproj] using h3.symm
  have hxy : ∀ i, (g⁻¹ * h).x i = 0 ∧ (g⁻¹ * h).y i = 0 := by
    intro i
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => by positivity)).1 hv i
      (Finset.mem_univ i)
    constructor <;> nlinarith [sq_nonneg ((g⁻¹ * h).x i), sq_nonneg ((g⁻¹ * h).y i)]
  have h1' : g⁻¹ * h = 1 := by
    ext i
    · exact (hxy i).1
    · exact (hxy i).2
    · exact ht
  rw [← mul_inv_cancel_left g h, h1', mul_one]

end

end B0197
