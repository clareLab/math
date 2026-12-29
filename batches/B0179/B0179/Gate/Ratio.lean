module

public import B0179.Gate.Corner
public import B0179.Profile.Ratio

@[expose] public noncomputable section

namespace B0179.TermSystem

open B0177

open RankProfile RingExpr

universe u

variable {ι : Type} [DecidableEq ι] {k : ℕ} (E : Fin k → RingExpr ι × RingExpr ι)

def totalCost : ℕ := ∑ j, (cost (E j).1 + cost (E j).2 + 1)

def readVariable (P : ι) : Form (circuit E).size := (circuit E).rankForm (name E (var P))

def numerator (Z : ι) (L : ℕ) : Form (circuit E).size :=
  scaled 2 (readVariable E Z) + scaled L (circuit E).defect

theorem evaluate_numerator (Z : ι) (L : ℕ) (h : Profile (circuit E).size) :
    evaluate (numerator E Z L) h =
      2 * evaluate (readVariable E Z) h + L * evaluate (circuit E).defect h := by
  rw [numerator, evaluate_add, evaluate_scaled, evaluate_scaled, Nat.cast_ofNat]

theorem numerator_nonneg (Z : ι) (L : ℕ) {h : Profile (circuit E).size}
    (hh : IsPolymatroid h) : 0 ≤ evaluate (numerator E Z L) h := by
  rw [evaluate_numerator]
  exact add_nonneg
    (mul_nonneg (by norm_num) (Circuit.rankForm_nonneg (C := circuit E) hh _))
    (mul_nonneg (Nat.cast_nonneg _) (Circuit.defect_nonneg hh))

private theorem estimate {α K C D x y p z L : ℝ} (ha : 0 ≤ α) (hu : α ≤ 1)
    (hd : 0 ≤ D) (hL : (K * C + 3) * 1000 ≤ L)
    (hx : |p - x| ≤ 1000 * D) (hy : |z - y| ≤ 1000 * D)
    (h : α * x ≤ 2 * y + K * (C * (1000 * D))) : α * p ≤ 2 * z + L * D := by
  have hp := mul_le_mul_of_nonneg_left (abs_le.mp hx).2 ha
  have hz := (abs_le.mp hy).1
  linarith [mul_le_mul_of_nonneg_right hL hd, mul_le_mul_of_nonneg_right hu hd]

variable {E} {P Z : ι} {α K : ℝ}

theorem MatrixBound.lower (h : MatrixBound.{u} E P Z α K) (ha : 0 ≤ α) (hu : α ≤ 1)
    (hk : 0 ≤ K) (hP : var P ∈ support E) (hZ : var Z ∈ support E)
    {L : ℕ} (hL : (K * totalCost E + 3) * 1000 ≤ L)
    (t : Profile (circuit E).size) (ht : t ∈ regularProfiles.{u} _) :
    α * evaluate (readVariable E P) t ≤ evaluate (numerator E Z L) t := by
  have hd := Circuit.defect_nonneg (C := circuit E) (regularProfiles_polymatroid ht)
  obtain ⟨U, _, r, m, e, hU, _, he, rfl⟩ := ht
  obtain ⟨p, v, hp, hv, hres, hread⟩ := exists_decoding E r hU e he
  have h₁ := h.corner hk r hp v hv
  have h₂ := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hres j
  have hx := hread _ hP
  have hy := hread _ hZ
  simp only [cornerEval, cost, Nat.cast_zero, zero_add, one_mul, SylvesterRank.rankOn_fin]
    at hx hy
  rw [evaluate_numerator]
  refine estimate ha hu hd hL hx hy (h₁.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left ?_ hk)))
  simp only [totalCost, Nat.cast_sum, Nat.cast_add, Nat.cast_one, Finset.sum_mul]
  simp only [SylvesterRank.rankOn_fin] at h₂
  exact h₂

def Sharp (E : Fin k → RingExpr ι × RingExpr ι) (P Z : ι) (α : ℝ) : Prop :=
  ∀ (L : ℕ) (ε : ℝ), 0 < ε →
    ∃ (F : Type u) (_ : Field F) (m : ℕ) (v : ι → RM F m m),
      0 < (fieldRank F).rank (v P) ∧
      2 * (fieldRank F).rank (v Z) + L * errorSum E (fieldRank F) v <
        (α + ε) * (fieldRank F).rank (v P)

theorem Sharp.upper (h : Sharp.{u} E P Z α) (hP : var P ∈ support E)
    (hZ : var Z ∈ support E) (L : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ t ∈ regularProfiles.{u} (circuit E).size, 0 < evaluate (readVariable E P) t ∧
      evaluate (numerator E Z L) t < (α + ε) * evaluate (readVariable E P) t := by
  obtain ⟨F, _, m, v, hp, hv⟩ := h L ε hε
  let r := fieldRank F
  let A := (circuit E).matrixConfiguration (assignment E v)
  refine ⟨profile r A, mem_regularProfiles_of_algebra r A F, ?_, ?_⟩
  · rw [readVariable, evaluate_rankForm E v r hP]
    exact hp
  · rw [evaluate_numerator, readVariable, readVariable, evaluate_rankForm E v r hP,
      evaluate_rankForm E v r hZ, evaluate_defect]
    exact hv

theorem MatrixBound.optimalRatio (h : MatrixBound.{u} E P Z α K) (ha : 0 ≤ α) (hu : α ≤ 1)
    (hk : 0 ≤ K) (hP : var P ∈ support E) (hZ : var Z ∈ support E)
    (hs : Sharp.{u} E P Z α) : HasOptimalRatio.{u} α := by
  obtain ⟨L, hL⟩ := exists_nat_gt ((K * totalCost E + 3) * 1000)
  exact ⟨_, numerator E Z L, readVariable E P, fun _ ht =>
    ⟨numerator_nonneg E Z L ht, Circuit.rankForm_nonneg (C := circuit E) ht _⟩,
    h.lower ha hu hk hP hZ hL.le, hs.upper hP hZ L⟩

end B0179.TermSystem
