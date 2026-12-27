module

public import B0156.Basic.Bounds
public import B0156.Basic.Loewner

@[expose] public section

namespace B0156

open Matrix Finset
open scoped MatrixOrder ComplexOrder Kronecker

variable {n : ℕ}

lemma smul_le_smul_of_le_real {S : Operator n} (hS : 0 ≤ S) {r r' : ℝ} (h : r ≤ r') :
    (r : ℂ) • S ≤ (r' : ℂ) • S := by
  rw [Matrix.le_iff, ← sub_smul, ← Complex.ofReal_sub]
  exact (Matrix.nonneg_iff_posSemidef.mp hS).smul (Complex.zero_le_real.mpr (sub_nonneg.mpr h))

lemma weighted_sum_bounds {κ : Type*} {G : Finset κ} {X : κ → Operator n} {S : Operator n}
    {a b : ℝ} (hX : ∀ T ∈ G, (a : ℂ) • S ≤ X T ∧ X T ≤ (b : ℂ) • S) (w₀ : κ → ℝ)
    (hw₀ : ∀ T, 0 ≤ w₀ T) :
    (((∑ T ∈ G, w₀ T) * a : ℝ) : ℂ) • S ≤ ∑ T ∈ G, (w₀ T : ℂ) • X T ∧
      ∑ T ∈ G, (w₀ T : ℂ) • X T ≤ (((∑ T ∈ G, w₀ T) * b : ℝ) : ℂ) • S := by
  have e : ∀ c : ℝ, (((∑ T ∈ G, w₀ T) * c : ℝ) : ℂ) • S =
      ∑ T ∈ G, (w₀ T : ℂ) • ((c : ℂ) • S) := by
    intro c
    rw [sum_mul, Complex.ofReal_sum, sum_smul]
    exact sum_congr rfl fun T _ => by rw [smul_smul, Complex.ofReal_mul]
  rw [e, e]
  exact ⟨sum_le_sum fun T hT => smul_le_smul_of_nonneg_real (hX T hT).1 (hw₀ T),
    sum_le_sum fun T hT => smul_le_smul_of_nonneg_real (hX T hT).2 (hw₀ T)⟩

lemma single_term_bounds {κ : Type*} {G : Finset κ} {X : κ → Operator n} {S : Operator n}
    (hS : 0 ≤ S) {a b ε : ℝ} (ha : 0 < a) (hb : 0 < b) (hε0 : 0 < ε) (hε : ε < 1)
    (hT : (1 - ε) * b ^ 2 ≤ (1 + ε) * a ^ 2)
    (hX : ∀ T ∈ G, (a : ℂ) • S ≤ X T ∧ X T ≤ (b : ℂ) • S) (w₀ : κ → ℝ) (hw₀ : ∀ T, 0 ≤ w₀ T)
    {T₀ : κ} (hT₀ : T₀ ∈ G) (z : ℝ) (hz : z = (1 - ε) * (∑ T ∈ G, w₀ T) * b / a) :
    0 ≤ z ∧ ((1 - ε : ℝ) : ℂ) • ∑ T ∈ G, (w₀ T : ℂ) • X T ≤ (z : ℂ) • X T₀ ∧
      (z : ℂ) • X T₀ ≤ ((1 + ε : ℝ) : ℂ) • ∑ T ∈ G, (w₀ T : ℂ) • X T := by
  set W := ∑ T ∈ G, w₀ T
  have hW0 : 0 ≤ W := sum_nonneg fun T _ => hw₀ T
  have hz0 : 0 ≤ z := by
    rw [hz]
    exact div_nonneg (mul_nonneg (mul_nonneg (by linarith) hW0) hb.le) ha.le
  have hza : z * a = (1 - ε) * (W * b) := by
    rw [hz]
    field_simp
  have hzb : z * b ≤ (1 + ε) * (W * a) := by
    rw [hz, div_mul_eq_mul_div, div_le_iff₀ ha]
    nlinarith [mul_le_mul_of_nonneg_left hT hW0]
  obtain ⟨hlow, hupp⟩ := weighted_sum_bounds hX w₀ hw₀
  refine ⟨hz0, ?_, ?_⟩
  · calc ((1 - ε : ℝ) : ℂ) • ∑ T ∈ G, (w₀ T : ℂ) • X T
        ≤ ((1 - ε : ℝ) : ℂ) • (((W * b : ℝ) : ℂ) • S) :=
          smul_le_smul_of_nonneg_real hupp (by linarith)
      _ = (z : ℂ) • ((a : ℂ) • S) := by rw [real_smul_smul, real_smul_smul, hza]
      _ ≤ (z : ℂ) • X T₀ := smul_le_smul_of_nonneg_real (hX T₀ hT₀).1 hz0
  · calc (z : ℂ) • X T₀ ≤ (z : ℂ) • ((b : ℂ) • S) :=
          smul_le_smul_of_nonneg_real (hX T₀ hT₀).2 hz0
      _ = ((z * b : ℝ) : ℂ) • S := by rw [real_smul_smul]
      _ ≤ (((1 + ε) * (W * a) : ℝ) : ℂ) • S := smul_le_smul_of_le_real hS hzb
      _ = ((1 + ε : ℝ) : ℂ) • (((W * a : ℝ) : ℂ) • S) := by rw [real_smul_smul]
      _ ≤ ((1 + ε : ℝ) : ℂ) • ∑ T ∈ G, (w₀ T : ℂ) • X T :=
          smul_le_smul_of_nonneg_real hlow (by linarith)

lemma supportCard_le_one_of_single {H : Finset (Fin n × Fin n)} (T₀ : Fin n × Fin n) (z : ℝ) :
    supportCard H (fun T => if T = T₀ then z else 0) ≤ 1 := by
  unfold supportCard
  refine (card_le_card ?_).trans (card_singleton T₀).le
  intro T hT
  simp only [mem_filter] at hT
  simp only [mem_singleton]
  by_contra h
  exact hT.2 (by simp [h])

lemma eigen_data {ι : Type} [Fintype ι] [DecidableEq ι] {X : Matrix ι ι ℂ} (hX : X.PosDef)
    {a b : ℝ} (hab : ExtremeEigenvalues X a b) : 0 < a ∧ a ≤ b ∧ 0 < b := by
  obtain ⟨ha1, -, ⟨va, hva, hXa⟩, ⟨vb, hvb, hXb⟩⟩ := hab
  have ha : 0 < a := pos_of_posDef_of_eigen hX hva hXa
  have hab' : a ≤ b := le_of_smul_one_le_of_eigen ha1 hvb hXb
  exact ⟨ha, hab', lt_of_lt_of_le ha hab'⟩

theorem positiveDefiniteAboveThreshold : PositiveDefiniteAboveThreshold := by
  intro M a b ε hM hab hε0 hε1 hT n H hH w₀ hw₀
  obtain ⟨ha, -, hb⟩ := eigen_data hM hab
  obtain ⟨ha1, hb1, -, -⟩ := hab
  by_cases hW : ∃ T₀ ∈ H, w₀ T₀ ≠ 0
  · obtain ⟨T₀, hT₀, -⟩ := hW
    have hX : ∀ T ∈ H, (a : ℂ) • (1 : Operator n) ≤ localTerm M T.1 T.2 ∧
        localTerm M T.1 T.2 ≤ (b : ℂ) • (1 : Operator n) := by
      intro T hTH
      rw [← localTerm_one (hH T hTH), ← localTerm_smul, ← localTerm_smul]
      exact ⟨localTerm_mono ha1 (hH T hTH), localTerm_mono hb1 (hH T hTH)⟩
    obtain ⟨hz0, hlow, hupp⟩ := single_term_bounds (G := H)
      (X := fun T => localTerm M T.1 T.2) (Matrix.nonneg_iff_posSemidef.mpr PosSemidef.one)
      ha hb hε0 hε1 hT hX w₀ hw₀ hT₀ _ rfl
    refine ⟨fun T => if T = T₀ then (1 - ε) * (∑ T ∈ H, w₀ T) * b / a else 0,
      ⟨?_, ?_, ?_, ?_⟩, supportCard_le_one_of_single T₀ _⟩
    · intro T
      dsimp only
      split_ifs
      exacts [hz0, le_rfl]
    · intro T hT
      have : T ≠ T₀ := fun h => hT (h ▸ hT₀)
      simp [this]
    · rw [hamiltonian_eq_single M hT₀]
      exact hlow
    · rw [hamiltonian_eq_single M hT₀]
      exact hupp
  · push Not at hW
    have h0 : hamiltonian M H w₀ = 0 := hamiltonian_eq_zero M hW
    have h1 : hamiltonian M H (fun _ => 0) = 0 := hamiltonian_eq_zero M fun _ _ => rfl
    refine ⟨fun _ => 0, ⟨fun _ => le_rfl, fun _ _ => rfl, ?_, ?_⟩, ?_⟩
    · rw [h0, h1, smul_zero]
    · rw [h0, h1, smul_zero]
    · simp [supportCard]

end B0156
