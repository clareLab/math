module

public import B0182.Range.Criteria
public import B0182.Correspondence.Lipschitz
public import B0182.FiniteAverage

@[expose] public section

namespace B0182

open Finset Statements
open scoped BigOperators ComplexConjugate

variable {m k : ℕ} [NeZero m] {ι : Type*} {G : ι → Type*} [∀ i, AddCommGroup (G i)]
  [∀ i, Fintype (G i)]

noncomputable def minorant (ε : ℕ → ℝ) : ℕ → ℝ
  | 0 => ε 0 / 2
  | n + 1 => min (minorant ε n) (ε (n + 1) / 2)

theorem uniformStrongInverse_iff : UniformStrongInverse m k G ↔ StrongInverse m k G := by
  constructor
  · intro h η hη ε hε _
    obtain ⟨M, -, hM⟩ := h η hη ε hε
    refine ⟨M, fun i f hf hg => ?_⟩
    obtain ⟨H, hH, hh⟩ := hM i f hf hg
    refine ⟨H, hH, fun a ha => ?_⟩
    obtain ⟨j, hj, hjM, P, hP, F, hF, -, hc, he⟩ := hh a ha
    exact ⟨j, hj, hjM, P, hP, F, hF, hc, he.le⟩
  intro h η hη ε hε
  have hp (n) : 0 < minorant ε n := by
    induction n with
    | zero => exact half_pos (hε 0)
    | succ n ih => exact lt_min ih (half_pos (hε _))
  have ha : Antitone (minorant ε) :=
    antitone_nat_of_succ_le fun n => min_le_left _ _
  have hl (n) : minorant ε n < ε n := by
    cases n with
    | zero => exact half_lt_self (hε 0)
    | succ n => exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self (hε _))
  obtain ⟨M, hM⟩ := h η hη (minorant ε) hp ha
  by_cases hpos : 1 ≤ M
  · refine ⟨M, hpos, fun i f hf hg => ?_⟩
    obtain ⟨H, hH, hh⟩ := hM i f hf hg
    refine ⟨H, hH, fun a ha' => ?_⟩
    obtain ⟨j, hj, hjM, P, hP, F, hF, hc, he⟩ := hh a ha'
    refine ⟨j, hj, hjM, P, hP, radialRetraction ∘ F, ?_, fun _ =>
      norm_radialRetraction_le _, hc, ?_⟩
    · simpa only [one_mul] using lipschitzWith_radialRetraction.comp hF
    · refine lt_of_le_of_lt (Finset.expect_le_expect fun x _ => ?_) (he.trans_lt (hl j))
      rw [Function.comp_apply, norm_sub_rev, norm_sub_rev (AddCircle.toCircle (P x) : ℂ)]
      exact norm_radialRetraction_sub_le (by simp)
  refine ⟨1, le_rfl, fun i f hf hg => ?_⟩
  obtain ⟨H, hH, hh⟩ := hM i f hf hg
  have hc : (0 : ℝ) < H.card := lt_of_lt_of_le (by positivity) hH
  obtain ⟨a, ha'⟩ := Finset.card_pos.mp (by exact_mod_cast hc : 0 < H.card)
  obtain ⟨j, hj, hjM, -⟩ := hh a ha'
  exact (hpos (hj.trans hjM)).elim

theorem strongInverse_zero : StrongInverse m 0 G := by
  intro η hη ε hε _
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / η)
  have hM' : (0 : ℝ) < M := lt_trans (by positivity) hM
  have hpos : 1 ≤ M := Nat.succ_le_of_lt (by exact_mod_cast hM' : 0 < M)
  refine ⟨M, fun i f _ hg => ⟨univ, ?_, fun _ _ =>
    ⟨M, hpos, le_rfl, fun _ => 0, ?_, fun _ => 1, ?_, ?_, ?_⟩⟩⟩
  · rw [card_univ, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
    exact mul_le_of_le_one_left (by positivity) (by norm_num)
  · intro a x
    simp [cubeDiff]
  · exact LipschitzWith.of_dist_le_mul fun x y => by
      rw [dist_self]
      exact mul_nonneg (by positivity) dist_nonneg
  · have hb : 1 / (M : ℝ) ≤ η := by
      rw [div_le_iff₀ hM', mul_comm]
      exact ((div_lt_iff₀ hη).1 hM).le
    have e : gowersNorm 1 f = ‖𝔼 x, f x‖ := by
      change ‖B0057.gowersAvg 1 f‖ ^ ((2 : ℝ) ^ 1)⁻¹ = _
      rw [gowersAvg_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity),
        pow_one, ← one_div, ← Real.sqrt_eq_rpow, Real.sqrt_sq (norm_nonneg _)]
    change η ≤ gowersNorm 1 f at hg
    rw [e] at hg
    simpa using hb.trans hg
  · simpa using (hε M).le

end B0182
