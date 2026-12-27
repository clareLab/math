module

public import B0161.Gowers.LevelStep

@[expose] public section

namespace B0161

open B0055 B0055.Statements
open B0057 hiding toCircle toCircle_add toCircle_zero toCircleHom toCircleHom_apply
  mixedDiff_comp_add mixedDiff_comp_hom mixedDiff_single cubeDiff_eq_mixedDiff
open Finset Function
open scoped BigOperators ComplexConjugate

noncomputable section

theorem step_exponent_le {s D d : ℕ} (hD : D ≤ d) (hs : s ≤ d) :
    1 + 2 ^ D * (2 ^ s - 1) ≤ 2 ^ (2 * d) := by
  have h2 : 1 ≤ 2 ^ s := Nat.one_le_two_pow
  obtain ⟨b, hb⟩ : ∃ b, 2 ^ s = b + 1 := ⟨2 ^ s - 1, by omega⟩
  have h1 : 1 ≤ 2 ^ D := Nat.one_le_two_pow
  calc 1 + 2 ^ D * (2 ^ s - 1) ≤ 2 ^ D * 2 ^ s := by
        rw [hb, Nat.add_sub_cancel, Nat.mul_add_one]
        omega
    _ ≤ 2 ^ d * 2 ^ d :=
        Nat.mul_le_mul (Nat.pow_le_pow_right two_pos hD) (Nat.pow_le_pow_right two_pos hs)
    _ = 2 ^ (2 * d) := by rw [← pow_add, two_mul]

theorem pow_exponent_le {s d : ℕ} (hsd : s < d) :
    2 ^ (s + 1) * (2 ^ (2 * d)) ^ (d - s) ≤ 2 ^ (2 * d ^ 2 + d) := by
  rw [← pow_mul, ← pow_add]
  refine Nat.pow_le_pow_right two_pos ?_
  calc s + 1 + 2 * d * (d - s) ≤ d + 2 * d * d :=
        Nat.add_le_add (by omega) (Nat.mul_le_mul le_rfl (Nat.sub_le d s))
    _ = 2 * d ^ 2 + d := by ring

theorem level_exponent_le {s d : ℕ} : (2 ^ (2 * d)) ^ (d - s) ≤ 2 ^ (2 * d ^ 2) := by
  rw [← pow_mul]
  refine Nat.pow_le_pow_right two_pos ?_
  calc 2 * d * (d - s) ≤ 2 * d * d := Nat.mul_le_mul le_rfl (Nat.sub_le d s)
    _ = 2 * d ^ 2 := by ring

section

variable {p : ℕ} [Fact p.Prime] {V : Type} [AddCommGroup V] [Module (ZMod p) V] [Fintype V]

theorem exists_le_norm_expect_of_gowersInner {s D : ℕ} (P : V → UnitAddCircle)
    (R : (Fin s → Bool) → V → UnitAddCircle) (hR0 : R (fun _ => false) = P)
    (hR : ∀ ω, ω ≠ (fun _ => false) → IsNonclassicalPoly D (R ω)) :
    ∃ Q : V → UnitAddCircle, IsNonclassicalPoly D Q ∧
      ‖gowersInner s (fun ω y => (AddCircle.toCircle (R ω y) : ℂ))‖ ≤
        ‖𝔼 x, (AddCircle.toCircle (P x - Q x) : ℂ)‖ := by
  classical
  set ω0 : Fin s → Bool := fun _ => false with hω0
  obtain ⟨Qh, hQh⟩ : ∃ Qh : (Fin s → V) → V → UnitAddCircle,
      ∀ h x, Qh h x = (-1 : ℤ) •
        ∑ ω ∈ univ.erase ω0, ((-1 : ℤ) ^ #{i | ω i}) • R ω (x + cubeSum ω h) :=
    ⟨_, fun _ _ => rfl⟩
  have hsum : ∀ (x : V) (h : Fin s → V),
      ∑ ω, ((-1 : ℤ) ^ #{i | ω i}) • R ω (x + cubeSum ω h) = P x - Qh h x := by
    intro x h
    rw [hQh, neg_one_zsmul, sub_neg_eq_add, ← add_sum_erase univ _ (mem_univ ω0), hR0]
    congr 1
    simp [ω0, cubeSum]
  have hI := B0105.gowersInner_toCircle R
  simp only [hsum] at hI
  obtain ⟨h₀, -, hh₀⟩ := exists_max_image univ
    (fun h => ‖𝔼 x, (AddCircle.toCircle (P x - Qh h x) : ℂ)‖) univ_nonempty
  refine ⟨Qh h₀, ?_, ?_⟩
  · rw [show Qh h₀ = fun x => _ from funext (hQh h₀)]
    exact (IsNonclassicalPoly.sum (univ.erase ω0) fun ω hω =>
      (B0105.IsNonclassicalPoly.comp_addMonoidHom (hR ω (mem_erase.1 hω).1)
        (AddMonoidHom.id _) (cubeSum ω h₀)).zsmul ((-1 : ℤ) ^ #{i | ω i})).zsmul (-1)
  · rw [hI, expect_comm]
    calc _ ≤ 𝔼 h : Fin s → V, ‖𝔼 x, (AddCircle.toCircle (P x - Qh h x) : ℂ)‖ :=
          RCLike.norm_expect_le (K := ℝ)
      _ ≤ 𝔼 _h : Fin s → V, ‖𝔼 x, (AddCircle.toCircle (P x - Qh h₀ x) : ℂ)‖ :=
          expect_le_expect fun h _ => hh₀ h (mem_univ _)
      _ = _ := Finset.expect_const univ_nonempty _

theorem exists_level {s d : ℕ} (P : V → UnitAddCircle) (hP : IsNonclassicalPoly d P)
    (hdp : d < p) {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1)
    (hη : η ≤ ‖gowersAvg (s + 1) (fun y => (AddCircle.toCircle (P y) : ℂ))‖) :
    ∀ m, m ≤ d - s → ∃ R : (Fin (s + 1) → Bool) → V → UnitAddCircle,
      R (fun _ => false) = P ∧
      (∀ ω, ω ≠ (fun _ => false) → IsNonclassicalPoly (d - m) (R ω)) ∧
      η ^ (2 ^ (2 * d)) ^ m ≤
        ‖gowersInner (s + 1) (fun ω y => (AddCircle.toCircle (R ω y) : ℂ))‖ := by
  intro m
  induction m with
  | zero =>
    intro _
    refine ⟨fun _ => P, rfl, fun _ _ => hP, ?_⟩
    rw [pow_zero, pow_one]
    exact hη
  | succ m ih =>
    intro hm
    obtain ⟨R, hR0, hR, hRη⟩ := ih (by omega)
    have hD : d - m = d - (m + 1) + 1 := by omega
    rw [hD] at hR
    have hη' : 0 < η ^ (2 ^ (2 * d)) ^ m := pow_pos hη0 _
    obtain ⟨R', hR'0, hR', hR'η⟩ :=
      exists_level_step (p := p) P R hR0 hR (by omega) (by omega) hη' hRη
    refine ⟨R', hR'0, hR', le_trans ?_ hR'η⟩
    have hexp : (2 ^ (2 * d)) ^ m * (1 + 2 ^ (d - (m + 1) + 1) * (2 ^ (s + 1) - 1)) ≤
        (2 ^ (2 * d)) ^ (m + 1) := by
      rw [pow_succ (2 ^ (2 * d)) m]
      exact Nat.mul_le_mul le_rfl
        (step_exponent_le (D := d - (m + 1) + 1) (s := s + 1) (by omega) (by omega))
    calc η ^ (2 ^ (2 * d)) ^ (m + 1) ≤
          η ^ ((2 ^ (2 * d)) ^ m * (1 + 2 ^ (d - (m + 1) + 1) * (2 ^ (s + 1) - 1))) :=
          pow_le_pow_of_le_one hη0.le hη1 hexp
      _ = _ := by rw [mul_add, mul_one, pow_add η, ← mul_assoc, pow_mul η, pow_mul η]

theorem exists_correlation_of_lt {s d : ℕ} (P : V → UnitAddCircle)
    (hP : IsNonclassicalPoly d P) (hsd : s < d) (hdp : d < p) :
    ∃ Q : V → UnitAddCircle, IsNonclassicalPoly s Q ∧
      ‖gowersAvg (s + 1) (fun y => (AddCircle.toCircle (P y) : ℂ))‖ ^ (2 ^ (2 * d)) ^ (d - s) ≤
        ‖𝔼 x, (AddCircle.toCircle (P x - Q x) : ℂ)‖ := by
  rcases (norm_nonneg (gowersAvg (s + 1) (fun y => (AddCircle.toCircle (P y) : ℂ)))).eq_or_lt
    with h0 | h0
  · refine ⟨fun _ => 0, B0105.isNonclassicalPoly_const s 0, ?_⟩
    rw [← h0, zero_pow (by positivity)]
    exact norm_nonneg _
  · obtain ⟨R, hR0, hR, hRη⟩ := exists_level P hP hdp h0
      (norm_gowersAvg_toCircle_le_one _ P) le_rfl (d - s) le_rfl
    rw [show d - (d - s) = s by omega] at hR
    obtain ⟨Q, hQ, hQη⟩ := exists_le_norm_expect_of_gowersInner P R hR0 hR
    exact ⟨Q, hQ, hRη.trans hQη⟩

end

theorem polynomialPhaseInversePower :
    ∀ (d p : ℕ) [Fact p.Prime] (s n : ℕ) (P : (Fin n → ZMod p) → UnitAddCircle),
      d < p → IsNonclassicalPoly d P →
      (∃ Q : (Fin n → ZMod p) → UnitAddCircle, IsNonclassicalPoly s Q ∧
        gowersNorm (s + 1) (fun y => (AddCircle.toCircle (P y) : ℂ)) ^ 2 ^ (2 * d ^ 2 + d) ≤
          ‖𝔼 x, (AddCircle.toCircle (P x - Q x) : ℂ)‖) ∧
      ∀ Q : (Fin n → ZMod p) → UnitAddCircle, IsNonclassicalPoly s Q →
        ‖𝔼 x, (AddCircle.toCircle (P x - Q x) : ℂ)‖ ≤
          gowersNorm (s + 1) (fun y => (AddCircle.toCircle (P y) : ℂ)) := by
  intro d p _ s n P hdp hP
  refine ⟨?_, fun Q hQ => norm_expect_toCircle_sub_le_gowersNorm s P Q hQ⟩
  have hN0 := gowersNorm_nonneg (s + 1) (fun y => (AddCircle.toCircle (P y) : ℂ))
  have hN1 := gowersNorm_toCircle_le_one (s + 1) P
  rcases lt_or_ge s d with hsd | hsd
  · obtain ⟨Q, hQ, hQη⟩ := exists_correlation_of_lt P hP hsd hdp
    refine ⟨Q, hQ, le_trans ?_ hQη⟩
    rw [← gowersNorm_pow_two_pow, ← pow_mul]
    exact pow_le_pow_of_le_one hN0 hN1 (pow_exponent_le hsd)
  · refine ⟨P, hP.mono hsd, ?_⟩
    simp only [sub_self, AddCircle.toCircle_zero, Circle.coe_one, Fintype.expect_const,
      norm_one]
    exact pow_le_one₀ hN0 hN1

theorem polynomialPhaseInverseLinear :
    ∀ (d p : ℕ) [Fact p.Prime] (s n r : ℕ) (P : (Fin n → ZMod p) → UnitAddCircle),
      d < p → IsNonclassicalPoly d P →
      ((p : ℝ) ^ r)⁻¹ ≤ ‖gowersAvg (s + 1) (fun x => (AddCircle.toCircle (P x) : ℂ))‖ →
      ∃ Q : (Fin n → ZMod p) → UnitAddCircle, IsNonclassicalPoly s Q ∧
        ((p : ℝ) ^ (2 ^ (2 * d ^ 2) * r))⁻¹ ≤ ‖𝔼 x, (AddCircle.toCircle (P x - Q x) : ℂ)‖ := by
  intro d p _ s n r P hdp hP hPr
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have hp0 : (0 : ℝ) < p := by linarith
  rcases lt_or_ge s d with hsd | hsd
  · obtain ⟨Q, hQ, hQη⟩ := exists_correlation_of_lt P hP hsd hdp
    refine ⟨Q, hQ, le_trans ?_ hQη⟩
    calc ((p : ℝ) ^ (2 ^ (2 * d ^ 2) * r))⁻¹ ≤ ((p : ℝ) ^ (r * (2 ^ (2 * d)) ^ (d - s)))⁻¹ := by
          refine inv_anti₀ (pow_pos hp0 _) (pow_le_pow_right₀ hp1 ?_)
          rw [mul_comm r]
          exact Nat.mul_le_mul level_exponent_le le_rfl
      _ = (((p : ℝ) ^ r)⁻¹) ^ (2 ^ (2 * d)) ^ (d - s) := by rw [inv_pow, ← pow_mul (p : ℝ)]
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hPr _
  · refine ⟨P, hP.mono hsd, ?_⟩
    simp only [sub_self, AddCircle.toCircle_zero, Circle.coe_one, Fintype.expect_const,
      norm_one]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ hp1)

theorem polynomialPhaseInverseExplicit : Statements.PolynomialPhaseInversePower := by
  intro d p _ s n P hdp hsd hP
  refine ⟨fun Q hQ => norm_expect_toCircle_sub_le_gowersNorm s P Q hQ, ?_, fun hsd1 => ?_⟩
  · obtain ⟨Q, hQ, hQη⟩ := exists_correlation_of_lt P hP hsd hdp
    refine ⟨Q, hQ, ?_⟩
    rw [show 2 ^ (s + 1 + 2 * d * (d - s)) = 2 ^ (s + 1) * (2 ^ (2 * d)) ^ (d - s) by
      rw [← pow_mul, ← pow_add], pow_mul, gowersNorm_pow_two_pow]
    exact hQη
  · subst hsd1
    obtain ⟨⟨Q, hQ, hQη⟩, -⟩ := topDegreeCorrelation p (s + 1) n P (Nat.succ_pos s) hdp hP
    rw [Nat.add_sub_cancel] at hQ
    exact ⟨Q, hQ, hQη⟩

end

end B0161
