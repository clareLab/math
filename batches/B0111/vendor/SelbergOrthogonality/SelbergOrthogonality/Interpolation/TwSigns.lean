module

public import SelbergDefinitions.Interpolation.TwSigns
public import SelbergOrthogonality.Interpolation.KernelFull

@[expose] public section

noncomputable section

open Finset Real

namespace Selberg

def SignCylinderProblem.add {I J : Type} (P : SignCylinderProblem I) (Q : SignCylinderProblem J) :
    SignCylinderProblem (I ⊕ J) where
  size := Sum.elim P.size Q.size
  good := fun s => match s with
    | .inl i => P.good i
    | .inr j => Q.good j
  bound := Sum.elim P.bound Q.bound
  nonneg := fun s => match s with
    | .inl i => P.nonneg i
    | .inr j => Q.nonneg j
  summable := Summable.sum _ P.summable Q.summable
  failure := fun s N hN => match s, hN with
    | .inl i, hN => P.failure i N hN
    | .inr j, hN => Q.failure j N hN

theorem SignCylinderProblem.add_satisfied {I J : Type} {P : SignCylinderProblem I}
    {Q : SignCylinderProblem J} {ε : ℕ → Bool} (h : (P.add Q).Satisfied ε) :
    P.Satisfied ε ∧ Q.Satisfied ε :=
  ⟨fun i => h (.inl i), fun j => h (.inr j)⟩

theorem SignCylinderProblem.add_tsum {I J : Type} (P : SignCylinderProblem I) (Q : SignCylinderProblem J) :
    ∑' s, (P.add Q).bound s = ∑' i, P.bound i + ∑' j, Q.bound j :=
  Summable.tsum_sum P.summable Q.summable

namespace Interpolation

theorem mono_C {Ci C Φ x : ℝ} (hx : x ≤ Ci * Φ) (hΦ : 0 ≤ Φ) (hC : Ci ≤ C) : x ≤ C * Φ :=
  hx.trans (mul_le_mul_of_nonneg_right hC hΦ)

theorem blockB_bounds (M : ℕ) (hM : 1 ≤ M) : 1 ≤ blockB M ∧ blockB M ≤ M := by
  have h1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  refine ⟨one_le_rpow h1 (by norm_num), ?_⟩
  calc blockB M = (M : ℝ) ^ (1 / 50 : ℝ) := rfl
    _ ≤ (M : ℝ) ^ (1 : ℝ) := rpow_le_rpow_of_exponent_le h1 (by norm_num)
    _ = M := rpow_one _

theorem twsigns {d : ℕ} (hd : 5 ≤ d) {ι : Type} [Fintype ι] {C₀ : ℝ} (hC₀ : 0 < C₀)
    (ψ : ℝ → ℝ) {Bψ Lψ : ℝ} (hLψ : 0 ≤ Lψ) (hψ : ∀ x, |ψ x| ≤ Bψ)
    (hψL : ∀ x y, |ψ x - ψ y| ≤ Lψ * |x - y|) {Cp : ℝ} (hCp : 0 < Cp) :
    ∃ C : ℝ, 0 < C ∧ ∀ A₀ b₀ : ι → ℕ → ℂ,
      (∀ i n, 0 < n → ‖A₀ i n‖ ≤ C₀ * (n : ℝ) ^ (3 * constructionEps d / 8)) →
      (∀ i n, 0 < n → ‖b₀ i n‖ ≤ C₀ * (n : ℝ) ^ (3 * constructionEps d / 8)) →
      ∀ L e : ℕ, 1 ≤ L → e ≤ 1 → ∀ (Pa : ℕ → ℝ) (cnt : ℕ → ℕ) (X H : ℕ → ℕ → ℝ),
      (∀ a, (2 : ℝ) ^ a ≤ Pa a) → (∀ a, (cnt a : ℝ) ≤ Cp * Pa a) →
      (∀ a j, j < cnt a → Pa a ≤ X a j ∧ 1 ≤ H a j ∧ H a j ≤ X a j) →
      ∃ ε : ℕ → Bool,
        (∀ i l (s h : ℕ), 2 ^ l ≤ s → s + h ≤ 2 * 2 ^ l →
          ‖∑ n ∈ Ico s (s + h), signedKernel ε n • A₀ i n‖ ≤ C * (((2 : ℝ) ^ l) ^ constructionEps d * √(h : ℝ)) ∧
          ‖∑ n ∈ Ico s (s + h), signedKernel ε n • b₀ i n‖ ≤ C * (((2 : ℝ) ^ l) ^ constructionEps d * √(h : ℝ))) ∧
        (∀ i μ a j, j < cnt a → ∀ y x : ℝ, 0 < y → x ∈ Set.Icc (X a j) (X a j + H a j) →
          ‖∑ m ∈ Ico (2 ^ μ : ℕ) (2 * 2 ^ μ), (signedKernel ε m • A₀ i m) *
              taylorK (fun v => ((recKernel d L e v : ℝ) : ℂ)) (X a j) y x m‖ ≤
            C * (((2 : ℝ) ^ μ * X a j) ^ constructionEps d * √((2 : ℝ) ^ μ) *
              ((2 : ℝ) ^ μ * X a j * y) ^ (-constructionVarpi) * (H a j / X a j) ^ (199 / 100 : ℝ))) ∧
        (∀ i μ (y : ℝ), 0 < y →
          ‖∑ m ∈ Ico (2 ^ μ : ℕ) (2 * 2 ^ μ), (signedKernel ε m • A₀ i m) *
              delK (fun v => ((recKernel d L e v : ℝ) : ℂ)) (blockB (2 ^ μ)) y m‖ ≤
            C * (((2 : ℝ) ^ μ) ^ (1 / 2 + constructionEps d) * ((2 : ℝ) ^ μ * y) ^ (-constructionVarpi) *
              (blockB (2 ^ μ) / 2 ^ μ) ^ (199 / 100 : ℝ))) ∧
        (∀ i l (σ : Bool) (r v : ℝ), 1 / 2 ≤ r → r ≤ 2 → 0 ≤ v → v ≤ ((2 : ℝ) ^ l) ^ 4 →
          ‖∑ n ∈ Ico (2 ^ l) (2 * 2 ^ l),
            signedKernel ε n • phaseCoeff (A₀ i) ψ d ((2 : ℝ) ^ l) r v (if σ then 1 else -1) n‖ ≤
          C * ((2 : ℝ) ^ l) ^ (1 / 2 + constructionEps d)) := by
  have hε := recEps1_pos hd
  have hd1 : 1 ≤ d := by omega
  obtain ⟨Cs, hCs, hS⟩ := short_problem (ι := ι ⊕ ι) hε hC₀ (show (0 : ℝ) < 1 / 8 by norm_num)
  obtain ⟨C1, hC1, hK1⟩ := ksum1_full hd (ι := ι) hC₀ hCp (show (0 : ℝ) < 1 / 8 by norm_num)
  obtain ⟨C2, hC2, hK2⟩ := ksum2_full hd (ι := ι) hC₀ blockB blockB_bounds
    (show (0 : ℝ) < 1 / 8 by norm_num)
  obtain ⟨Cf, hCf, hF⟩ := phase_problem (ι := ι) ψ hd1 hε hC₀ hLψ hψ hψL (show (0 : ℝ) < 1 / 8 by norm_num)
  refine ⟨Cs + C1 + C2 + Cf, by positivity, fun A₀ b₀ hA₀ hb₀ L e hL he Pa cnt X H hPa hcnt hXH => ?_⟩
  have hD : ∀ i n, 0 < n → ‖Sum.elim A₀ b₀ i n‖ ≤ C₀ * (n : ℝ) ^ (3 * constructionEps d / 8) := by
    rintro (i | i) n hn
    · exact hA₀ i n hn
    · exact hb₀ i n hn
  obtain ⟨I1, P1, hP1, hP1'⟩ := hS (Sum.elim A₀ b₀) hD
  obtain ⟨I2, P2, hP2, hP2'⟩ := hK1 A₀ hA₀ L e hL he Pa cnt X H hPa hcnt hXH
  obtain ⟨I3, P3, hP3, hP3'⟩ := hK2 A₀ hA₀ L e hL he
  obtain ⟨I4, P4, hP4, hP4'⟩ := hF A₀ hA₀
  let Ptot := (P1.add P2).add (P3.add P4)
  have hbud : ∑' s, Ptot.bound s < 1 := by
    rw [SignCylinderProblem.add_tsum, SignCylinderProblem.add_tsum, SignCylinderProblem.add_tsum]
    linarith
  obtain ⟨ε, hεs⟩ := Ptot.exists_satisfied hbud
  obtain ⟨h12, h34⟩ := SignCylinderProblem.add_satisfied hεs
  obtain ⟨h1, h2⟩ := SignCylinderProblem.add_satisfied h12
  obtain ⟨h3, h4⟩ := SignCylinderProblem.add_satisfied h34
  refine ⟨ε, fun i l s h hs hsh => ⟨?_, ?_⟩, fun i μ a j hj y x hy hx => ?_, fun i μ y hy => ?_,
    fun i l σ r v hr1 hr2 hv0 hv1 => ?_⟩
  · exact mono_C (Ci := Cs) ((hP1' ε h1 (.inl i) l s h hs hsh).trans (le_of_eq (by ring))) (by positivity)
      (by linarith)
  · exact mono_C (Ci := Cs) ((hP1' ε h1 (.inr i) l s h hs hsh).trans (le_of_eq (by ring))) (by positivity)
      (by linarith)
  · have hX : 0 < X a j := by
      have := (hXH a j hj).1
      have := hPa a
      have : (0 : ℝ) < 2 ^ a := by positivity
      linarith
    have hH : 0 ≤ H a j := by linarith [(hXH a j hj).2.1]
    exact mono_C (Ci := C1) ((hP2' ε h2 i μ a j hj y x hy hx).trans (le_of_eq (by ring)))
      (by positivity) (by linarith)
  · have hB : 0 ≤ blockB (2 ^ μ) := by unfold blockB; positivity
    exact mono_C (Ci := C2) ((hP3' ε h3 i μ y hy).trans (le_of_eq (by ring))) (by positivity)
      (by linarith)
  · exact mono_C (Ci := Cf) (hP4' ε h4 i l σ r v hr1 hr2 hv0 hv1) (by positivity) (by linarith)

end Interpolation

end Selberg
