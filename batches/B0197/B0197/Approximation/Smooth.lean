module

public import B0197.Approximation.Plateau
public import B0197.Approximation.Discrete
public import B0197.Heis.Covering
public import B0197.Heis.LatticeCount
public import B0197.Classes.Corollaries
public import Mathlib.Analysis.Calculus.Deriv.Inv

@[expose] public section

namespace B0197

open Statements Filter Topology

noncomputable section

variable {l : ℕ}

def plateauSum (m : ℝ) (S : Finset (Heis l)) (g : Heis l) : ℝ :=
  ∑ γ ∈ S, plateauAt m (dilation m⁻¹ γ) g

def partitionFunction (m : ℝ) (S : Finset (Heis l)) (γ g : Heis l) : ℝ :=
  plateauAt m (dilation m⁻¹ γ) g / plateauSum m S g

theorem differentiable_coordRep_plateauSum (m : ℝ) (S : Finset (Heis l)) :
    Differentiable ℝ (coordRep (plateauSum m S)) := by
  have h : Differentiable ℝ fun e => ∑ γ ∈ S, coordRep (plateauAt m (dilation m⁻¹ γ)) e :=
    Differentiable.fun_sum fun γ _ => differentiable_coordRep_plateauAt m _
  exact h

theorem differentiableAt_coordRep_partitionFunction {m : ℝ} {S : Finset (Heis l)} {g : Heis l}
    (hΘ : plateauSum m S g ≠ 0) (γ : Heis l) :
    DifferentiableAt ℝ (coordRep (partitionFunction m S γ)) (coordEquiv l g) := by
  have h1 := differentiable_coordRep_plateauAt m (dilation m⁻¹ γ) (coordEquiv l g)
  have h2 := (differentiable_coordRep_plateauSum m S (coordEquiv l g)).fun_inv hΘ
  have e : coordRep (partitionFunction m S γ) = fun e =>
      coordRep (plateauAt m (dilation m⁻¹ γ)) e * (coordRep (plateauSum m S) e)⁻¹ :=
    funext fun e => div_eq_mul_inv _ _
  rw [e]
  exact h1.fun_mul h2

theorem hasDerivAt_partitionFunction {m : ℝ} {S : Finset (Heis l)} {g : Heis l}
    (hΘ : plateauSum m S g ≠ 0) (γ : Heis l) (p : (Fin l → ℝ) × (Fin l → ℝ)) :
    HasDerivAt (fun s : ℝ => partitionFunction m S γ (g * horiz (s • p)))
      ((horizontalDeriv (plateauAt m (dilation m⁻¹ γ)) g p * plateauSum m S g -
        plateauAt m (dilation m⁻¹ γ) g *
          ∑ γ' ∈ S, horizontalDeriv (plateauAt m (dilation m⁻¹ γ')) g p) /
        plateauSum m S g ^ 2) 0 := by
  have h1 := hasDerivAt_comp_mul_horiz_zero (p := p)
    (differentiable_coordRep_plateauAt m (dilation m⁻¹ γ) (coordEquiv l g))
  have h2 : HasDerivAt (fun s : ℝ => plateauSum m S (g * horiz (s • p)))
      (∑ γ' ∈ S, horizontalDeriv (plateauAt m (dilation m⁻¹ γ')) g p) 0 :=
    HasDerivAt.fun_sum fun γ' _ => hasDerivAt_comp_mul_horiz_zero
      (differentiable_coordRep_plateauAt m (dilation m⁻¹ γ') (coordEquiv l g))
  have e : g * horiz ((0 : ℝ) • p) = g := by rw [zero_smul, horiz_zero, mul_one]
  have hd : plateauSum m S (g * horiz ((0 : ℝ) • p)) ≠ 0 := by rw [e]; exact hΘ
  have h3 := HasDerivAt.fun_div h1 h2 hd
  simp only [e] at h3
  exact h3

theorem horizontalDeriv_partitionFunction {m : ℝ} {S : Finset (Heis l)} {g : Heis l}
    (hΘ : plateauSum m S g ≠ 0) (γ : Heis l) (p : (Fin l → ℝ) × (Fin l → ℝ)) :
    horizontalDeriv (partitionFunction m S γ) g p =
      (horizontalDeriv (plateauAt m (dilation m⁻¹ γ)) g p * plateauSum m S g -
        plateauAt m (dilation m⁻¹ γ) g *
          ∑ γ' ∈ S, horizontalDeriv (plateauAt m (dilation m⁻¹ γ')) g p) /
        plateauSum m S g ^ 2 :=
  horizontalDeriv_eq_of_hasDerivAt (differentiableAt_coordRep_partitionFunction hΘ γ)
    (hasDerivAt_partitionFunction hΘ γ p)

theorem sum_partitionFunction {m : ℝ} {S : Finset (Heis l)} {g : Heis l}
    (hΘ : plateauSum m S g ≠ 0) : ∑ γ ∈ S, partitionFunction m S γ g = 1 := by
  unfold partitionFunction
  rw [← Finset.sum_div]
  exact div_self hΘ

theorem sum_horizontalDeriv_partitionFunction {m : ℝ} {S : Finset (Heis l)} {g : Heis l}
    (hΘ : plateauSum m S g ≠ 0) (p : (Fin l → ℝ) × (Fin l → ℝ)) :
    ∑ γ ∈ S, horizontalDeriv (partitionFunction m S γ) g p = 0 := by
  simp only [horizontalDeriv_partitionFunction hΘ]
  rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
  have e : ∑ γ ∈ S, plateauAt m (dilation m⁻¹ γ) g = plateauSum m S g := rfl
  rw [e, mul_comm, sub_self, zero_div]

theorem abs_quotient_deriv_le {a b c Θ : ℝ} (hΘ : 1 ≤ Θ) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    |(a * Θ - b * c) / Θ ^ 2| ≤ |a| + |c| := by
  have hΘ0 : 0 < Θ := lt_of_lt_of_le one_pos hΘ
  have e : (a * Θ - b * c) / Θ ^ 2 = a / Θ - b * c / Θ ^ 2 := by
    field_simp
  rw [e]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [abs_div, abs_of_pos hΘ0]
    exact div_le_self (abs_nonneg a) hΘ
  · rw [abs_div, abs_mul, abs_of_nonneg hb0, abs_of_pos (by positivity : 0 < Θ ^ 2)]
    have h1 : 1 ≤ Θ ^ 2 := one_le_pow₀ hΘ
    calc b * |c| / Θ ^ 2 ≤ b * |c| := div_le_self (by positivity) h1
      _ ≤ 1 * |c| := mul_le_mul_of_nonneg_right hb1 (abs_nonneg c)
      _ = |c| := one_mul _

theorem wordDist_one_le_of_heisDist (hl : 0 < l) {γ : lattice l} {r : ℝ}
    (h : heisDist 1 (γ : Heis l) ≤ r) : wordDist 1 γ ≤ ⌈(2 * l + 10) * r⌉₊ := by
  have h1 := wordDist_le_heisDist hl 1 γ
  have h2 : heisDist ((1 : lattice l) : Heis l) γ = heisDist 1 (γ : Heis l) := rfl
  rw [h2] at h1
  have hK : (0 : ℝ) ≤ 2 * l + 10 := by positivity
  have h3 : (wordDist 1 γ : ℝ) ≤ (2 * l + 10) * r := h1.trans (mul_le_mul_of_nonneg_left h hK)
  exact_mod_cast h3.trans (Nat.le_ceil _)

theorem heisDist_dilation_inv_dilation (hl : 0 < l) {m : ℝ} (hm : 0 < m) (p g : Heis l) :
    heisDist (dilation m⁻¹ p) g = m⁻¹ * heisDist p (dilation m g) := by
  have h := heisDist_dilation hl (inv_pos.2 hm) p (dilation m g)
  rwa [dilation_dilation, inv_mul_cancel₀ hm.ne', dilation_one_left] at h

theorem exists_smooth_approximant (hl : 0 < l) {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {C : ℝ} (hC : ∀ R : ℕ, BallDistortionLE l X R C) :
    ∃ L A : ℝ, 0 ≤ L ∧ 0 ≤ A ∧ ∀ ρ m : ℝ, 0 < m → ∃ (S : Finset (Heis l))
      (ψ : Heis l → Heis l → ℝ) (v : Heis l → X),
      (∀ g, heisDist 1 g ≤ ρ → ∀ γ, DifferentiableAt ℝ (coordRep (ψ γ)) (coordEquiv l g)) ∧
      (∀ g, heisDist 1 g ≤ ρ → ∀ p,
        ‖∑ γ ∈ S, horizontalDeriv (ψ γ) g p • v γ‖ ≤ L * horizNorm p) ∧
      (∀ g h, heisDist 1 g ≤ ρ → heisDist 1 h ≤ ρ →
        heisDist g h - A / m ≤ ‖∑ γ ∈ S, ψ γ g • v γ - ∑ γ ∈ S, ψ γ h • v γ‖ ∧
        ‖∑ γ ∈ S, ψ γ g • v γ - ∑ γ ∈ S, ψ γ h • v γ‖ ≤ L * heisDist g h + A / m) := by
  classical
  have : Fact (0 < l) := ⟨hl⟩
  set A₀ : ℝ := max C 0 * (2 * l + 10)
  have hA₀ : 0 ≤ A₀ := mul_nonneg (le_max_right _ _) (by positivity)
  obtain ⟨Lθ, hLθ0, hLθ⟩ := exists_horizontalDeriv_plateauAt_le (l := l)
  set cR := coverRadius l
  set sR := plateauSupportRadius l
  have hcR : 0 < cR := coverRadius_pos
  have hsR : 0 < sR := plateauSupportRadius_pos
  set N₀ : ℝ := (3 * sR + 1) ^ (2 * l + 2)
  have hN₀ : 0 ≤ N₀ := by positivity
  set B : ℝ := A₀ * (sR + cR)
  have hB : 0 ≤ B := by positivity
  refine ⟨max A₀ (N₀ * ((1 + N₀) * Lθ) * B), 2 * (B + (A₀ + 1) * cR),
    le_max_of_le_left hA₀, by positivity, fun ρ m hm => ?_⟩
  have hm' : 0 < m⁻¹ := inv_pos.2 hm
  set ρ' : ℝ := ρ + cR / m
  obtain ⟨F, -, hF⟩ := exists_discrete_approximant hl hC hm ρ'
  set S : Finset (Heis l) := Finset.image (fun γ : lattice l => (γ : Heis l))
    (Finset.filter (fun γ : lattice l => heisDist 1 (γ : Heis l) ≤ m * ρ')
      (finite_wordBall (k := l) ⌈(2 * l + 10) * (m * ρ')⌉₊).toFinset)
  have hS : ∀ γ ∈ S, γ ∈ lattice l ∧ heisDist 1 γ ≤ m * ρ' := by
    intro γ hγ
    obtain ⟨γ', hγ', rfl⟩ := Finset.mem_image.1 hγ
    exact ⟨γ'.2, (Finset.mem_filter.1 hγ').2⟩
  have hSmem : ∀ γ : lattice l, heisDist 1 (γ : Heis l) ≤ m * ρ' → (γ : Heis l) ∈ S := by
    intro γ hγ
    refine Finset.mem_image.2 ⟨γ, Finset.mem_filter.2 ⟨?_, hγ⟩, rfl⟩
    rw [Set.Finite.mem_toFinset]
    exact wordDist_one_le_of_heisDist hl hγ
  have hnear : ∀ g : Heis l, heisDist 1 g ≤ ρ →
      ∃ γ ∈ S, heisDist (dilation m⁻¹ γ) g ≤ cR / m := by
    intro g hg
    obtain ⟨p, hp, hpd⟩ := exists_lattice_near hl (dilation m g)
    refine ⟨p, hSmem ⟨p, hp⟩ ?_, ?_⟩
    · have h1 : heisDist 1 (dilation m g) = m * heisDist 1 g := by
        have := heisDist_dilation hl hm 1 g
        rwa [dilation_one] at this
      have h2 := heisDist_triangle hl 1 (dilation m g) p
      rw [heisDist_comm (dilation m g) p] at h2
      show heisDist 1 p ≤ m * (ρ + cR / m)
      rw [mul_add, mul_div_cancel₀ _ hm.ne']
      have h3 := mul_le_mul_of_nonneg_left hg hm.le
      have hpd' : heisDist p (dilation m g) ≤ cR := hpd
      linarith
    · rw [heisDist_dilation_inv_dilation hl hm, div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left hpd hm'.le
  have hΘ : ∀ g : Heis l, heisDist 1 g ≤ ρ → 1 ≤ plateauSum m S g := by
    intro g hg
    obtain ⟨γ, hγ, hd⟩ := hnear g hg
    have h1 : plateauAt m (dilation m⁻¹ γ) g = 1 := plateauAt_eq_one hl hm hd
    calc (1 : ℝ) = plateauAt m (dilation m⁻¹ γ) g := h1.symm
      _ ≤ plateauSum m S g :=
          Finset.single_le_sum (f := fun γ => plateauAt m (dilation m⁻¹ γ) g)
            (fun γ _ => plateauAt_nonneg _ _ _) hγ
  have hΘ0 : ∀ g : Heis l, heisDist 1 g ≤ ρ → plateauSum m S g ≠ 0 := fun g hg =>
    (lt_of_lt_of_le one_pos (hΘ g hg)).ne'
  have hv : ∀ γ ∈ S, ∀ γ' ∈ S,
      heisDist (dilation m⁻¹ γ) (dilation m⁻¹ γ') ≤ ‖F (dilation m⁻¹ γ) - F (dilation m⁻¹ γ')‖ ∧
      ‖F (dilation m⁻¹ γ) - F (dilation m⁻¹ γ')‖ ≤
        A₀ * heisDist (dilation m⁻¹ γ) (dilation m⁻¹ γ') := fun γ hγ γ' hγ' =>
    hF ⟨γ, (hS γ hγ).1⟩ ⟨γ', (hS γ' hγ').1⟩ (hS γ hγ).2 (hS γ' hγ').2
  have hcard : ∀ g : Heis l,
      ((S.filter fun γ => heisDist (dilation m⁻¹ γ) g < sR / m).card : ℝ) ≤ N₀ := by
    intro g
    refine card_dilated_lattice_le hl hsR.le hm' g _ fun γ hγ => ?_
    obtain ⟨hγS, hγd⟩ := Finset.mem_filter.1 hγ
    refine ⟨(hS γ hγS).1, ?_⟩
    rw [div_eq_mul_inv] at hγd
    exact hγd.le
  have hθ0 : ∀ g γ, ¬ heisDist (dilation m⁻¹ γ) g < sR / m →
      plateauAt m (dilation m⁻¹ γ) g = 0 := fun g γ h => by
    by_contra hne
    exact h (heisDist_lt_of_plateauAt_ne_zero hl hm hne)
  have hdθ0 : ∀ g γ, ¬ heisDist (dilation m⁻¹ γ) g < sR / m →
      horizontalDeriv (plateauAt m (dilation m⁻¹ γ)) g = 0 := fun g γ h =>
    horizontalDeriv_plateauAt_eq_zero hl hm (not_lt.1 h)
  have hclose : ∀ g : Heis l, ∀ γ₀ ∈ S, heisDist (dilation m⁻¹ γ₀) g ≤ cR / m →
      ∀ γ ∈ S, heisDist (dilation m⁻¹ γ) g < sR / m →
        ‖F (dilation m⁻¹ γ) - F (dilation m⁻¹ γ₀)‖ ≤ B / m := by
    intro g γ₀ hγ₀ hd₀ γ hγ hd
    refine (hv γ hγ γ₀ hγ₀).2.trans ?_
    have h1 := heisDist_triangle hl (dilation m⁻¹ γ) g (dilation m⁻¹ γ₀)
    rw [heisDist_comm g] at h1
    have h2 : heisDist (dilation m⁻¹ γ) (dilation m⁻¹ γ₀) ≤ (sR + cR) / m := by
      rw [add_div]
      linarith
    calc A₀ * heisDist (dilation m⁻¹ γ) (dilation m⁻¹ γ₀) ≤ A₀ * ((sR + cR) / m) :=
          mul_le_mul_of_nonneg_left h2 hA₀
      _ = B / m := by rw [mul_div_assoc]
  refine ⟨S, partitionFunction m S, fun γ => F (dilation m⁻¹ γ),
    fun g hg γ => differentiableAt_coordRep_partitionFunction (hΘ0 g hg) γ, ?_, ?_⟩
  · intro g hg p
    obtain ⟨γ₀, hγ₀, hd₀⟩ := hnear g hg
    set Dψ : Heis l → ℝ := fun γ => horizontalDeriv (partitionFunction m S γ) g p
    show ‖∑ γ ∈ S, Dψ γ • F (dilation m⁻¹ γ)‖ ≤ _
    have hsum0 : ∑ γ ∈ S, Dψ γ = 0 := sum_horizontalDeriv_partitionFunction (hΘ0 g hg) p
    have hrw : ∑ γ ∈ S, Dψ γ • F (dilation m⁻¹ γ) =
        ∑ γ ∈ S, Dψ γ • (F (dilation m⁻¹ γ) - F (dilation m⁻¹ γ₀)) := by
      simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hsum0, zero_smul,
        sub_zero]
    have hdθ : ∀ γ, |horizontalDeriv (plateauAt m (dilation m⁻¹ γ)) g p| ≤
        m * Lθ * horizNorm p := fun γ => hLθ m hm _ g p
    have hDΘ : |∑ γ' ∈ S, horizontalDeriv (plateauAt m (dilation m⁻¹ γ')) g p| ≤
        N₀ * (m * Lθ * horizNorm p) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ γ' ∈ S, |horizontalDeriv (plateauAt m (dilation m⁻¹ γ')) g p| ≤
            ∑ γ' ∈ S, if heisDist (dilation m⁻¹ γ') g < sR / m then m * Lθ * horizNorm p
              else 0 := Finset.sum_le_sum fun γ' _ => by
            split_ifs with h
            · exact hdθ γ'
            · simp [hdθ0 g γ' h]
        _ = ((S.filter fun γ => heisDist (dilation m⁻¹ γ) g < sR / m).card : ℝ) *
            (m * Lθ * horizNorm p) := by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        _ ≤ N₀ * (m * Lθ * horizNorm p) :=
            mul_le_mul_of_nonneg_right (hcard g) (by have := horizNorm_nonneg p; positivity)
    have hDψ : ∀ γ, |Dψ γ| ≤ (1 + N₀) * (m * Lθ * horizNorm p) := fun γ => by
      show |horizontalDeriv (partitionFunction m S γ) g p| ≤ _
      rw [horizontalDeriv_partitionFunction (hΘ0 g hg)]
      refine (abs_quotient_deriv_le (hΘ g hg) (plateauAt_nonneg _ _ _)
        (plateauAt_le_one _ _ _)).trans ?_
      linarith [hdθ γ]
    have hDψ0 : ∀ γ, ¬ heisDist (dilation m⁻¹ γ) g < sR / m → Dψ γ = 0 := fun γ h => by
      show horizontalDeriv (partitionFunction m S γ) g p = 0
      rw [horizontalDeriv_partitionFunction (hΘ0 g hg), hdθ0 g γ h, hθ0 g γ h,
        zero_apply, zero_mul, zero_mul, sub_zero, zero_div]
    rw [hrw]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ γ ∈ S, ‖Dψ γ • (F (dilation m⁻¹ γ) - F (dilation m⁻¹ γ₀))‖ ≤
          ∑ γ ∈ S, if heisDist (dilation m⁻¹ γ) g < sR / m then
            (1 + N₀) * (m * Lθ * horizNorm p) * (B / m) else 0 :=
          Finset.sum_le_sum fun γ hγ => by
          rw [norm_smul, Real.norm_eq_abs]
          split_ifs with h
          · exact mul_le_mul (hDψ γ) (hclose g γ₀ hγ₀ hd₀ γ hγ h) (norm_nonneg _)
              (by have := horizNorm_nonneg p; positivity)
          · simp [hDψ0 γ h]
      _ = ((S.filter fun γ => heisDist (dilation m⁻¹ γ) g < sR / m).card : ℝ) *
          ((1 + N₀) * (m * Lθ * horizNorm p) * (B / m)) := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      _ ≤ N₀ * ((1 + N₀) * (m * Lθ * horizNorm p) * (B / m)) :=
          mul_le_mul_of_nonneg_right (hcard g) (by have := horizNorm_nonneg p; positivity)
      _ = N₀ * ((1 + N₀) * Lθ) * B * horizNorm p := by
          field_simp
      _ ≤ max A₀ (N₀ * ((1 + N₀) * Lθ) * B) * horizNorm p :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (horizNorm_nonneg p)
  · have hval : ∀ g : Heis l, heisDist 1 g ≤ ρ → ∀ γ₀ ∈ S, heisDist (dilation m⁻¹ γ₀) g ≤ cR / m →
        ‖∑ γ ∈ S, partitionFunction m S γ g • F (dilation m⁻¹ γ) - F (dilation m⁻¹ γ₀)‖ ≤
          B / m := by
      intro g hg γ₀ hγ₀ hd₀
      have hsum := sum_partitionFunction (hΘ0 g hg)
      have hrw : ∑ γ ∈ S, partitionFunction m S γ g • F (dilation m⁻¹ γ) -
          F (dilation m⁻¹ γ₀) = ∑ γ ∈ S, partitionFunction m S γ g •
            (F (dilation m⁻¹ γ) - F (dilation m⁻¹ γ₀)) := by
        simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hsum, one_smul]
      have hψ0 : ∀ γ, 0 ≤ partitionFunction m S γ g := fun γ =>
        div_nonneg (plateauAt_nonneg _ _ _) (lt_of_lt_of_le one_pos (hΘ g hg)).le
      rw [hrw]
      refine (norm_sum_le _ _).trans ?_
      calc ∑ γ ∈ S, ‖partitionFunction m S γ g • (F (dilation m⁻¹ γ) - F (dilation m⁻¹ γ₀))‖ ≤
            ∑ γ ∈ S, partitionFunction m S γ g * (B / m) :=
            Finset.sum_le_sum fun γ hγ => by
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hψ0 γ)]
            by_cases h : heisDist (dilation m⁻¹ γ) g < sR / m
            · exact mul_le_mul_of_nonneg_left (hclose g γ₀ hγ₀ hd₀ γ hγ h) (hψ0 γ)
            · have h0 : partitionFunction m S γ g = 0 := by
                unfold partitionFunction
                rw [hθ0 g γ h, zero_div]
              simp [h0]
        _ = B / m := by rw [← Finset.sum_mul, hsum, one_mul]
    intro g h hg hh
    obtain ⟨γg, hγg, hdg⟩ := hnear g hg
    obtain ⟨γh, hγh, hdh⟩ := hnear h hh
    have e1 := hval g hg γg hγg hdg
    have e2 := hval h hh γh hγh hdh
    set fg := ∑ γ ∈ S, partitionFunction m S γ g • F (dilation m⁻¹ γ)
    set fh := ∑ γ ∈ S, partitionFunction m S γ h • F (dilation m⁻¹ γ)
    have hlow := (hv γg hγg γh hγh).1
    have hup := (hv γg hγg γh hγh).2
    have t1 := heisDist_triangle hl g (dilation m⁻¹ γg) h
    have t2 := heisDist_triangle hl (dilation m⁻¹ γg) (dilation m⁻¹ γh) h
    have t3 := heisDist_triangle hl (dilation m⁻¹ γg) g (dilation m⁻¹ γh)
    have t4 := heisDist_triangle hl g h (dilation m⁻¹ γh)
    rw [heisDist_comm h (dilation m⁻¹ γh)] at t4
    rw [heisDist_comm g (dilation m⁻¹ γg)] at t1
    have n1 : ‖F (dilation m⁻¹ γg) - F (dilation m⁻¹ γh)‖ ≤ ‖fg - fh‖ + 2 * (B / m) := by
      have := norm_sub_le_norm_sub_add_norm_sub (F (dilation m⁻¹ γg)) fg
        (F (dilation m⁻¹ γh))
      have := norm_sub_le_norm_sub_add_norm_sub fg fh (F (dilation m⁻¹ γh))
      rw [norm_sub_rev] at e1
      linarith
    have n2 : ‖fg - fh‖ ≤ ‖F (dilation m⁻¹ γg) - F (dilation m⁻¹ γh)‖ + 2 * (B / m) := by
      have := norm_sub_le_norm_sub_add_norm_sub fg (F (dilation m⁻¹ γg)) fh
      have := norm_sub_le_norm_sub_add_norm_sub (F (dilation m⁻¹ γg))
        (F (dilation m⁻¹ γh)) fh
      rw [norm_sub_rev] at e2
      linarith
    have hcm : 0 ≤ cR / m := by positivity
    have hA : 2 * (B + (A₀ + 1) * cR) / m = 2 * (B / m) + 2 * (A₀ + 1) * (cR / m) := by
      ring
    have hL := le_max_left A₀ (N₀ * ((1 + N₀) * Lθ) * B)
    have hD0 := heisDist_nonneg g h
    refine ⟨?_, ?_⟩
    · rw [hA]
      nlinarith [mul_nonneg hA₀ hcm]
    · rw [hA]
      have h5 : A₀ * heisDist (dilation m⁻¹ γg) (dilation m⁻¹ γh) ≤
          A₀ * (heisDist g h + 2 * (cR / m)) := by
        refine mul_le_mul_of_nonneg_left ?_ hA₀
        linarith
      nlinarith [mul_le_mul_of_nonneg_right hL hD0, mul_nonneg hA₀ hcm]

end

end B0197
