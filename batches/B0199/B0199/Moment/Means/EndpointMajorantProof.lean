module

public import B0199.Moment.Means.MajorantEstimates
public import B0199.Moment.Means.PhaseLimit
public import B0199.Moment.Means.EndpointAssembly

@[expose] public section

noncomputable section

namespace B0199.Moment.Means

open B0198.Arithmetic B0198.Twists B0199.Cyclic B0199.Moment B0199.Moment.Cube B0198.Sums
open NumberField Finset Filter Topology
open B0198.Moment.Means (vertex flips majorant_mono majorant_of_rows)

set_option maxHeartbeats 1600000 in
theorem endpointMajorant_of (hrect : Arith.GaloisRectangleP) (hbig : Arith.EnlargedSetSpec)
    (hbd : Arith.PrefixFieldBoundsP) (htame : Local.TameGeneratorP)
    (hsec : ∀ (D : Datum) (d : LowDatum D), IsSectionData d (sectionData d))
    (hζ : Main.ZetaSpec) (hunif : Main.UniformiserSpec) (hlat : Main.LowLatticesSpec)
    (hcol : Main.LowColumnsSpec) (hsep : Algebra.SeparatingElement) : EndpointMajorant := by
  classical
  intro D d m hm _
  obtain ⟨n, Cd, J, K₀, hn1, hCd, hK₀, hmaj⟩ :=
    derivative_majorant hrect hbd htame hζ hbig hlat hcol hunif hsec hsep d m hm
  have hf1 : (1 : ℝ) ≤ (Module.finrank ℚ D.F : ℝ) := by
    exact_mod_cast (Module.finrank_pos : 0 < Module.finrank ℚ D.F)
  set f : ℝ := (Module.finrank ℚ D.F : ℝ) with hfdef
  set C₀ : ℝ := ((n * (1 + 2 * (3 * (m - 2) + 1 + 2 ^ (m - 2))) : ℕ) : ℝ) with hC₀def
  set M : ℝ := 20 * ((n : ℝ) + 1) * (1 + C₀) with hMdef
  have hM0 : 0 ≤ M := by positivity
  set KS : ℝ := (Ideal.absNorm (Ideal.span {(D.p : 𝓞 D.F)}) : ℝ) ^ 2 *
    ∏ q ∈ enlargedSet D, primeNorm q with hKS
  set NJ : ℝ := ((2 ^ (m - 2) * J : ℕ) : ℝ) + 1 with hNJ
  have hNJ0 : 0 < NJ := by positivity
  set c' : ℝ := Cd * (1 + 3 * (m - 2 : ℕ) * Real.log 2) + Real.log 2 with hc'
  set cb : ℝ := 3 * (m - 2 : ℕ) * Cd with hcb
  have hcb0 : 0 ≤ cb := by positivity
  set Cx : ℝ := 2 * (1 + |Real.log NJ| + |KS| + |Real.log (2 * K₀ * 2 ^ n)| + n) with hCx
  set Cy : ℝ := 4 * (1 + |Real.log (2 * K₀)| + |M * c'| + M * (cb + 1) + 1) with hCy
  filter_upwards [tendsto_loglog.eventually_ge_atTop 2,
    tendsto_loglog.eventually (eventually_le_exp_rpow (α := 0.35) (β := 0.72) (by norm_num)
      (by norm_num) (2 * Cx)),
    tendsto_loglog.eventually (eventually_le_exp_rpow (α := 0.76) (β := 0.84) (by norm_num)
      (by norm_num) (2 * Cy)),
    tendsto_loglog.eventually (eventually_le_exp_rpow (α := 0.45) (β := 0.72) (by norm_num)
      (by norm_num) 1)] with H hb2 hx hy hYA
  intro fr spec w x y z hfr hfirst hγ hw hxy hzy hxz
  subst hfr
  set b := Real.log (Real.log fr.H) with hbdef
  have hb1 : 1 < b := by linarith
  have hb0 : 0 < b := by linarith
  by_cases hcells : 0 ≤ fr.recordA.1 ∧ 0 ≤ fr.recordB.1 ∧ ∀ i, 0 ≤ (fr.prefixRecords i).1
  swap
  · have h0 : ∀ a b', derivative fr.prefixAxes (fun x' a b => restrictedValue (endpointCutoff fr x'
      y a b)
        (endpointPhase fr spec w (endpointControl fr (endpointVector fr spec (posA m))
          fr.recordA) x' y a b)) x z a b' = 0 := by
      intro a b'
      refine (derivative_restrictedPhase fr spec w x z y a b').trans (dite_eq_right ?_)
      rintro ⟨hR, hC, -⟩
      apply hcells
      obtain ⟨P₀, P₁, e, hx', -, hae, -, -⟩ := hR fun _ => false
      obtain ⟨-, -, e', -, -, hbe, -, -⟩ := hC fun _ => false
      rw [vertex_false] at hx'
      exact ⟨nonneg_cell_of_candP (mem_candP_of_padding hae),
        nonneg_cell_of_candP (mem_candP_of_padding hbe),
        fun i => nonneg_cell_of_candP (prefixPrimes_mem hx' i)⟩
    refine majorant_mono (majorant_of_rows (∅ : Finset fr.axisA.carrier)
      (fun a b' _ => h0 a b') (fun a b' => by rw [h0]; simp)) ?_
    rw [card_empty, Nat.cast_zero, zero_div]
    exact (Real.exp_pos _).le
  obtain ⟨hA0, hB0, hP0⟩ := hcells
  obtain ⟨-, ⟨hlevA1, hlevA2⟩, ⟨hlevB1, hlevB2⟩⟩ := firstEligible_levels hfirst
  have hlevP : ∀ i, cellLevel fr.H (fr.prefixRecords i).1 < b ^ (0.45 : ℝ) :=
    prefix_level_lt hfirst hb1.le
  set e35 := Real.exp (b ^ (0.35 : ℝ)) with he35def
  set e45 := Real.exp (b ^ (0.45 : ℝ)) with he45def
  set e72 := Real.exp (b ^ (0.72 : ℝ)) with he72def
  set e76 := Real.exp (b ^ (0.76 : ℝ)) with he76def
  set e84 := Real.exp (b ^ (0.84 : ℝ)) with he84def
  set e90 := Real.exp (b ^ (0.9 : ℝ)) with he90def
  have r3576 : b ^ (0.35 : ℝ) ≤ b ^ (0.76 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hb1.le (by norm_num)
  have r4576 : b ^ (0.45 : ℝ) ≤ b ^ (0.76 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hb1.le (by norm_num)
  have he35 : 1 ≤ e35 := Real.one_le_exp (Real.rpow_nonneg hb0.le _)
  have he3576 : e35 ≤ e76 := Real.exp_le_exp.mpr r3576
  have he4576 : e45 ≤ e76 := Real.exp_le_exp.mpr r4576
  have he72 : 1 ≤ e72 := Real.one_le_exp (Real.rpow_nonneg hb0.le _)
  have he84 : 1 ≤ e84 := Real.one_le_exp (Real.rpow_nonneg hb0.le _)
  have hcA : cellNormAt fr.H fr.recordA.1 = Real.exp (Real.exp (cellLevel fr.H fr.recordA.1)) :=
    cellNormAt_eq_exp hb0 hA0
  have hcB : cellNormAt fr.H fr.recordB.1 = Real.exp (Real.exp (cellLevel fr.H fr.recordB.1)) :=
    cellNormAt_eq_exp hb0 hB0
  set A := cellNormAt fr.H (fr.recordA.1 + 1) with hAdef
  set B := cellNormAt fr.H fr.recordB.1 with hBdef
  set Y := 2 * Real.exp e45 with hYdef
  have hAlow : Real.exp e72 ≤ A := by
    calc Real.exp e72 ≤ Real.exp (Real.exp (cellLevel fr.H fr.recordA.1)) :=
          Real.exp_le_exp.mpr (Real.exp_le_exp.mpr hlevA1)
      _ = cellNormAt fr.H fr.recordA.1 := hcA.symm
      _ ≤ A := cellNormAt_mono fr.H (by omega)
  have hAup : A ≤ 2 * Real.exp e76 := by
    calc A ≤ 2 * cellNormAt fr.H fr.recordA.1 := cellNormAt_succ_le fr.H _
      _ = 2 * Real.exp (Real.exp (cellLevel fr.H fr.recordA.1)) := by rw [hcA]
      _ ≤ 2 * Real.exp e76 := by
          gcongr
          exact Real.exp_le_exp.mpr hlevA2.le
  have hBeq : Real.log B = Real.exp (cellLevel fr.H fr.recordB.1) := by rw [hcB, Real.log_exp]
  have hlogBlow : e84 ≤ Real.log B := by rw [hBeq]; exact Real.exp_le_exp.mpr hlevB1
  have hlogBup : Real.log B ≤ e90 := by rw [hBeq]; exact Real.exp_le_exp.mpr hlevB2.le
  have hA2 : 2 ≤ A := by linarith [Real.add_one_le_exp e72]
  have hBpos : 0 < B := cellNormAt_pos _ _
  have hBexp : Real.exp e84 ≤ B := by
    calc Real.exp e84 ≤ Real.exp (Real.log B) := Real.exp_le_exp.mpr hlogBlow
      _ = B := Real.exp_log hBpos
  have hB2 : 2 ≤ B := by linarith [Real.add_one_le_exp e84]
  have hαeq : (Fintype.card fr.axisA.carrier : ℝ) = paddedLength D fr.H fr.recordA.1 := by
    show ((Fintype.card (Fin (paddedLength D fr.H fr.recordA.1)) : ℕ) : ℝ) = _
    rw [Fintype.card_fin]
  have hβeq : (Fintype.card fr.axisB.carrier : ℝ) = paddedLength D fr.H fr.recordB.1 := by
    show ((Fintype.card (Fin (paddedLength D fr.H fr.recordB.1)) : ℕ) : ℝ) = _
    rw [Fintype.card_fin]
  have hαlow : 2 * f * A ≤ (Fintype.card fr.axisA.carrier : ℝ) := by
    rw [hαeq]
    exact le_paddedLength D fr.H fr.recordA.1
  have hαup : (Fintype.card fr.axisA.carrier : ℝ) ≤ 2 * f * A + 1 := by
    rw [hαeq]
    exact paddedLength_le D fr.H fr.recordA.1
  have hβlow : 2 * f * cellNormAt fr.H (fr.recordB.1 + 1) ≤
      (Fintype.card fr.axisB.carrier : ℝ) := by
    rw [hβeq]
    exact le_paddedLength D fr.H fr.recordB.1
  have hβup : (Fintype.card fr.axisB.carrier : ℝ) ≤
      2 * f * cellNormAt fr.H (fr.recordB.1 + 1) + 1 := by
    rw [hβeq]
    exact paddedLength_le D fr.H fr.recordB.1
  have hcB1 : B ≤ cellNormAt fr.H (fr.recordB.1 + 1) := cellNormAt_mono fr.H (by omega)
  have hcB2 : cellNormAt fr.H (fr.recordB.1 + 1) ≤ 2 * B := cellNormAt_succ_le fr.H _
  have hαA : A ≤ (Fintype.card fr.axisA.carrier : ℝ) :=
    (le_mul_of_one_le_left (by linarith) (by linarith)).trans hαlow
  have hβB : B ≤ (Fintype.card fr.axisB.carrier : ℝ) :=
    hcB1.trans ((le_mul_of_one_le_left (cellNormAt_pos _ _).le (by linarith)).trans hβlow)
  have hfA : 0 ≤ f * A := mul_nonneg (by linarith) (by linarith)
  have hfB : 0 ≤ f * B := mul_nonneg (by linarith) (by linarith)
  have hα : (Fintype.card fr.axisA.carrier : ℝ) ≤ (4 * f + 1) * A := by
    have e : (4 * f + 1) * A = 4 * (f * A) + A := by ring
    have e' : 2 * f * A = 2 * (f * A) := by ring
    rw [e]
    rw [e'] at hαup
    linarith
  have hβ : (Fintype.card fr.axisB.carrier : ℝ) ≤ (4 * f + 1) * B := by
    have h1 : 2 * f * cellNormAt fr.H (fr.recordB.1 + 1) ≤ 2 * f * (2 * B) :=
      mul_le_mul_of_nonneg_left hcB2 (by linarith)
    have e : (4 * f + 1) * B = 4 * (f * B) + B := by ring
    have e' : 2 * f * (2 * B) = 4 * (f * B) := by ring
    rw [e]
    rw [e'] at h1
    linarith
  have hCx1 : 1 ≤ Cx / 2 := by
    have := abs_nonneg (Real.log NJ)
    have := abs_nonneg KS
    have := abs_nonneg (Real.log (2 * K₀ * 2 ^ n))
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    linarith
  have hCx0 : 0 ≤ Cx := by linarith
  have hx' : Cx * (1 + b + (e35 + 1)) ≤ e72 := by
    have h1 : Cx * (1 + b + (e35 + 1)) ≤ Cx * (2 * (1 + b + e35)) :=
      mul_le_mul_of_nonneg_left (by linarith) hCx0
    have h2 : Cx * (2 * (1 + b + e35)) = 2 * Cx * (1 + b + e35) := by ring
    linarith
  have hS : KS ≤ A := by
    have h1 : |KS| ≤ Cx := by
      have := abs_nonneg (Real.log NJ)
      have := abs_nonneg (Real.log (2 * K₀ * 2 ^ n))
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg _
      linarith
    have h2 : Cx ≤ Cx * (1 + b + (e35 + 1)) := le_mul_of_one_le_right hCx0 (by linarith)
    have h3 : e72 ≤ Real.exp e72 := by linarith [Real.add_one_le_exp e72]
    linarith [le_abs_self KS]
  have hY1 : 1 ≤ Y := by linarith [Real.one_le_exp (show (0 : ℝ) ≤ e45 by positivity)]
  have hlogY : Real.log Y = Real.log 2 + e45 := by
    rw [hYdef, Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
  have hYA' : Y ≤ A := by
    have hl2 : Real.log 2 < 1 := (Real.log_lt_iff_lt_exp (by norm_num)).mpr
      (by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)])
    have hlt : Real.log 2 + e45 ≤ e72 := by linarith
    calc Y = Real.exp (Real.log 2 + e45) := by
          rw [Real.exp_add, Real.exp_log (by norm_num)]
      _ ≤ Real.exp e72 := Real.exp_le_exp.mpr hlt
      _ ≤ A := hAlow
  have hnP : ∀ i, ∀ q ∈ candP D m fr.H (fr.prefixRecords i), primeNorm q ≤ Y := by
    intro i q hq
    have h1 := (candP_bounds hq).2
    have h2 := cellNormAt_succ_le fr.H (fr.prefixRecords i).1
    rw [cellNormAt_eq_exp hb0 (hP0 i)] at h2
    have h3 : Real.exp (Real.exp (cellLevel fr.H (fr.prefixRecords i).1)) ≤ Real.exp e45 :=
      Real.exp_le_exp.mpr (Real.exp_le_exp.mpr (hlevP i).le)
    linarith
  have hnA : ∀ q ∈ candP D m fr.H fr.recordA, primeNorm q ≤ 2 * A :=
    fun q hq => by linarith [(candP_bounds hq).2]
  have hnB : ∀ q ∈ candP D m fr.H fr.recordB, primeNorm q ∈ Set.Icc B (2 * B) :=
    fun q hq => ⟨(candP_bounds hq).1, by linarith [(candP_bounds hq).2]⟩
  have key := hmaj fr spec w x y z A B Y hb1 hfirst hγ hw hxy hzy hxz hA2 hB2 hY1 hYA' hS hnP hnA
    hnB hα hβ
  refine majorant_mono key ?_
  have he : (0 : ℝ) ≤ e35 + 1 := by linarith
  have hCn : (n : ℝ) ≤ Cx / 2 := by
    have := abs_nonneg (Real.log NJ)
    have := abs_nonneg KS
    have := abs_nonneg (Real.log (2 * K₀ * 2 ^ n))
    linarith
  have hCl : |Real.log (2 * K₀ * 2 ^ n)| ≤ Cx / 2 := by
    have := abs_nonneg (Real.log NJ)
    have := abs_nonneg KS
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    linarith
  have hx₂ : 2 * (Cx / 2) * (1 + b + (e35 + 1)) ≤ e72 := by
    rw [show 2 * (Cx / 2) = Cx by ring]
    exact hx'
  have h₁ := first_term_le n hK₀ hb1.le he (by linarith) hlogBup hAlow hCx1 hCn hCl hx₂
  have hΔA : 0 < Real.exp (Cd * (1 + 3 * (m - 2 : ℕ) * Real.log Y)) * A := by positivity
  have hlogA : Real.log A ≤ Real.log 2 + e76 := by
    have := Real.log_le_log (by linarith) hAup
    rwa [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at this
  have hlogΔA : Real.log (Real.exp (Cd * (1 + 3 * (m - 2 : ℕ) * Real.log Y)) * A) ≤
      c' + (cb + 1) * (e76 + 1) := by
    rw [Real.log_mul (Real.exp_pos _).ne' (by linarith), Real.log_exp, hlogY, hc', hcb]
    have ht0 : (0 : ℝ) ≤ ((m - 2 : ℕ) : ℝ) := Nat.cast_nonneg _
    have h1 : 3 * ((m - 2 : ℕ) : ℝ) * Cd * e45 ≤ 3 * ((m - 2 : ℕ) : ℝ) * Cd * (e76 + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    calc Cd * (1 + 3 * ((m - 2 : ℕ) : ℝ) * (Real.log 2 + e45)) + Real.log A
        = (Cd * (1 + 3 * ((m - 2 : ℕ) : ℝ) * Real.log 2) + Real.log 2) +
          3 * ((m - 2 : ℕ) : ℝ) * Cd * e45 + (Real.log A - Real.log 2) := by ring
      _ ≤ (Cd * (1 + 3 * ((m - 2 : ℕ) : ℝ) * Real.log 2) + Real.log 2) +
          3 * ((m - 2 : ℕ) : ℝ) * Cd * (e76 + 1) + (e76 + 1) := by linarith
      _ = _ := by ring
  have hCu : |Real.log (2 * K₀)| + |M * c'| ≤ Cy / 4 := by
    have : (0 : ℝ) ≤ M * (cb + 1) := by positivity
    linarith
  have hCw : M * (cb + 1) + 1 ≤ Cy / 4 := by
    have := abs_nonneg (Real.log (2 * K₀))
    have := abs_nonneg (M * c')
    linarith
  have hCy0 : 0 ≤ Cy := by
    have := abs_nonneg (Real.log (2 * K₀))
    have := abs_nonneg (M * c')
    have : (0 : ℝ) ≤ M * (cb + 1) := by positivity
    linarith
  have hy' : 4 * (Cy / 4) * (1 + b + (e76 + 1)) ≤ e84 := by
    rw [show 4 * (Cy / 4) = Cy by ring]
    have he76 : (0 : ℝ) ≤ e76 := by positivity
    have h1 : Cy * (1 + b + (e76 + 1)) ≤ Cy * (2 * (1 + b + e76)) :=
      mul_le_mul_of_nonneg_left (by linarith) hCy0
    have h2 : Cy * (2 * (1 + b + e76)) = 2 * Cy * (1 + b + e76) := by ring
    linarith
  have h₂ := second_term_le (M := M) (e := e35 + 1) (e₁ := e76 + 1) hK₀ hΔA hBpos hM0 hb0.le
    (by positivity) (by linarith) hlogΔA hlogBlow hCu hCw hy'
  have hrect := rectangle_term_le n C₀ hK₀ (by linarith) (by linarith) (Real.exp_pos _) hαA hβB
    h₁ h₂
  have hanc1 : ((2 ^ (m - 2) * J : ℕ) : ℝ) / (Fintype.card fr.axisA.carrier : ℝ) ≤
      NJ / (Fintype.card fr.axisA.carrier : ℝ) :=
    div_le_div_of_nonneg_right (by rw [hNJ]; linarith) (by positivity)
  have hNJC : |Real.log NJ| ≤ Cx := by
    have := abs_nonneg KS
    have := abs_nonneg (Real.log (2 * K₀ * 2 ^ n))
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    linarith
  have hanc2 := base_term_le hNJ0 hAlow hαA hNJC (by linarith) hb0.le he hx'
  have hfin : 2 * Real.exp (-(e35 + 1)) ≤ Real.exp (-e35) := by
    rw [show -(e35 + 1) = -e35 + -1 by ring, Real.exp_add]
    have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
    have h2 : Real.exp (-1) * Real.exp 1 = 1 := by rw [← Real.exp_add]; norm_num
    have h3 : Real.exp (-1) * 2 ≤ 1 := by
      have := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-1)).le
      rwa [h2] at this
    calc 2 * (Real.exp (-e35) * Real.exp (-1)) = Real.exp (-e35) * (Real.exp (-1) * 2) := by
          ring
      _ ≤ Real.exp (-e35) * 1 := mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le
      _ = Real.exp (-e35) := mul_one _
  calc _ ≤ (Real.exp (-(e35 + 1)) / 2 + Real.exp (-(e35 + 1)) / 2) + Real.exp (-(e35 + 1)) :=
        add_le_add hrect (hanc1.trans hanc2)
    _ ≤ Real.exp (-e35) := by linarith

end B0199.Moment.Means
