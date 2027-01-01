module

public import B0198.Moment.Means.FrameMean
public import B0198.Moment.Means.CellLevels
public import B0198.Moment.Means.CompositumBounds
public import B0198.Moment.Means.ColourBound
public import B0198.Moment.Means.CubeMeanBound

@[expose] public section

noncomputable section

namespace B0198.Moment.Means

open B0198.Arithmetic B0198.Twists B0198.Moment B0198.Moment.Cube B0198.Sums NumberField
open B0198.RamifiedCharacters (Extension)
open Filter Topology

variable {D : Datum}

theorem le_mul_one_add {C b e u v w : ℝ} (hb : 0 ≤ b) (he : 0 ≤ e) (hu : u ≤ C) (hv : v ≤ C)
    (hw : w ≤ C) : u + v * b + w * e ≤ C * (1 + b + e) := by
  nlinarith [mul_le_mul_of_nonneg_right hv hb, mul_le_mul_of_nonneg_right hw he]

theorem rectangle_term_le {K₀ A B Δ α β : ℝ} (n : ℕ) (C₀ : ℝ) (hK₀ : 0 < K₀) (hA : 1 ≤ A)
    (hB : 1 ≤ B) (hΔ : 0 < Δ) (hα : A ≤ α) (hβ : B ≤ β) {e₁ e₂ : ℝ}
    (h₁ : K₀ * ((1 + Real.log B) ^ n / Real.sqrt A) ≤ e₁)
    (h₂ : K₀ * ((Δ * A) ^ (20 * (n + 1 : ℝ) * (1 + C₀)) / B ^ (1 / 4 : ℝ)) ≤ e₂) :
    rectangleBound K₀ A B Δ n C₀ / (α * β) ≤ e₁ + e₂ := by
  unfold rectangleBound
  have hAB : 0 < A * B := by positivity
  have hαβ : A * B ≤ α * β := mul_le_mul hα hβ (by linarith) (by linarith)
  have hnn : 0 ≤ K₀ * ((1 + Real.log B) ^ n / Real.sqrt A +
      (Δ * A) ^ (20 * (n + 1 : ℝ) * (1 + C₀)) / B ^ (1 / 4 : ℝ)) := by
    have hlog : 0 ≤ 1 + Real.log B := by linarith [Real.log_nonneg hB]
    refine mul_nonneg hK₀.le (add_nonneg ?_ ?_)
    · exact div_nonneg (pow_nonneg hlog n) (Real.sqrt_nonneg A)
    · exact div_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg (by linarith) _)
  rw [div_le_iff₀ (by linarith)]
  calc K₀ * A * B * ((1 + Real.log B) ^ n / Real.sqrt A +
        (Δ * A) ^ (20 * (n + 1 : ℝ) * (1 + C₀)) / B ^ (1 / 4 : ℝ))
      = (A * B) * (K₀ * ((1 + Real.log B) ^ n / Real.sqrt A +
        (Δ * A) ^ (20 * (n + 1 : ℝ) * (1 + C₀)) / B ^ (1 / 4 : ℝ))) := by ring
    _ ≤ (α * β) * (K₀ * ((1 + Real.log B) ^ n / Real.sqrt A +
        (Δ * A) ^ (20 * (n + 1 : ℝ) * (1 + C₀)) / B ^ (1 / 4 : ℝ))) :=
        mul_le_mul_of_nonneg_right hαβ hnn
    _ ≤ (e₁ + e₂) * (α * β) := by
        rw [mul_comm (α * β)]
        refine mul_le_mul_of_nonneg_right ?_ (by nlinarith)
        rw [mul_add]
        exact add_le_add h₁ h₂

theorem le_of_two_mul_le {f A α : ℝ} (hf : 1 ≤ f) (hA : 0 ≤ A) (h : 2 * f * A ≤ α) : A ≤ α := by
  nlinarith

theorem axis_le {f A α : ℝ} (hf : 1 ≤ f) (hA : 1 ≤ A) (h : α ≤ 2 * f * A + 1) :
    α ≤ (4 * f + 1) * A := by
  nlinarith

theorem axis_le_of_le_two {f B N β : ℝ} (hf : 1 ≤ f) (hB : 1 ≤ B) (hN : N ≤ 2 * B)
    (h : β ≤ 2 * f * N + 1) : β ≤ (4 * f + 1) * B := by
  nlinarith

theorem log_product_le {ca cb L e e' a : ℝ} (hcb : 0 ≤ cb) (hY : L = Real.log 2 + e)
    (he : e ≤ e') (ha : a ≤ Real.log 2 + e') :
    ca + cb * (L + 1) + a ≤ ca + cb * (Real.log 2 + 1) + Real.log 2 + (cb + 1) * e' := by
  subst hY
  nlinarith [mul_le_mul_of_nonneg_left he hcb]

theorem colour_exponent_le {LK cS cZ C LX b : ℝ} (hLK : 0 ≤ LK) (hcS : 0 ≤ cS) (hLX : 0 ≤ LX)
    (hb : 0 ≤ b) :
    2 * (LK + (cS + cZ * (C * (1 + b))) * LX) ≤ 2 * (LK + cS * LX + cZ * C * LX) * (1 + b) := by
  nlinarith [mul_nonneg hLK hb, mul_nonneg (mul_nonneg hcS hLX) hb]

theorem gap_le {L B' Cb b T : ℝ} (hb : 0 ≤ b) (hCb : 0 ≤ Cb) (hB' : B' ≤ Cb * (1 + b))
    (hT : (|L| + 3 * Cb) * (1 + b) ^ 2 ≤ T) : L + 3 * B' ≤ T := by
  have h1 : (1 : ℝ) + b ≤ (1 + b) ^ 2 := by nlinarith
  have h2 : (1 : ℝ) ≤ (1 + b) ^ 2 := by nlinarith
  have h3 : L ≤ |L| * (1 + b) ^ 2 :=
    (le_abs_self L).trans (le_mul_of_one_le_right (abs_nonneg L) h2)
  have h4 : Cb * (1 + b) ≤ Cb * (1 + b) ^ 2 := mul_le_mul_of_nonneg_left h1 hCb
  nlinarith

theorem exp_mul_exp_le {x y z : ℝ} (hx : 0 < x) (h : Real.log x + y ≤ z) :
    x * Real.exp y ≤ Real.exp z := by
  calc x * Real.exp y = Real.exp (Real.log x + y) := by rw [Real.exp_add, Real.exp_log hx]
    _ ≤ Real.exp z := Real.exp_le_exp.mpr h

theorem exp_half_form {y : ℝ} : Real.exp (-y + -Real.log 2) = Real.exp (-y) / 2 := by
  rw [Real.exp_add, Real.exp_neg (Real.log 2), Real.exp_log (by norm_num)]
  ring

theorem reference_term_le {N α A e e' C b : ℝ} (hN : 0 < N) (hA : Real.exp e' ≤ A) (hαA : A ≤ α)
    (hC : |Real.log N| ≤ C) (hC1 : 1 ≤ C) (hb : 0 ≤ b) (he : 0 ≤ e)
    (hx : C * (1 + b + e) ≤ e') : N / α ≤ Real.exp (-e) := by
  have hApos : 0 < A := lt_of_lt_of_le (Real.exp_pos _) hA
  have hαpos : 0 < α := lt_of_lt_of_le hApos hαA
  have hkey : Real.log N + -e' ≤ -e := by
    have h1 := le_mul_one_add (C := C) (b := b) (e := e) (u := |Real.log N|) (v := 0) (w := 1)
      hb he hC (by linarith) hC1
    linarith [le_abs_self (Real.log N)]
  have h1 := exp_mul_exp_le hN hkey
  rw [div_le_iff₀ hαpos]
  calc N = N * Real.exp (-e') * Real.exp e' := by
        rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    _ ≤ Real.exp (-e) * A := mul_le_mul h1 hA (Real.exp_pos _).le (Real.exp_pos _).le
    _ ≤ Real.exp (-e) * α := mul_le_mul_of_nonneg_left hαA (Real.exp_pos _).le

theorem first_term_le {K₀ A B b e e' C : ℝ} (n : ℕ) (hK₀ : 0 < K₀) (hb1 : 1 ≤ b) (he : 0 ≤ e)
    (hB1 : 1 ≤ B) (hlogB : Real.log B ≤ Real.exp (b ^ (0.9 : ℝ))) (hA : Real.exp e' ≤ A)
    (hC1 : 1 ≤ C) (hCn : (n : ℝ) ≤ C) (hCl : |Real.log (2 * K₀ * 2 ^ n)| ≤ C)
    (hx : 2 * C * (1 + b + e) ≤ e') :
    K₀ * ((1 + Real.log B) ^ n / Real.sqrt A) ≤ Real.exp (-e) / 2 := by
  have hb0 : 0 ≤ b := by linarith
  have he90 : 1 ≤ Real.exp (b ^ (0.9 : ℝ)) := Real.one_le_exp (Real.rpow_nonneg hb0 _)
  have r90 : b ^ (0.9 : ℝ) ≤ b := by
    calc b ^ (0.9 : ℝ) ≤ b ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hb1 (by norm_num)
      _ = b := Real.rpow_one b
  have hlog0 : 0 ≤ 1 + Real.log B := by linarith [Real.log_nonneg hB1]
  have hp1 : (1 + Real.log B) ^ n ≤ 2 ^ n * Real.exp (n * b) := by
    calc (1 + Real.log B) ^ n ≤ (2 * Real.exp (b ^ (0.9 : ℝ))) ^ n :=
          pow_le_pow_left₀ hlog0 (by linarith) n
      _ = 2 ^ n * Real.exp (n * b ^ (0.9 : ℝ)) := by rw [mul_pow, Real.exp_nat_mul]
      _ ≤ 2 ^ n * Real.exp (n * b) := by
          gcongr
  have hApos : 0 < A := lt_of_lt_of_le (Real.exp_pos _) hA
  have hsq : Real.exp (e' / 2) ≤ Real.sqrt A := by
    rw [Real.exp_half]
    exact Real.sqrt_le_sqrt hA
  have hkey : Real.log (K₀ * 2 ^ n) + (n * b + -(e' / 2)) ≤ -e + -Real.log 2 := by
    have h1 := le_mul_one_add (C := C) (b := b) (e := e) (u := |Real.log (2 * K₀ * 2 ^ n)|)
      (v := n) (w := 1) hb0 he hCl hCn hC1
    have e2 : Real.log (2 * K₀ * 2 ^ n) = Real.log 2 + Real.log (K₀ * 2 ^ n) := by
      rw [mul_assoc, Real.log_mul (by norm_num) (by positivity)]
    linarith [le_abs_self (Real.log (2 * K₀ * 2 ^ n))]
  have h2 := exp_mul_exp_le (show 0 < K₀ * 2 ^ n by positivity) hkey
  have hsqpos : 0 < Real.sqrt A := Real.sqrt_pos.mpr hApos
  calc K₀ * ((1 + Real.log B) ^ n / Real.sqrt A)
      ≤ K₀ * (2 ^ n * Real.exp (n * b) / Real.exp (e' / 2)) := by
        gcongr
    _ = K₀ * 2 ^ n * Real.exp (n * b + -(e' / 2)) := by
        rw [Real.exp_add, Real.exp_neg]
        field_simp
    _ ≤ Real.exp (-e + -Real.log 2) := h2
    _ = Real.exp (-e) / 2 := exp_half_form

theorem second_term_le {K₀ A B Δ M c' cb b e e₁ e₂ C : ℝ} (hK₀ : 0 < K₀) (hΔA : 0 < Δ * A)
    (hB : 0 < B) (hM0 : 0 ≤ M) (hb : 0 ≤ b) (he₁ : 0 ≤ e₁) (he : e ≤ e₁)
    (hlogΔA : Real.log (Δ * A) ≤ c' + (cb + 1) * e₁) (hlogB : e₂ ≤ Real.log B)
    (hCu : |Real.log (2 * K₀)| + |M * c'| ≤ C) (hCw : M * (cb + 1) + 1 ≤ C)
    (hy : 4 * C * (1 + b + e₁) ≤ e₂) :
    K₀ * ((Δ * A) ^ M / B ^ (1 / 4 : ℝ)) ≤ Real.exp (-e) / 2 := by
  have hkey : Real.log K₀ + (Real.log (Δ * A) * M - Real.log B * (1 / 4)) ≤
      -e + -Real.log 2 := by
    have hv : (0 : ℝ) ≤ C := by
      have := abs_nonneg (Real.log (2 * K₀))
      have := abs_nonneg (M * c')
      linarith
    have h1 := le_mul_one_add (C := C) (b := b) (e := e₁)
      (u := |Real.log (2 * K₀)| + |M * c'|) (v := 0) (w := M * (cb + 1) + 1) hb he₁ hCu hv hCw
    have h3 : Real.log (Δ * A) * M ≤ M * c' + M * (cb + 1) * e₁ := by
      calc Real.log (Δ * A) * M ≤ (c' + (cb + 1) * e₁) * M := mul_le_mul_of_nonneg_right hlogΔA hM0
        _ = M * c' + M * (cb + 1) * e₁ := by ring
    have e2 : Real.log (2 * K₀) = Real.log 2 + Real.log K₀ := Real.log_mul (by norm_num) hK₀.ne'
    have h4 : M * (cb + 1) * e₁ + e₁ = (M * (cb + 1) + 1) * e₁ := by ring
    linarith [le_abs_self (Real.log (2 * K₀)), le_abs_self (M * c')]
  have h2 := exp_mul_exp_le hK₀ hkey
  calc K₀ * ((Δ * A) ^ M / B ^ (1 / 4 : ℝ))
      = K₀ * Real.exp (Real.log (Δ * A) * M - Real.log B * (1 / 4)) := by
        rw [Real.rpow_def_of_pos hΔA, Real.rpow_def_of_pos hB, Real.exp_sub]
    _ ≤ Real.exp (-e + -Real.log 2) := h2
    _ = Real.exp (-e) / 2 := exp_half_form

set_option maxHeartbeats 1600000 in
open scoped Classical in
theorem frame_mean_bound (hrect : Arith.GaloisRectangleDyadic) (hsec : Local.SectionFamilies)
    (hbig : Arith.IsEnlargedAll) (htame : Local.TameGeneratorVanishing)
    (hpre : PrefixCocycleOfLiftsFixed) (hpf : Arith.PrefixFieldBounds) (hcube : CubePhase)
    (hcorner : MissingCornerClosure) (d : LowDatum D) {k : ℕ} (hk : 7 ≤ k) (C₀ : ℝ) :
    ∀ᶠ X : ℕ in atTop, ∀ (fr : CubeFrame D) (spec : Specification fr)
      (F₀ : B0198.Cohomology.RelativeGroup (localL D.F D.L) →+ B0198.Cohomology.Circle),
      fr.d = d → fr.k = k → fr.X = X → (fr.inactive.card : ℝ) ≤ C₀ * (1 + bOf X) →
      Function.Injective (fun i => (fr.prefixRecords i).1) →
      (∀ i, 0 ≤ (fr.prefixRecords i).1) → 0 ≤ fr.recordA.1 → 0 ≤ fr.recordB.1 →
      fr.IsFirstEligible spec.column → spec.lifts ≠ [] →
      IsHalfCountCharacter D.F D.L F₀ → B0198.Cohomology.Statements.RelativePhase →
      ‖mean fr.prefixAxes (specifiedPhase fr spec F₀)‖ ≤
        Real.exp (-Real.exp (bOf X ^ (0.35 : ℝ)) / 2 ^ (2 * k + 3)) := by
  set f : ℕ := Module.finrank ℚ D.F with hfdef
  have hf1 : (1 : ℝ) ≤ f := by exact_mod_cast (Module.finrank_pos : 0 < Module.finrank ℚ D.F)
  obtain ⟨n, ca, cb, hcb, hcomp⟩ := compositum_bounds hbig hsec hpf d hk
  set c : ℝ := 4 * f + 1 with hcdef
  have hc : 0 < c := by positivity
  obtain ⟨K₀, hK₀, hmean⟩ := frame_mean_decay (D := D) hrect hsec hbig htame hpre hpf hcube
    hcorner n c hc
  obtain ⟨J, hJ0, hJ⟩ := exists_classBound hbig hsec hpf d hk
  set LX : ℝ := |Real.log (Nat.card (Extension (PrefixRing D d.lattice k)))| with hLX
  set LK : ℝ := |Real.log ((J * Nat.card (UnramifiedCharacters D.L (enlargedSet D)) *
    ∏ p ∈ enlargedSet D, oldColourBound (Extension (PrefixRing D d.lattice k))
      (2 ^ (k + 2 ^ k * D.n) * Module.finrank D.F (residualField D d.lattice)) f p : ℕ) : ℝ)|
    with hLK
  set cS : ℝ := ((1 + Nat.card (tameCocycles d ∅) *
    Nat.card (B0198.RamifiedCharacters.powerClasses D.F 2 (enlargedSet D)) +
    2 * Fintype.card (InfinitePlace D.F) + 4 * k : ℕ) : ℝ) with hcS
  set cZ : ℝ := ((Nat.card (Residue D d.lattice 1) + 3 : ℕ) : ℝ) with hcZ
  have hLX0 : 0 ≤ LX := abs_nonneg _
  have hLK0 : 0 ≤ LK := abs_nonneg _
  have hcS0 : 0 ≤ cS := Nat.cast_nonneg _
  have hcZ0 : 0 ≤ cZ := Nat.cast_nonneg _
  set Cb : ℝ := 2 * (LK + cS * LX + cZ * |C₀| * LX) with hCb
  set A' : ℝ := 3 * k + 2 with hA'
  set Cg : ℝ := |Real.log (2 * A')| + 3 * Cb with hCg
  set C₀' : ℝ := (((3 * k + 2 ^ k + 1 + 1) * (n + 1) : ℕ) : ℝ) with hC₀'
  set M : ℝ := 20 * (n + 1 : ℝ) * (1 + C₀') with hM
  have hM0 : 0 ≤ M := by positivity
  set KS : ℝ := (Ideal.absNorm (Ideal.span {(2 : 𝓞 D.F)}) : ℝ) ^ 2 *
    ∏ p ∈ enlargedSet D, primeNorm p with hKS
  set c' : ℝ := ca + cb * (Real.log 2 + 1) + Real.log 2 with hc'
  set Cx : ℝ := 2 * (1 + |Real.log (2 ^ k * J)| + |KS| + |Real.log (2 * K₀ * 2 ^ n)| + n)
    with hCx
  set Cy : ℝ := 4 * (1 + |Real.log (2 * K₀)| + |M * c'| + M * (cb + 1) + 1) with hCy
  filter_upwards [tendsto_loglog_atTop.eventually_ge_atTop 2,
    eventually_loglog_le_exp_rpow (α := 0.35) (β := 0.72) (by norm_num) (by norm_num) Cx,
    eventually_loglog_le_exp_rpow (α := 0.76) (β := 0.84) (by norm_num) (by norm_num) Cy,
    eventually_exp_gap k Cg] with X hb2 hx hy hg
  intro fr spec F₀ hd hkk hX hz hinj hc0 hA0 hB0 hfirst hlifts hF₀ hrel
  subst hd hkk hX
  have hb2' : (2 : ℝ) ≤ bOf fr.X := hb2
  set b := bOf fr.X with hbdef
  have hb0 : 0 < b := by linarith
  have hb1 : (1 : ℝ) < b := by linarith
  obtain ⟨hlevP, hlevA1, hlevA2, hlevB1, hlevB2⟩ := firstEligible_levels hfirst hb1.le
  set cA := fr.recordA.1 with hcAdef
  set cB := fr.recordB.1 with hcBdef
  have r3545 : b ^ (0.35 : ℝ) ≤ b ^ (0.45 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hb1.le (by norm_num)
  have r4572 : b ^ (0.45 : ℝ) < b ^ (0.72 : ℝ) :=
    Real.rpow_lt_rpow_of_exponent_lt hb1 (by norm_num)
  have r4584 : b ^ (0.45 : ℝ) < b ^ (0.84 : ℝ) :=
    Real.rpow_lt_rpow_of_exponent_lt hb1 (by norm_num)
  have r4576 : b ^ (0.45 : ℝ) ≤ b ^ (0.76 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hb1.le (by norm_num)
  have r7684 : b ^ (0.76 : ℝ) < b ^ (0.84 : ℝ) :=
    Real.rpow_lt_rpow_of_exponent_lt hb1 (by norm_num)
  have r90 : b ^ (0.9 : ℝ) ≤ b := by
    calc b ^ (0.9 : ℝ) ≤ b ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hb1.le (by norm_num)
      _ = b := Real.rpow_one b
  have hr35 : 0 ≤ b ^ (0.35 : ℝ) := Real.rpow_nonneg hb0.le _
  set e35 := Real.exp (b ^ (0.35 : ℝ)) with he35def
  set e45 := Real.exp (b ^ (0.45 : ℝ)) with he45def
  set e72 := Real.exp (b ^ (0.72 : ℝ)) with he72def
  set e76 := Real.exp (b ^ (0.76 : ℝ)) with he76def
  set e84 := Real.exp (b ^ (0.84 : ℝ)) with he84def
  set e90 := Real.exp (b ^ (0.9 : ℝ)) with he90def
  have he35 : 1 ≤ e35 := Real.one_le_exp hr35
  have he3545 : e35 ≤ e45 := Real.exp_le_exp.mpr r3545
  have he4576 : e45 ≤ e76 := Real.exp_le_exp.mpr r4576
  have he72 : 1 ≤ e72 := Real.one_le_exp (by linarith)
  have he90 : 1 ≤ e90 := Real.one_le_exp (Real.rpow_nonneg hb0.le _)
  have hcA : cellNorm fr.X cA = Real.exp (Real.exp (cellLevel fr.X cA)) := cellNorm_eq_exp hb0 hA0
  have hcB : cellNorm fr.X cB = Real.exp (Real.exp (cellLevel fr.X cB)) := cellNorm_eq_exp hb0 hB0
  set A := cellNorm fr.X (cA + 1) with hAdef
  set B := cellNorm fr.X cB with hBdef
  have hAlow : Real.exp e72 ≤ A := by
    calc Real.exp e72 ≤ Real.exp (Real.exp (cellLevel fr.X cA)) :=
          Real.exp_le_exp.mpr (Real.exp_le_exp.mpr hlevA1)
      _ = cellNorm fr.X cA := hcA.symm
      _ ≤ A := cellNorm_mono fr.X (by omega)
  have hAup : A ≤ 2 * Real.exp e76 := by
    calc A ≤ 2 * cellNorm fr.X cA := cellNorm_succ_le hb0.le cA
      _ = 2 * Real.exp (Real.exp (cellLevel fr.X cA)) := by rw [hcA]
      _ ≤ 2 * Real.exp e76 := by
          gcongr
          exact Real.exp_le_exp.mpr hlevA2
  have hBeq : Real.log B = Real.exp (cellLevel fr.X cB) := by rw [hcB, Real.log_exp]
  have hlogBlow : e84 ≤ Real.log B := by rw [hBeq]; exact Real.exp_le_exp.mpr hlevB1
  have hlogBup : Real.log B ≤ e90 := by rw [hBeq]; exact Real.exp_le_exp.mpr hlevB2
  have hA2 : 2 ≤ A := by linarith [Real.add_one_le_exp e72]
  have hA1 : 1 ≤ A := by linarith
  have hBpos : 0 < B := cellNorm_pos fr.X cB
  have hBexp : Real.exp e84 ≤ B := by
    calc Real.exp e84 ≤ Real.exp (Real.log B) := Real.exp_le_exp.mpr hlogBlow
      _ = B := Real.exp_log hBpos
  have he84 : 1 ≤ e84 := Real.one_le_exp (Real.rpow_nonneg hb0.le _)
  have hB2 : 2 ≤ B := by linarith [Real.add_one_le_exp e84]
  have hB1 : 1 ≤ B := by linarith
  have hαeq : (Fintype.card fr.axisA.carrier : ℝ) = paddedLength D fr.X cA := by
    show ((Fintype.card (Fin (paddedLength D fr.X cA)) : ℕ) : ℝ) = _
    rw [Fintype.card_fin]
  have hβeq : (Fintype.card fr.axisB.carrier : ℝ) = paddedLength D fr.X cB := by
    show ((Fintype.card (Fin (paddedLength D fr.X cB)) : ℕ) : ℝ) = _
    rw [Fintype.card_fin]
  have hαlow : 2 * f * A ≤ (Fintype.card fr.axisA.carrier : ℝ) :=
    hαeq ▸ le_paddedLength D fr.X cA
  have hαup : (Fintype.card fr.axisA.carrier : ℝ) ≤ 2 * f * A + 1 :=
    hαeq ▸ paddedLength_le D fr.X cA
  have hβlow : 2 * f * cellNorm fr.X (cB + 1) ≤ (Fintype.card fr.axisB.carrier : ℝ) :=
    hβeq ▸ le_paddedLength D fr.X cB
  have hβup : (Fintype.card fr.axisB.carrier : ℝ) ≤ 2 * f * cellNorm fr.X (cB + 1) + 1 :=
    hβeq ▸ paddedLength_le D fr.X cB
  have hcB1 : B ≤ cellNorm fr.X (cB + 1) := cellNorm_mono fr.X (by omega)
  have hcB2 : cellNorm fr.X (cB + 1) ≤ 2 * B := cellNorm_succ_le hb0.le cB
  have hαA : A ≤ (Fintype.card fr.axisA.carrier : ℝ) := le_of_two_mul_le hf1 (by linarith) hαlow
  have hβB : B ≤ (Fintype.card fr.axisB.carrier : ℝ) :=
    hcB1.trans (le_of_two_mul_le hf1 (cellNorm_pos fr.X _).le hβlow)
  have hαpos : 0 < (Fintype.card fr.axisA.carrier : ℝ) := by linarith
  have hPA : ∀ i, (fr.prefixRecords i).1 < cA := fun i =>
    lt_of_cellLevel_lt hb0 hA0 (by linarith [(hlevP i).2])
  have hPB : ∀ i, (fr.prefixRecords i).1 < cB := fun i =>
    lt_of_cellLevel_lt hb0 hB0 (by linarith [(hlevP i).2])
  have hAB : cA < cB := lt_of_cellLevel_lt hb0 hB0 (by linarith)
  have hnP : ∀ i, ∀ p ∈ candidates D fr.k fr.X (fr.prefixRecords i), primeNorm p ≤ A := by
    intro i p hp
    have h1 := (cell_bounds hp).2
    have h2 := cellNorm_mono fr.X (show (fr.prefixRecords i).1 + 1 ≤ cA + 1 by
      have := hPA i
      omega)
    linarith
  have hnA : ∀ p ∈ candidates D fr.k fr.X fr.recordA, primeNorm p ≤ A := fun p hp =>
    (cell_bounds hp).2.le
  have hnB : ∀ p ∈ candidates D fr.k fr.X fr.recordB, primeNorm p ∈ Set.Icc B (2 * B) :=
    fun p hp => ⟨(cell_bounds hp).1, (cell_bounds hp).2.le.trans hcB2⟩
  have hCx1 : 1 ≤ Cx / 2 := by
    have := abs_nonneg (Real.log (2 ^ fr.k * J))
    have := abs_nonneg KS
    have := abs_nonneg (Real.log (2 * K₀ * 2 ^ n))
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    linarith
  have hS : KS ≤ A := by
    have h1 : |KS| ≤ Cx := by
      have := abs_nonneg (Real.log (2 ^ fr.k * J))
      have := abs_nonneg (Real.log (2 * K₀ * 2 ^ n))
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg _
      linarith
    have h2 : Cx ≤ Cx * (1 + b + e35) := le_mul_of_one_le_right (by linarith) (by linarith)
    have h3 : e72 ≤ Real.exp e72 := by linarith [Real.add_one_le_exp e72]
    linarith [le_abs_self KS]
  have hα : (Fintype.card fr.axisA.carrier : ℝ) ≤ c * A := axis_le hf1 hA1 hαup
  have hβc : (Fintype.card fr.axisB.carrier : ℝ) ≤ c * B := axis_le_of_le_two hf1 hB1 hcB2 hβup
  set Y : ℝ := 2 * Real.exp e45 with hYdef
  have hY : 1 ≤ Y := by linarith [Real.one_le_exp (show 0 ≤ e45 by positivity)]
  have hnormY : ∀ i, ∀ p ∈ candidates D fr.k fr.X (fr.prefixRecords i), primeNorm p ≤ Y := by
    intro i p hp
    refine (candidate_norm_le hp hb0 (hc0 i)).trans ?_
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (Real.exp_le_exp.mpr (hlevP i).2))
      (by norm_num)
  set Δ : ℝ := Real.exp (ca + cb * (Real.log Y + 1)) with hΔdef
  have hΔ0 : 0 < Δ := Real.exp_pos _
  have hT := hcomp fr rfl rfl Y hY hnormY
  have hlogY : Real.log Y = Real.log 2 + e45 := by
    rw [hYdef, Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
  set B' : ℝ := 2 * (LK + (cS + cZ * (|C₀| * (1 + b))) * LX) with hB'def
  have hB'0 : 0 ≤ B' := by positivity
  have hz' : (fr.inactive.card : ℝ) ≤ |C₀| * (1 + b) :=
    hz.trans (mul_le_mul_of_nonneg_right (le_abs_self C₀) (by linarith))
  have hweight : inverseSizeSum fr.prefixAxes + inverseSize fr.axisA.carrier +
      inverseSize fr.axisB.carrier ≤ (fr.k + 2) * Real.exp (-e35) :=
    frame_inverseSizeSum_le fr (b ^ (0.35 : ℝ)) hb0 hc0 (fun i => (hlevP i).1) hA0
    (by linarith) hB0 (by linarith)
  have hweightP : inverseSizeSum fr.prefixAxes ≤ fr.k * Real.exp (-e35) :=
    inverseSizeSum_prefixAxes_le fr (b ^ (0.35 : ℝ)) hb0 hc0 (fun i => (hlevP i).1)
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have habs1 := abs_nonneg (Real.log (2 ^ fr.k * J))
  have habs2 := abs_nonneg KS
  have habs3 := abs_nonneg (Real.log (2 * K₀ * 2 ^ n))
  have habs4 := abs_nonneg (Real.log (2 * K₀))
  have habs5 := abs_nonneg (M * c')
  have hMcb : 0 ≤ M * (cb + 1) := by positivity
  have hCxa : |Real.log (2 ^ fr.k * J)| ≤ Cx := by rw [hCx]; linarith
  have hCxb : 1 ≤ Cx := by rw [hCx]; linarith
  have hCxc : (n : ℝ) ≤ Cx / 2 := by rw [hCx]; linarith
  have hCxd : |Real.log (2 * K₀ * 2 ^ n)| ≤ Cx / 2 := by rw [hCx]; linarith
  have hCya : |Real.log (2 * K₀)| + |M * c'| ≤ Cy / 4 := by rw [hCy]; linarith
  have hCyb : M * (cb + 1) + 1 ≤ Cy / 4 := by rw [hCy]; linarith
  have hJ1 : (0 : ℝ) < 2 ^ fr.k * J := by positivity
  have hterm₂ : (2 ^ fr.k * J : ℝ) / Fintype.card fr.axisA.carrier ≤ Real.exp (-e35) :=
    reference_term_le hJ1 hAlow hαA hCxa hCxb hb0.le (by linarith) hx
  have h₁ : K₀ * ((1 + Real.log B) ^ n / Real.sqrt A) ≤ Real.exp (-e35) / 2 :=
    first_term_le n hK₀ hb1.le (by linarith) hB1 hlogBup hAlow (by linarith) hCxc hCxd
      (by linarith)
  have hlogA : Real.log A ≤ Real.log 2 + e76 := by
    have := Real.log_le_log (by linarith) hAup
    rwa [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at this
  have hlogΔA : Real.log (Δ * A) ≤ c' + (cb + 1) * e76 := by
    rw [Real.log_mul hΔ0.ne' (by linarith), hΔdef, Real.log_exp, hc']
    exact log_product_le hcb hlogY he4576 hlogA
  have h₂ : K₀ * ((Δ * A) ^ M / B ^ (1 / 4 : ℝ)) ≤ Real.exp (-e35) / 2 :=
    second_term_le hK₀ (by positivity) hBpos hM0 hb0.le (by positivity)
      (le_trans he3545 he4576) hlogΔA hlogBlow hCya hCyb (by linarith)
  have hrect := rectangle_term_le n C₀' hK₀ hA1 hB1 hΔ0 hαA hβB h₁ h₂
  have hKmean : rectangleBound K₀ A B Δ n C₀' /
        ((Fintype.card fr.axisA.carrier : ℝ) * Fintype.card fr.axisB.carrier) +
      (2 ^ fr.k * J : ℝ) / Fintype.card fr.axisA.carrier + 3 * inverseSizeSum fr.prefixAxes ≤
      A' * Real.exp (-e35) := by
    have e : (3 * (fr.k : ℝ) + 2) * Real.exp (-e35) =
        3 * ((fr.k : ℝ) * Real.exp (-e35)) + 2 * Real.exp (-e35) := by ring
    rw [hA', e]
    linarith
  have hweight' : inverseSizeSum fr.prefixAxes + inverseSize fr.axisA.carrier +
      inverseSize fr.axisB.carrier ≤ A' * Real.exp (-e35) := by
    refine hweight.trans ?_
    rw [hA']
    gcongr
    linarith
  have hcard' : (Nat.card (EndpointColour fr J (oldColourBound
      (Extension (PrefixRing D fr.d.lattice fr.k))
      (2 ^ (fr.k + 2 ^ fr.k * D.n) * Module.finrank D.F (residualField D fr.d.lattice))
      (Module.finrank ℚ D.F))) : ℝ) ^ 2 ≤ Real.exp B' := by
    have hcc := colour_count_le hbig htame fr J (oldColourBound
      (Extension (PrefixRing D fr.d.lattice fr.k))
      (2 ^ (fr.k + 2 ^ fr.k * D.n) * Module.finrank D.F (residualField D fr.d.lattice)) f)
    rw [← hLK, ← hcS, ← hcZ, ← hLX] at hcc
    refine hcc.trans (Real.exp_le_exp.mpr ?_)
    rw [hB'def]
    have h1 := mul_le_mul_of_nonneg_left hz' hcZ0
    have h2 := mul_le_mul_of_nonneg_right (add_le_add_left h1 cS) hLX0
    linarith
  have key := hmean fr spec F₀ J hJ0 hJ hk hfirst hlifts hF₀ hrel A B Δ A' e35 B' hA2 hB2
    hΔ0.le (by rw [hA']; linarith) (by linarith) hB'0 hinj
    (fun i => ⟨(hPA i).ne, (hPB i).ne⟩) hAB.ne hnP hnA hnB hS hα hβc
    (fun P f Rp hf hcand hRp hRc _ => by
      obtain ⟨h1, h2, h3⟩ := hT P f Rp hf hcand hRp hRc
      exact ⟨h1, h2, h3⟩) hcard' hKmean hweight'
  refine key.trans ?_
  have hA'pos : 0 < 2 * A' := by rw [hA']; positivity
  have hB'le : B' ≤ Cb * (1 + b) := by
    rw [hB'def, hCb]
    exact colour_exponent_le hLK0 hcS0 hLX0 hb0.le
  have hgap : Real.log (2 * A') + 3 * B' ≤ e35 / 2 ^ (2 * fr.k + 3) := by
    have hCb0 : 0 ≤ Cb := by positivity
    have h4 : Cg * (1 + b) ^ 2 ≤ e35 / 2 ^ (2 * fr.k + 3) := hg
    rw [hCg] at h4
    exact gap_le hb0.le hCb0 hB'le h4
  have hpow : (2 : ℝ) ^ (2 * fr.k + 3) = 2 * 2 ^ (2 * fr.k + 2) := by
    rw [show 2 * fr.k + 3 = (2 * fr.k + 2) + 1 by ring, pow_succ]
    ring
  have hP : (0 : ℝ) < 2 ^ (2 * fr.k + 2) := by positivity
  calc 2 * A' * Real.exp (3 * B') * Real.exp (-e35 / 2 ^ (2 * fr.k + 2))
      = 2 * A' * Real.exp (3 * B' + -e35 / 2 ^ (2 * fr.k + 2)) := by
        rw [Real.exp_add, mul_assoc]
    _ ≤ Real.exp (-e35 / 2 ^ (2 * fr.k + 3)) := by
        refine exp_mul_exp_le hA'pos ?_
        rw [hpow]
        have e : -e35 / (2 * 2 ^ (2 * fr.k + 2)) = e35 / (2 * 2 ^ (2 * fr.k + 2)) -
            e35 / 2 ^ (2 * fr.k + 2) := by
          field_simp
          ring
        rw [hpow] at hgap
        rw [e]
        have e2 : -e35 / 2 ^ (2 * fr.k + 2) = -(e35 / 2 ^ (2 * fr.k + 2)) := neg_div _ _
        linarith

end B0198.Moment.Means
