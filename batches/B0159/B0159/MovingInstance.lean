module

public import B0159.Completion
public import B0159.FixedFactor
public import B0159.FactorDegree
public import SelbergOrthogonality.TwistPrimitive.MovingMain
public import SelbergOrthogonality.Artin.MovingLocal
public import SelbergOrthogonality.Artin.MovingTwo
public import SelbergOrthogonality.Artin.MovingFields
public import SelbergOrthogonality.Artin.MovingBridge

@[expose] public section

noncomputable section

namespace B0159

open Complex Filter Set MeasureTheory Selberg Selberg.Reflection Selberg.Reflection.Data B0072

def TwoSampling (m δ ε₀ κ₀ : ℝ) : Prop :=
  ∀ (Y : Set (Nat.Primes → ℝ)) (γ : (Nat.Primes → ℝ) → ℤ → ℝ)
    (Φ Φ' : (Nat.Primes → ℝ) → ℝ → ℝ) (c₀ κ : ℝ), 0 ≤ κ → κ ≤ κ₀ →
    (∀ y ∈ Y, ∀ t, HasDerivAt (Φ y) (Φ' y t) t) →
    (∀ y ∈ Y, ∀ n : ℤ, Φ y (γ y n) = c₀ + n * Real.pi) →
    (∀ᶠ T : ℕ in atTop, ∀ y ∈ Y, ∀ t ∈ Icc ((T : ℝ) / 4) (4 * T),
      (m / 2 - κ) * Real.log T ≤ Φ' y t ∧ Φ' y t ≤ (m / 2 + κ) * Real.log T) →
    ∀ᶠ T : ℕ in atTop, ∀ y ∈ Y, ∀ a : ℤ, γ y a ∈ Icc ((T : ℝ) - 1) (2 * T + 1) →
      ∀ x, |x - γ y a| ≤ 1 / T → ∀ J : Finset ℤ,
        (∀ n ∈ J, γ y n ∈ Icc ((T : ℝ) / 2) (3 * T)) →
        ∑ n ∈ J, |Artin.Profile.ph m δ ((γ y n - x) * Real.log T) -
          ((if n = a then 1 else 0) - (if n = a + 1 then 1 else 0))| ≤ ε₀

theorem exists_profile {m : ℝ} (hm : 0 < m) :
    ∃ δ Cφ κ₀ ε₀ r : ℝ, 0 < δ ∧ δ ≤ m / 6 ∧
      (∀ x, |Artin.Profile.ph m δ x| ≤ Cφ / (1 + x ^ 2)) ∧ 0 < κ₀ ∧ κ₀ ≤ m / 4 ∧
      TwoSampling m δ ε₀ κ₀ ∧ ε₀ * (8 * (Explicit.Lam 0 + 1)) ≤ 1 ∧
      0 < r ∧ r ≤ 1 / 100 ∧ r < κ₀ ∧ 2 * r < δ := by
  have hL := Explicit.Lam_nonneg 0
  have hε : 0 < 1 / (8 * (Explicit.Lam 0 + 1)) := by positivity
  obtain ⟨δ, hδ, hδm, Cφ, hCφ, κ₀, hκ₀, hκ₀m, htwo⟩ := Artin.Profile.two_field.{0} hm hε
  have hmin : 0 < min (1 / 100) (min κ₀ (δ / 2)) := lt_min (by norm_num) (lt_min hκ₀ (by linarith))
  have h1 := min_le_left (1 / 100 : ℝ) (min κ₀ (δ / 2))
  have h2 := min_le_right (1 / 100 : ℝ) (min κ₀ (δ / 2))
  have h3 := min_le_left κ₀ (δ / 2)
  have h4 := min_le_right κ₀ (δ / 2)
  refine ⟨δ, Cφ, κ₀, _, min (1 / 100) (min κ₀ (δ / 2)) / 2, hδ, hδm, hCφ, hκ₀, hκ₀m,
    fun Y γ Φ Φ' c₀ κ => htwo Y γ Φ Φ' c₀ κ, ?_, by linarith, by linarith, by linarith,
    by linarith⟩
  rw [div_mul_cancel₀ _ (by positivity)]

lemma half_eq : ((1 / 2 : ℝ) : ℂ) = 1 / 2 := by push_cast; ring

namespace Setup

variable {n : ℕ} {lam : ℝ} (S : Setup n lam)

def gammaFactor : GammaFactor := powerGammaFactor n lam S.L S.L_pos S.lam_pos

theorem gammaFactor_eq (y : Nat.Primes → ℝ) : (S.aux y).gammaFactor = S.gammaFactor := rfl

theorem analyticOrderAt_xi (y : Nat.Primes → ℝ) (s : ℂ) :
    analyticOrderAt (Explicit.xi S.gammaFactor.toArchimedean 2 (S.aux y).continuation) s =
      analyticOrderAt fixedFactor s + analyticOrderAt ((S.sol y).Lam ()) s := by
  rw [← S.gammaFactor_eq y, (S.aux y).xi_eq]
  exact analyticOrderAt_fun_mul (differentiable_fixedFactor.analyticAt s)
    (((S.sol y).Lam_entire ()).analyticAt s)

theorem hasFunctionalEquation_aux (y : Nat.Primes → ℝ) :
    Continuation (S.aux y).function S.gammaFactor.toArchimedean 2 (S.aux y).continuation := by
  rw [← S.gammaFactor_eq y]
  exact (hasFunctionalEquation_iff _ _ _ _).mp (S.aux y).hasFunctionalEquation

theorem two_lt_degree (hirr : Irrational lam) (y : Nat.Primes → ℝ) {b c : ArithmeticFunction ℂ}
    {Ab : Archimedean} {mb : ℕ} {gb : ℂ → ℂ} (hb : Selberg.SelbergClass b)
    (hc : Selberg.SelbergClass c) (hcb : Continuation b Ab mb gb)
    (hbc : (S.aux y).function = b * c) (hb1 : b ≠ 1) : 2 < Ab.degree := by
  have h := two_lt_degree_of_factor S.lam_pos hirr (S.aux y).function b c 2
    (S.aux y).continuation (S.aux y).differentiable_continuation
    (fun s hs => (S.aux y).lSeriesHasSum_function hs)
    (fun s hs h0 => by
      obtain ⟨j, -, hj⟩ := ((S.aux y).continuation_eq_zero_iff hs).mp h0
      exact ⟨j, hj⟩)
    ((selbergClass_iff b).mpr hb) ((selbergClass_iff c).mpr hc) hbc hb1
    (GammaFactor.ofArchimedean Ab) mb gb (hasFunctionalEquation_of_continuation hcb)
  exact h

end Setup

theorem exists_moving {n : ℕ} {lam : ℝ} (S : Setup n lam) (hirr : Irrational lam)
    (h3 : 3 < n * lam) {δ Cφ κ₀ ε₀ : ℝ} (hδ : 0 < δ) (hδm : δ ≤ (2 * n * lam - 2) / 6)
    (hCφ : ∀ x, |Artin.Profile.ph (2 * n * lam - 2) δ x| ≤ Cφ / (1 + x ^ 2)) (hκ₀ : 0 < κ₀)
    (hκ₀m : κ₀ ≤ (2 * n * lam - 2) / 4) (htwo : TwoSampling (2 * n * lam - 2) δ ε₀ κ₀)
    (hε₀ : ε₀ * (8 * (Explicit.Lam 0 + 1)) ≤ 1) (hrκ : S.P.r < κ₀) (hrδ : 2 * S.P.r < δ) :
    ∃ H : Explicit.Moving Nat.Primes, (∀ y, H.F y = (S.aux y).function) ∧
      (∀ y, H.g y = (S.aux y).continuation) ∧ ∀ y, H.γ y = (S.sol y).zeroOrd () := by
  set m : ℝ := 2 * n * lam - 2 with hmdef
  have hm : 0 < m := by rw [hmdef]; linarith
  set A := S.data with hA
  have hS : A.Small := S.small
  have hε0 : (0 : ℝ) < 1 / 4 := by norm_num
  have hεκ : (1 / 4 : ℝ) ≤ A.κ := S.quarter_le
  have hθ0 := A.P.θ_pos
  have hθ1 := A.P.θ_lt
  have hr0 := A.P.r_pos
  set θ := A.P.θ
  set r := A.P.r
  have hrδ' : 2 * r < δ := hrδ
  set b := m - δ with hbdef
  have hab : δ ≤ b := by linarith
  have hb0 : 0 ≤ b := by linarith
  have hαa : ∀ v, v ≤ δ → Artin.Profile.prof m δ v = 0 :=
    fun v hv => Artin.Profile.prof_zero hδ (Or.inl hv)
  have hαb : ∀ v, b ≤ v → Artin.Profile.prof m δ v = 0 :=
    fun v hv => Artin.Profile.prof_zero hδ (Or.inr hv)
  have hMα := Artin.Profile.norm_prof_le (δ := δ) hm
  have hα := Artin.Profile.prof_bump (m := m) hδ
  have hθb : θ * b ≤ b := by nlinarith
  have hθb0 : 0 ≤ θ * b := mul_nonneg hθ0.le hb0
  obtain ⟨N, hN⟩ := exists_nat_ge (θ * b + 2)
  have hN2 : 2 ≤ N := by exact_mod_cast (by linarith : (2 : ℝ) ≤ N)
  have hgap : (m - 2 * r) * θ - θ * b = θ * (δ - 2 * r) := by rw [hbdef]; ring
  have hgap0 : 0 < θ * (δ - 2 * r) := mul_pos hθ0 (by linarith)
  have hbE : 0 ≤ (m - 2 * r) * θ := mul_nonneg (by linarith) hθ0.le
  set ρ := min (1 / 2) (θ * (δ - 2 * r) / 2) with hρdef
  have hρ0 : 0 < ρ := lt_min (by norm_num) (by linarith)
  have hρh : ρ ≤ 1 / 2 := min_le_left _ _
  have hρg : ρ ≤ θ * (δ - 2 * r) / 2 := min_le_right _ _
  have hθd : θ * (δ - 2 * r) < 1 / 4 * (δ - 2 * r) :=
    mul_lt_mul_of_pos_right hθ1 (by linarith)
  have hρ1 : ρ < δ / 4 := by linarith
  have hρ2 : ρ < δ * θ := by nlinarith
  have hρ3 : ρ < (m - 2 * r) * θ - θ * b := by rw [hgap]; linarith
  have hρ4 : ρ < N - θ * b := by linarith
  have hph : phiL (Artin.Profile.prof m δ) = Artin.Profile.ph m δ :=
    funext fun x => Artin.Profile.lap_prof hm hδ x
  have hE : ∀ t, A.Γ.E () t ≤ S.CE * (2 + |t|) ^ (-((m - 2 * r) * θ)) := S.E_le
  have hℓ : ∀ t, A.Γ.ℓ () t ≤ Real.log S.L + Real.log (2 + |t|) := fun t => by
    change S.Γ.ℓ () t ≤ _
    rw [S.ℓ_eq, ← Real.log_mul S.L_pos.ne' (by positivity)]
    have hq : chars0.q () = 1 := rfl
    rw [hq, one_mul]
    have := S.L_pos
    exact Real.log_le_log (by positivity) (by nlinarith [abs_nonneg t,
      (by exact_mod_cast S.one_le : (1 : ℝ) ≤ S.L)])
  have hG : A.Γ.G () = gammaQuotient n lam S.L := funext fun s => S.G_eq s
  have hline : ∀ t : ℝ, |(deriv (A.Γ.G ()) (1 / 2 + pt 0 t) / A.Γ.G () (1 / 2 + pt 0 t)).re -
      m / 2 * Real.log (2 + |t|)| ≤ Real.log S.L + stripConstant n lam := fun t => by
    have hp : (1 / 2 + pt 0 t : ℂ) = 1 / 2 + (t : ℂ) * I := by simp [pt]
    rw [hG, hp, ← logDeriv_apply]
    have e : m / 2 = n * lam - 1 := by rw [hmdef]; ring
    rw [e]
    exact re_logDeriv_gammaQuotient_line (by exact_mod_cast S.one_le) S.lam_pos t
  have hup : ∀ t, (deriv (A.Γ.G ()) (1 / 2 + pt 0 t) / A.Γ.G () (1 / 2 + pt 0 t)).re ≤
      m / 2 * Real.log (2 + |t|) + (Real.log S.L + stripConstant n lam) :=
    fun t => by linarith [(abs_le.mp (hline t)).2]
  have hlow : ∀ t, m / 2 * Real.log (2 + |t|) - (Real.log S.L + stripConstant n lam) ≤
      (deriv (A.Γ.G ()) (1 / 2 + pt 0 t) / A.Γ.G () (1 / 2 + pt 0 t)).re :=
    fun t => by linarith [(abs_le.mp (hline t)).1]
  have hresp := ev_response A hS hε0 hεκ hα hδ hab hαa hαb hMα () hN2 hbE hE hℓ hρ1 hρ2 hρ3 hρ4
  rw [hph] at hresp
  have hK2 : Tendsto (fun K : ℝ => (2 : ℝ) ^ (K - b / 2)) atTop atTop :=
    (tendsto_rpow_atTop_of_base_gt_one 2 one_lt_two).comp
      (tendsto_atTop_add_const_right _ _ tendsto_id)
  obtain ⟨K, hK1, hK3⟩ := ((eventually_ge_atTop (b + 1)).and
    (hK2.eventually_ge_atTop (2 * (2 / m) * b / (1 / 4)))).exists
  have hcrude := ev_crude A hS hε0 hεκ hα hδ hab hαa hαb hMα () hN2 hbE hE hℓ
    (by linarith) (by linarith) (K := K) (by linarith)
  obtain ⟨C₁, -, hup', horig, hsp⟩ := solY_fields A hS hε0.le hεκ () hℓ hup hlow hrκ
    (by linarith)
  have htw := htwo univ (fun y => (S.sol y).zeroOrd ()) (fun y => (S.sol y).phase ())
    (fun y t => deriv ((S.sol y).phase ()) t) (A.Γ.c0 ()) κ₀ hκ₀.le le_rfl
    (fun y _ t => ((S.sol y).phase_differentiable () t).hasDerivAt)
    (fun y _ n => (S.sol y).phase_zeroOrd () n)
    (hsp.mono fun _ h y _ t ht => h y t ht)
  have hl : ∀ t : ℝ, 0 ≤ Real.log (2 + |t|) := fun t =>
    Real.log_nonneg (by linarith [abs_nonneg t])
  have hMne : ∃ c, fixedFactor c ≠ 0 := ⟨0, by rw [fixedFactor_zero]; exact one_ne_zero⟩
  refine ⟨{
    A := S.gammaFactor.toArchimedean
    F := fun y => (S.aux y).function
    g := fun y => (S.aux y).continuation
    mF := 2
    γ := fun y => (S.sol y).zeroOrd ()
    Φ := fun y => (S.sol y).phase ()
    Φ' := fun y t => deriv ((S.sol y).phase ()) t
    φ := Artin.Profile.ph m δ
    v := fun T Y => dir A.X () (Artin.Profile.prof m δ) (1 / 4) T Y
    S := fun T => Sp b T
    c₀ := A.Γ.c0 ()
    m := m
    κ := κ₀
    ε₀ := ε₀
    C := max C₁ Cφ
    c := 1 / 2
    K := K
    ρ := ρ
    sel := fun y _ => (selbergClass_iff _).mp (S.aux y).selbergClass_function
    ne_one := fun y _ => (S.aux y).function_ne_one
    cont := fun y _ => S.hasFunctionalEquation_aux y
    Mz := fixedFactor
    degM := 2
    ord_mov := fun y _ k => by
      rw [S.analyticOrderAt_xi y, half_eq, Sol.Lam_order_one _ ()
        (((S.sol y).Lam_zero_iff () _).mpr ⟨k, rfl⟩)]
    ord_fix := fun y _ s hs => by
      rw [S.analyticOrderAt_xi y]
      have h0 : (S.sol y).Lam () s ≠ 0 := by
        rw [Ne, Sol.Lam_zero_iff]
        rintro ⟨k, hk⟩
        exact hs k (by rw [half_eq]; exact hk)
      rw [analyticOrderAt_eq_zero.mpr (Or.inr h0), add_zero]
    Mz_diff := differentiable_fixedFactor
    Mz_ne := hMne
    Mz_line := fun _ h => re_eq_half_of_fixedFactor_eq_zero h
    Mz_rvm := fixedFactor_rvm
    Mz_count := fixedFactor_count
    Mz_summ := fixedFactor_summable
    small := ae_of_all _ fun y _ b c Ab _ _ _ gb _ hb hc hcb _ hbc hb1 _ hd =>
      absurd hd (not_le.mpr (S.two_lt_degree hirr y hb hc hcb hbc hb1))
    mono := fun y _ => (S.sol y).zeroOrd_strictMono ()
    meas := fun k => A.solY_zeroOrd_measurable hS hε0.le hεκ () k
    hasDeriv := fun y _ t => ((S.sol y).phase_differentiable () t).hasDerivAt
    phase := fun y _ k => (S.sol y).phase_zeroOrd () k
    c_pos := by norm_num
    lower := fun y _ t => (S.sol y).phase_deriv_ge_half () t
    upper := fun y _ t => (hup' y t).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hl t))
    origin := fun y _ => (horig y).trans (le_max_left _ _)
    m_pos := hm
    κ_nonneg := hκ₀.le
    κ_le := hκ₀m
    ρ_pos := hρ0
    ρ_le := by linarith
    K_nonneg := by linarith
    spacing := hsp.mono fun _ h y _ t ht => h y t ht
    supp := fun T Y p hp => dir_supp hαa hαb hp
    v_le := fun T Y p => dir_le_pow A.X () hαa hαb hε0 hMα (by linarith) hK3 T Y p
    card_le := ev_card hb0 (by linarith)
    response := hresp.mono fun _ h M Y σ y hy hy' hY _ => h M Y σ y hy hy' hY
    crude := hcrude.mono fun _ h M Y σ y hy hy' hY _ => h M Y σ y hy hy' hY
    φ_dec := fun x =>
      (hCφ x).trans (div_le_div_of_nonneg_right (le_max_right _ _) (by positivity))
    two := htw.mono fun _ h y _ n₀ hn x hx J hJ => h y (mem_univ _) n₀ hn x hx J hJ
    ε₀_le := hε₀ }, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

end B0159
