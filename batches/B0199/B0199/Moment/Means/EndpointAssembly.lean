module

public import B0199.Moment.Means.ColourCount
public import B0199.Moment.Means.ControlReduction

@[expose] public section

noncomputable section

namespace B0199.Moment.Means

open B0198.Arithmetic B0198.Twists B0199.Cyclic B0199.Moment B0199.Moment.Cube B0198.Sums
open NumberField Finset Filter

variable {D : Datum} {d : LowDatum D} {m : ℕ}

def EndpointMajorant : Prop :=
  ∀ (D : Datum) (d : LowDatum D) (m : ℕ), 3 ≤ m → (-1 : ℤˣ) ^ m = levelSign D d.lattice →
    ∀ᶠ H : ℝ in atTop, ∀ (fr : Shape D d m) (spec : fr.Specification) (w : ZMod D.p)
      (x y z : Points fr.prefixAxes), fr.H = H → fr.IsFirstEligible spec.column →
      (∀ s, fr.γ s ≠ 0) → w ≠ 0 → apart fr.prefixAxes x y → apart fr.prefixAxes z y →
      apart fr.prefixAxes x z →
      majorant (derivative fr.prefixAxes (fun x' a b => restrictedValue (endpointCutoff fr x' y a b)
          (endpointPhase fr spec w (endpointControl fr (endpointVector fr spec (posA m))
            fr.recordA) x' y a b)) x z)
        (Real.exp (-Real.exp (Real.log (Real.log H) ^ (0.35 : ℝ))))

theorem difference_zero : (l : List Axis) → (x y : Points l) →
    difference l (fun _ => 0) x y = 0
  | [], _, _ => rfl
  | _ :: l, (_, x), (_, y) => by
    show difference l (fun z => 0 * (starRingEnd ℂ) 0) x y = 0
    simp only [map_zero, mul_zero]
    exact difference_zero l x y

theorem weight_ne_zero (c : ZMod D.p) (hc : c ≠ 0) (u : (ZMod D.p)ˣ) :
    (-1 : ZMod D.p) ^ m * c * c₀ D u ≠ 0 := by
  have h2 : (2 : ZMod D.p) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod D.p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h'
    exact D.odd ((Nat.prime_dvd_prime_iff_eq D.prime.out Nat.prime_two).mp h')
  have hu : (u : ZMod D.p) ≠ 0 := Units.ne_zero u
  unfold c₀ c₁
  have : Fact (1 < D.p) := ⟨D.prime.out.one_lt⟩
  refine mul_ne_zero (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hc) ?_
  rw [mul_one]
  exact mul_ne_zero (neg_ne_zero.mpr h2) hu

theorem colour_card_bound (A X N Cs : ℕ) (t : ℕ) (C₀ b : ℝ) (hb : 0 ≤ b) (hX : 1 ≤ X)
    (n : ℕ) (hn : n ≤ A * X ^ N + 1) (inact sep : ℕ) (hN : N = sep + inact + 4 * t)
    (hsep : sep ≤ Cs * (1 + inact)) (hin : (inact : ℝ) ≤ C₀ * (1 + b)) :
    ((n * n : ℕ) : ℝ) ≤ Real.exp ((2 * Real.log (A + 1) + 2 * Real.log X * (Cs + 4 * t) +
      2 * Real.log X * (Cs + 1) * max C₀ 0) * (1 + b)) := by
  have hX0 : (0 : ℝ) < X := by exact_mod_cast hX
  have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have hXN : (1 : ℝ) ≤ (X : ℝ) ^ N := one_le_pow₀ hX1
  have hn' : (n : ℝ) ≤ (A + 1) * (X : ℝ) ^ N := by
    have : (n : ℝ) ≤ A * (X : ℝ) ^ N + 1 := by exact_mod_cast hn
    nlinarith
  have hA0 : (0 : ℝ) < A + 1 := by positivity
  have hlogX : 0 ≤ Real.log X := Real.log_nonneg hX1
  have hlogA : 0 ≤ Real.log (A + 1) := Real.log_nonneg (by linarith [(A.cast_nonneg : (0:ℝ) ≤ A)])
  have hNr : (N : ℝ) ≤ Cs + 4 * t + (Cs + 1) * max C₀ 0 * (1 + b) := by
    have hsep' : (sep : ℝ) ≤ Cs * (1 + inact) := by exact_mod_cast hsep
    have hin' : (inact : ℝ) ≤ max C₀ 0 * (1 + b) :=
      hin.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith))
    have hNc : (N : ℝ) = sep + inact + 4 * t := by rw [hN]; push_cast; ring
    have hCs : (0 : ℝ) ≤ Cs := Nat.cast_nonneg _
    nlinarith
  have e : ((A + 1 : ℝ)) ^ 2 * ((X : ℝ) ^ N) ^ 2 =
      Real.exp (2 * Real.log (A + 1) + 2 * N * Real.log X) := by
    rw [Real.exp_add, show 2 * Real.log (A + 1) = Real.log ((A + 1) ^ 2) by
      rw [Real.log_pow]; push_cast; ring, show (2 * N : ℝ) * Real.log X = Real.log ((X ^ N) ^ 2) by
      rw [Real.log_pow, Real.log_pow]; push_cast; ring, Real.exp_log (by positivity),
      Real.exp_log (by positivity)]
  calc ((n * n : ℕ) : ℝ) = (n : ℝ) * n := by push_cast; ring
    _ ≤ ((A + 1) * (X : ℝ) ^ N) * ((A + 1) * (X : ℝ) ^ N) :=
        mul_le_mul hn' hn' (Nat.cast_nonneg _) (by positivity)
    _ = ((A + 1 : ℝ)) ^ 2 * ((X : ℝ) ^ N) ^ 2 := by ring
    _ = Real.exp (2 * Real.log (A + 1) + 2 * N * Real.log X) := e
    _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        have h1 : 2 * (N : ℝ) * Real.log X ≤
            2 * Real.log X * (Cs + 4 * t) + 2 * Real.log X * (Cs + 1) * max C₀ 0 * (1 + b) := by
          nlinarith
        have h2 : 0 ≤ 2 * Real.log (A + 1) + 2 * Real.log X * (Cs + 4 * t) := by positivity
        nlinarith

theorem endpointControls_of (hLF : Arith.LocalCocycleFiniteness) (htame : Local.TameGeneratorP)
    (hζ : Main.ZetaSpec) (hbig : Arith.EnlargedSetSpec) (hlat : Main.LowLatticesSpec)
    (hsec : ∀ (D : Datum) (d : LowDatum D), IsSectionData d (sectionData d))
    (hunif : Main.UniformiserSpec) (hsepS : SeparatingSetSpec) (hpc : PrefixControlP)
    (hbd : Arith.PrefixFieldBoundsP) (hmaj : EndpointMajorant) : EndpointControls := by
  intro D d m hm hsign C₀
  have hfs := formScaleSpec_of hlat
  have hls := levelSignSpec_of hlat
  have hcomm := prefixForm_comm hfs hlat hls d.1.1.2 (by omega : 2 ≤ m) hsign
  obtain ⟨J, hJ⟩ := classBound_of hbd d m
  obtain ⟨Cs, hCs⟩ := hsepS D d
  set X := Nat.card (Xi D d.lattice (m - 2)) with hXdef
  set A := (J + 1) * oldCount d m with hAdef
  have : NeZero D.p := ⟨D.prime.out.ne_zero⟩
  have : Finite (Residue D d.lattice 1) := residue_finite D d.lattice ((hlat D).1 _ d.1.1.2)
  have hX : 1 ≤ X := Nat.one_le_iff_ne_zero.mpr (Nat.card_pos (α := Xi D d.lattice (m - 2))).ne'
  refine ⟨2 * Real.log (A + 1) + 2 * Real.log X * (Cs + 4 * (m - 2 : ℕ)) +
    2 * Real.log X * (Cs + 1) * max C₀ 0, ?_⟩
  filter_upwards [hmaj D d m hm hsign, tendsto_loglog.eventually_ge_atTop 0] with H hH hb
  intro fr spec u F₀ c hrel hc hfr hin hfirst
  have hC1 : 0 ≤ 2 * Real.log (A + 1) + 2 * Real.log X * (Cs + 4 * (m - 2 : ℕ)) +
      2 * Real.log X * (Cs + 1) * max C₀ 0 := by
    have hlogX : 0 ≤ Real.log X := Real.log_nonneg (by exact_mod_cast hX)
    have hlogA : 0 ≤ Real.log (A + 1) :=
      Real.log_nonneg (by linarith [(A.cast_nonneg : (0 : ℝ) ≤ A)])
    positivity
  by_cases hγ : ∀ s, fr.γ s ≠ 0
  · have := finite_endpointColour hLF hlat hfs hls hζ hcomm fr J
    let _ : Fintype (EndpointColour fr J) := Fintype.ofFinite _
    refine ⟨EndpointColour fr J, EndpointColour fr J, inferInstance, inferInstance, ⟨none⟩,
      ⟨none⟩, fun x y a => endpointColour fr (endpointVector fr spec (posA m)) fr.recordA J x y a,
      fun x y b => endpointColour fr (endpointVector fr spec (posB m)) fr.recordB J x y b,
      endpointControl fr (endpointVector fr spec (posA m)) fr.recordA, endpointCutoff fr,
      fun _ _ _ => Real.exp (-Real.exp (Real.log (Real.log H) ^ (0.35 : ℝ))), ?_, ?_,
      fun _ _ _ => (Real.exp_pos _).le, ?_, ?_⟩
    · rw [Fintype.card_prod, Fintype.card_eq_nat_card]
      have hcard := card_endpointColour_le hLF hlat hfs hls hζ hcomm fr J
      have h := colour_card_bound A X _ Cs (m - 2) C₀ _ hb hX _ hcard fr.inactive.card
        fr.separators.card rfl (hCs fr.inactive).2 hin
      exact_mod_cast h
    · intro x y a r b s t₀ t₁ hxy har hbs hca hcb h₀ h₁ hall
      exact endpoint_cube_control htame hζ hbig hlat hfs hls hsec hunif hpc hbd hm hsign fr spec
        (hCs fr.inactive).1 (hJ fr) hxy har hbs hca hcb h₀ h₁ hall
    · intro y x z hxy hzy hxz
      exact hH fr spec _ x y z hfr hfirst hγ (weight_ne_zero c hc u) hxy hzy hxz
    · rw [Finset.expect_const Finset.univ_nonempty, Finset.expect_const Finset.univ_nonempty,
        Finset.expect_const Finset.univ_nonempty]
  · refine ⟨Unit, Unit, inferInstance, inferInstance, ⟨()⟩, ⟨()⟩, fun _ _ _ => (),
      fun _ _ _ => (), fun _ _ _ _ => 0, fun _ _ _ _ => False, fun _ _ _ => 0, ?_, ?_,
      fun _ _ _ => le_rfl, ?_, ?_⟩
    · rw [Fintype.card_prod, Fintype.card_unit, Nat.cast_one]
      exact Real.one_le_exp (mul_nonneg hC1 (by linarith))
    · intro x y a r b s t₀ t₁ _ _ _ _ _ _ _ hall
      exact absurd (hall fun _ => false).1.2.1 hγ
    · intro y x z _ _ _ U V _ _
      have h0 : derivative fr.prefixAxes (fun x' a b => restrictedValue False
          (endpointPhase fr spec ((-1) ^ m * c * c₀ D u) (fun _ _ _ _ => 0) x' y a b)) x z =
          fun _ _ => 0 := by
        funext a b
        unfold derivative restrictedValue
        simp only [ite_false]
        exact difference_zero _ x z
      rw [h0]
      simp
    · simp only [Finset.expect_const Finset.univ_nonempty]
      exact (Real.exp_pos _).le

end B0199.Moment.Means
