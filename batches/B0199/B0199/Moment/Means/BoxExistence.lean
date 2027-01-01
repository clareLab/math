module

public import B0199.Moment.Means.BoxAssembly

@[expose] public section

noncomputable section

namespace B0199.Moment.Means

open B0198.Arithmetic B0198.Twists B0199.Cyclic B0199.Moment B0199.Moment.Cube B0198.Sums
open NumberField B0199.Moment.Algebra Filter Topology

def LabelUniverseWeight : Prop :=
  ∀ (D : Datum) (d : LowDatum D) (R m : ℕ), 1 ≤ R → 3 ≤ m → ∃ Cc : ℝ, ∀ᶠ H : ℝ in atTop,
    ∀ J : Finset (Triple D d m), (∀ j ∈ J, j.1.H = H ∧ j.1.R = R ∧ ∃ t, GoodLift R H j t) →
      ∃ (T : (j : Triple D d m) → Finset (j.1.StrictLabel (m - 1))) (n : Triple D d m → ℕ),
        (∀ j, (T j).card ≤ D.p ^ n j) ∧
        (∀ j t, BaseFixed j.1 j.2.1 j.2.2 t → ∀ ℓ', LiftRealised j.1 j.2.2 t ℓ' → ℓ' ∈ T j) ∧
        ∑ j ∈ J, (∑ f : Fin (n j + 1) → Option (T j), |expansionWeight D.p f|) *
          paddedCard j.1 ≤ sc D H * Real.exp (Cc * (1 + Real.log (Real.log H)) ^ 3)

variable {D : Datum} {d : LowDatum D} {m : ℕ}

theorem tendsto_badRatio (hFM : Main.FirstMomentBoundsP) (hm : 3 ≤ m) (R : ℕ) :
    Tendsto (fun H => badFactor D m R H *
      ({χ | χ ∈ charSample D.p D.L (enlargedSet D) H ∧ χ ∉ Good D m H}.ncard : ℝ) / sc D H)
      atTop (𝓝 0) := by
  set k := Fintype.card (Position m)
  obtain ⟨C, hC⟩ := ((hFM.2 D).1 m hm).2 (k + 1)
  set A : ℝ := |(regConst D).1| ^ k * Fintype.card (Position m → ZMod D.p) * R * C
  have hlim : Tendsto (fun H : ℝ => A * (Real.log (Real.log H))⁻¹) atTop (𝓝 0) := by
    have := (tendsto_inv_atTop_zero.comp tendsto_loglog).const_mul A
    rwa [mul_zero] at this
  refine squeeze_zero' ?_ ?_ hlim
  · filter_upwards [eventually_gt_atTop 1, tendsto_loglog.eventually_ge_atTop 0] with H hH hb
    unfold badFactor
    exact div_nonneg (mul_nonneg (by positivity) (Nat.cast_nonneg _)) (sc_pos H hH).le
  · filter_upwards [hC, eventually_gt_atTop 1, tendsto_loglog.eventually_gt_atTop 0]
      with H hCH hH hb
    have hsc := sc_pos (D := D) H hH
    set b := Real.log (Real.log H)
    set N := ({χ | χ ∈ charSample D.p D.L (enlargedSet D) H ∧ χ ∉ Good D m H}.ncard : ℝ)
    have hN : N * b ^ k ≤ C * sc D H / b := by
      rw [le_div_iff₀ hb, mul_assoc, ← pow_succ]
      exact hCH
    rw [div_le_iff₀ hsc]
    unfold badFactor
    have e : (|(regConst D).1| * b) ^ k * (Fintype.card (Position m → ZMod D.p) : ℝ) * R * N =
        |(regConst D).1| ^ k * Fintype.card (Position m → ZMod D.p) * R * (N * b ^ k) := by
      rw [mul_pow]; ring
    rw [e]
    calc |(regConst D).1| ^ k * (Fintype.card (Position m → ZMod D.p) : ℝ) * R * (N * b ^ k)
        ≤ |(regConst D).1| ^ k * Fintype.card (Position m → ZMod D.p) * R * (C * sc D H / b) :=
          mul_le_mul_of_nonneg_left hN (by positivity)
      _ = A * b⁻¹ * sc D H := by rw [div_eq_mul_inv]; ring

theorem inactive_card_le (htame : Local.TameGeneratorP) (hES : Arith.EnlargedSetSpec)
    (hsec : ∀ (D : Datum) (d : LowDatum D), IsSectionData d (sectionData d))
    (hCF : Arith.CharacterFibres) {R : ℕ} {H : ℝ} (hb : 0 ≤ Real.log (Real.log H))
    {j : Triple D d m} {t : ActiveTuple m D.F} (h : GoodLift R H j t) :
    (j.1.inactive.card : ℝ) ≤ |(regConst D).1| * (1 + Real.log (Real.log H)) := by
  obtain ⟨hH, -, ⟨had, -, -, -, hreg, -⟩, -⟩ := h
  have hsub : (↑j.1.inactive : Set (PrimeIdeal D.F)) ⊆
      supportSet D.p D.L (enlargedSet D) (j.1.twistAt t) := by
    intro q hq
    have hq' : q ∈ supportSet D.p D.L (enlargedSet D) j.1.base := by
      rw [had.2.2.2]; exact hq
    have hinj : Function.Injective t := fun s s' e => Sum.inr_injective (had.2.2.1 e)
    have hb' : ∀ s, t s ∉ supportSet D.p D.L (enlargedSet D) j.1.base := by
      intro s hs
      rw [had.2.2.2] at hs
      exact Sum.inl_ne_inr (had.2.2.1 (a₁ := .inl ⟨t s, hs⟩) (a₂ := .inr s) rfl)
    rw [supportSet_twistAt htame hES hsec j.1 t (isAllowedTuple_of_admissible had) hinj
      had.2.1 hb']
    exact Or.inl hq'
  have h1 := Set.ncard_le_ncard hsub (support_finite hCF hES _)
  rw [Set.ncard_coe_finset] at h1
  rw [hH] at hreg
  calc (j.1.inactive.card : ℝ) ≤ (supportSet D.p D.L (enlargedSet D) (j.1.twistAt t)).ncard :=
        by exact_mod_cast h1
    _ ≤ (regConst D).1 * Real.log (Real.log H) := hreg.1
    _ ≤ |(regConst D).1| * Real.log (Real.log H) := mul_le_mul_of_nonneg_right (le_abs_self _) hb
    _ ≤ |(regConst D).1| * (1 + Real.log (Real.log H)) :=
        mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)

theorem boxDecomposition_exists_of (htame : Local.TameGeneratorP) (hES : Arith.EnlargedSetSpec)
    (hsec : ∀ (D : Datum) (d : LowDatum D), IsSectionData d (sectionData d))
    (hfacts : StrictLabelFactsP) (hPT : PowerTruncation) (hCF : Arith.CharacterFibres)
    (hFM : Main.FirstMomentBoundsP) (hU : LabelUniverseWeight) :
    ∀ (D : Datum) (d : LowDatum D) (R m : ℕ), 1 ≤ R → 3 ≤ m →
      (-1 : ℤˣ) ^ m = levelSign D d.lattice → ∀ (c₀ : (ZMod D.p)ˣ)
      (F₀ : B0198.Cohomology.RelativeGroup (localL D.F D.L) →+ B0198.Cohomology.Circle),
      Local.RelationErrorCharacter D c₀ F₀ → ∀ c : ZMod D.p, c ≠ 0 →
      ∃ C₀ Cc : ℝ, ∃ ε : ℝ → ℝ, Tendsto ε atTop (𝓝 0) ∧
        ∀ᶠ H in atTop, BoxDecomposition d R m F₀ c C₀ Cc (ε H) H := by
  intro D d R m hR hm _ _ F₀ _ c _
  obtain ⟨Cc, hCc⟩ := hU D d R m hR hm
  refine ⟨|(regConst D).1|, Cc, _, tendsto_badRatio (D := D) hFM hm R, ?_⟩
  filter_upwards [hCc, eventually_gt_atTop 1, tendsto_loglog.eventually_ge_atTop 0]
    with H hUH hH hb
  obtain ⟨J, hJ, hgood⟩ := good_sum_eq hFM hfacts.2.2.2.2.1 hfacts.1 R H hm
    (fun χ τ => toComplex (c.val • phaseValueP d χ m F₀ τ))
  obtain ⟨T, n, hT, hTmem, hsize⟩ := hUH J hJ
  refine boxDecomposition_of_universes htame hES hsec hfacts hPT hCF hm R H hH hb
    |(regConst D).1| Cc F₀ c J (fun j hj => ⟨(hJ j hj).1, (hJ j hj).2.1, ?_⟩) hgood T n hT hTmem
    hsize
  obtain ⟨t, ht⟩ := (hJ j hj).2.2
  exact inactive_card_le htame hES hsec hCF hb ht

end B0199.Moment.Means
