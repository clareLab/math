module

public import B0199.Moment.Main.MissingLabels
public import B0199.Moment.Main.FirstPairs
public import B0199.Moment.Main.FirstMomentReduction

@[expose] public section

noncomputable section

namespace B0199.Moment.Main

open B0198.Arithmetic B0198.Twists B0199.Cyclic B0199.Moment NumberField Filter Topology

open scoped Classical

def regularShapes {D : Datum} (Ks : List (IntermediateField D.F D.L)) (Is : List (ℝ → ℝ × ℝ))
    (C₀ w H : ℝ) : Set (PrimeIdeal D.F →₀ ZMod D.p) :=
  {g | RegularSet Ks Is C₀ w H ↑g.support}

def OffMatchingOnP : Prop :=
  ∀ (D : Datum) (d : LowDatum D) (Ks : List (IntermediateField D.F D.L))
    (Is : List (ℝ → ℝ × ℝ)) (C₀ w : ℝ), ∃ Dstar C : ℝ, ∀ᶠ H in atTop,
    ∀ a : PrimeIdeal D.F → Residue D d.lattice 1 → Prop,
      |∑ᶠ g ∈ lowShapes D H ∩ regularShapes Ks Is C₀ w H,
        ∑ᶠ zS ∈ {z | IsUnramifiedCocycle d z},
          offMatchingOn d H g.support g Dstar a zS /
            ∏ i : LargePosition H g.support, (kernelCard d i.1.1 : ℝ)| ≤
        C * sc D H * Real.exp (-Real.log (Real.log H))

variable {D : Datum}

theorem offMatchingSum_of_on (hon : OffMatchingOnP) : OffMatchingSumP := by
  intro D d
  obtain ⟨Dstar, C, hC⟩ := hon D d [] [] (regConst D).1 (regConst D).2
  refine ⟨Dstar, |C|, ?_⟩
  filter_upwards [hC, eventually_ge_atTop (Real.exp 1)] with H hH hH1
  have h := hH (fun _ _ => True)
  have e : lowShapes D H ∩ regularShapes ([] : List (IntermediateField D.F D.L)) []
      (regConst D).1 (regConst D).2 H = lowShapes D H := by
    refine Set.inter_eq_left.2 fun g hg => ?_
    obtain ⟨-, -, hreg, -⟩ := hg
    refine ⟨hreg.1, hreg.2.1, hreg.2.2.1, hreg.2.2.2.1, hreg.2.2.2.2.1, ?_⟩
    intro K hK
    simp at hK
  rw [e] at h
  simp only [offMatchingOn_true] at h
  have hH0 : 1 < H := lt_of_lt_of_le (by
    have := Real.add_one_le_exp (1 : ℝ)
    linarith) hH1
  have hsc := (sc_pos D hH0).le
  have hlog : 1 ≤ Real.log H := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    exact hH1
  have hb : 0 ≤ Real.log (Real.log H) := Real.log_nonneg hlog
  have hexp : Real.exp (-Real.log (Real.log H)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hexp0 := (Real.exp_pos (-Real.log (Real.log H))).le
  refine (le_abs_self _).trans (h.trans ?_)
  calc C * sc D H * Real.exp (-Real.log (Real.log H)) ≤
        |C| * sc D H * Real.exp (-Real.log (Real.log H)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C) hsc) hexp0
    _ ≤ |C| * sc D H * 1 :=
        mul_le_mul_of_nonneg_left hexp (mul_nonneg (abs_nonneg C) hsc)
    _ = |C| * sc D H := mul_one _

set_option linter.deprecated false in
theorem card_shapes_le (hwsc : Arith.WeightedSupportCounts) (hbig : Arith.EnlargedSetSpec)
    (D : Datum) : ∃ Cw : ℝ, ∀ H : ℝ, 3 ≤ H → ∀ Y : Finset (PrimeIdeal D.F →₀ ZMod D.p),
      (∀ g ∈ Y, g ∈ lowShapes D H) → (Y.card : ℝ) ≤ Cw * sc D H := by
  obtain ⟨Cw, -, hCw, -⟩ := hwsc D.p D.F D.L (enlargedSet D) (hbig D).2.1
  refine ⟨Cw, fun H hH3 Y hY => ?_⟩
  have h1 := Finset.card_eq_sum_card_image (fun g : PrimeIdeal D.F →₀ ZMod D.p => g.support) Y
  have h2 : ∀ P ∈ Y.image (fun g => g.support), ((Y.filter fun g => g.support = P).card : ℝ) ≤
      Arith.supportWeight D.p (enlargedSet D) P := by
    intro P hP
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hP
    have hall : ∀ q ∈ g.support, Arith.IsAllowed D.p (enlargedSet D) q := (hY g hg).1
    rw [Arith.supportWeight, if_pos hall]
    have h := card_filter_support_le Y g.support
    have hp1 : 1 ≤ D.p := (Fact.out : D.p.Prime).one_lt.le
    calc ((Y.filter fun g' => g'.support = g.support).card : ℝ) ≤
          (((D.p - 1) ^ g.support.card : ℕ) : ℝ) := by exact_mod_cast h
      _ = ((D.p : ℝ) - 1) ^ g.support.card := by
          rw [Nat.cast_pow, Nat.cast_sub hp1, Nat.cast_one]
  have h3 : Y.image (fun g => g.support) ⊆ (finite_setNorm_le (F := D.F) H).toFinset := by
    intro P hP
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hP
    rw [Set.Finite.mem_toFinset]
    exact (hY g hg).2.1
  have h4 := hCw H hH3
  rw [finsum_mem_eq_finite_toFinset_sum _ (finite_setNorm_le H)] at h4
  calc (Y.card : ℝ) = ∑ P ∈ Y.image (fun g => g.support),
        ((Y.filter fun g => g.support = P).card : ℝ) := by
        rw [h1, Nat.cast_sum]
    _ ≤ ∑ P ∈ Y.image (fun g => g.support), Arith.supportWeight D.p (enlargedSet D) P :=
        Finset.sum_le_sum h2
    _ ≤ ∑ P ∈ (finite_setNorm_le (F := D.F) H).toFinset,
          Arith.supportWeight D.p (enlargedSet D) P :=
        Finset.sum_le_sum_of_subset_of_nonneg h3 fun P _ _ => supportWeight_nonneg _ _ _
    _ ≤ _ := h4

set_option linter.deprecated false in
theorem sum_chars_le_sum_shapes (hfib : Arith.CharacterFibres) (hbig : Arith.EnlargedSetSpec)
    (D : Datum) : ∃ E : ℕ, ∀ (X : Finset (PChar D.p D.F D.L))
      (Y : Finset (PrimeIdeal D.F →₀ ZMod D.p)), (∀ χ ∈ X, charShape χ ∈ Y) →
      ∀ G : (PrimeIdeal D.F →₀ ZMod D.p) → ℝ, (∀ g ∈ Y, 0 ≤ G g) →
        ∑ χ ∈ X, G (charShape χ) ≤ E * ∑ g ∈ Y, G g := by
  obtain ⟨E, -, -, -, -, htame, -, -⟩ := hfib D.p D.F D.L (enlargedSet D) (hbig D).2.1
  have hfibre := (htame (zetaL D) (selTau D) (zetaL_spec D)
    (fun q hq _ => selTau_spec D q (notMem_S_of_enlarged hbig hq))).2
  have hsupp : ∀ χ : PChar D.p D.F D.L,
      (↑(supportFinset D χ) : Set (PrimeIdeal D.F)) = supportSet D.p D.L (enlargedSet D) χ :=
    fun χ => Set.ext fun q => mem_supportFinset hfib hbig
  refine ⟨E, fun X Y hmaps G hG => sum_le_mul_sum_of_fibres X Y charShape hmaps E
    (fun g _ => ?_) G hG⟩
  have hsub : (↑(X.filter fun χ => charShape χ = g) : Set (PChar D.p D.F D.L)) ⊆
      {χ : PChar D.p D.F D.L | supportSet D.p D.L (enlargedSet D) χ = ↑g.support ∧
        ∀ q ∈ g.support, Multiplicative.toAdd (χ.1 (selTau D q)) = g q} := by
    intro χ hχ
    rw [Finset.coe_filter] at hχ
    obtain ⟨-, rfl⟩ := hχ
    refine ⟨by rw [support_charShape hfib hbig χ, hsupp χ], fun q hq => ?_⟩
    rw [support_charShape hfib hbig χ] at hq
    rw [charShape_apply, if_pos hq]
    rfl
  have h := (Set.encard_le_encard hsub).trans (hfibre g.support g)
  rw [Set.encard_coe_eq_coe_finsetCard] at h
  exact_mod_cast h

set_option linter.deprecated false in
theorem labelSet_filter_ncard_charShape (hfib : Arith.CharacterFibres)
    (hbig : Arith.EnlargedSetSpec) (d : LowDatum D) (H : ℝ) (χ : PChar D.p D.F D.L)
    (a : PrimeIdeal D.F → Residue D d.lattice 1 → Prop)
    (zS : Gal(D.L/D.F) → Residue D d.lattice 1 × ZMod D.p) :
    (labelSet d H (supportFinset D χ) (inertiaCoordinate χ) zS ∩ labelFilter H a).ncard =
      (labelSet d H (charShape χ).support (charShape χ) zS ∩ labelFilter H a).ncard := by
  rw [labelSet_congr d H (γ' := ⇑(charShape χ))
    (fun q hq => by rw [charShape_apply, if_pos hq]) zS, support_charShape hfib hbig χ]

theorem card_small_le {Ks : List (IntermediateField D.F D.L)} {Is : List (ℝ → ℝ × ℝ)}
    {C₀ w H : ℝ} {P : Finset (PrimeIdeal D.F)} (hreg : RegularSet Ks Is C₀ w H ↑P) :
    (((Finset.univ : Finset P).filter fun p => ¬ IsLargePrime H p.1).card : ℝ) ≤
      Real.log (Real.log H) ^ (1/10 : ℝ) := by
  have h : (({q | q ∈ (↑P : Set (PrimeIdeal D.F)) ∧
      primeNorm q ≤ Real.exp (Real.log (Real.log H) ^ 8)} : Set (PrimeIdeal D.F)).ncard : ℝ) ≤
      Real.log (Real.log H) ^ (1/10 : ℝ) := hreg.2.1
  refine le_trans (le_of_eq ?_) h
  rw [B0198.Moment.card_filter_subtype_eq_ncard P (fun x => ¬ IsLargePrime H x)]
  congr 2
  ext x
  constructor
  · rintro ⟨hx, hl⟩
    exact ⟨hx, le_of_not_gt hl⟩
  · rintro ⟨hx, hn⟩
    exact ⟨hx, fun hl => absurd hl (not_lt.2 hn)⟩

theorem prod_kernelCard_le (d : LowDatum D) (H : ℝ) (P : Finset (PrimeIdeal D.F)) :
    ∏ p : P, (kernelCard d p.1 : ℝ) ≤
      (∏ i : LargePosition H P, (kernelCard d i.1.1 : ℝ)) *
        (Fintype.card (Residue D d.lattice 1) : ℝ) ^
          ((Finset.univ : Finset P).filter fun p => ¬ IsLargePrime H p.1).card := by
  have hPl_eq : ∏ p ∈ Finset.univ.filter
      (fun p : P => IsLargePrime H p.1), (kernelCard d p.1 : ℝ) =
        ∏ i : LargePosition H P, (kernelCard d i.1.1 : ℝ) :=
    Finset.prod_subtype (p := fun p : P => IsLargePrime H p.1)
      _ (fun p => by simp) (fun p => (kernelCard d p.1 : ℝ))
  have hPl : 0 ≤ ∏ i : LargePosition H P, (kernelCard d i.1.1 : ℝ) :=
    Finset.prod_nonneg fun i _ => Nat.cast_nonneg _
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ
    (fun p : P => IsLargePrime H p.1), hPl_eq]
  refine mul_le_mul_of_nonneg_left ?_ hPl
  calc _ ≤ ∏ p ∈ (Finset.univ : Finset P).filter
        (fun p => ¬ IsLargePrime H p.1), (Fintype.card (Residue D d.lattice 1) : ℝ) :=
        Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _)
          fun p _ => by exact_mod_cast kernelCard_le d p.1
    _ = _ := Finset.prod_const _

theorem card_split_ge {Ks : List (IntermediateField D.F D.L)} {Is : List (ℝ → ℝ × ℝ)}
    {C₀ w H : ℝ} {P : Finset (PrimeIdeal D.F)} (hreg : RegularSet Ks Is C₀ w H ↑P)
    {K : IntermediateField D.F D.L} (hK : K ∈ Ks) {I : ℝ → ℝ × ℝ} (hI : I ∈ Is) :
    ((I (Real.log (Real.log H))).2 - (I (Real.log (Real.log H))).1) /
        (8 * Module.finrank D.F K) ≤
      (((Finset.univ : Finset P).filter fun p => IsLargePrime H p.1 ∧
        (I (Real.log (Real.log H))).1 ≤ logLevel H p.1 ∧
        logLevel H p.1 < (I (Real.log (Real.log H))).2 ∧ IsSplitIn K p.1).card : ℝ) := by
  have hr := hreg.2.2.2.2.2 K hK I hI
  rw [B0198.Moment.card_filter_subtype_eq_ncard P (fun x =>
    IsLargePrime H x ∧ (I (Real.log (Real.log H))).1 ≤ logLevel H x ∧
      logLevel H x < (I (Real.log (Real.log H))).2 ∧ IsSplitIn K x)]
  have e : {x | x ∈ P ∧ (IsLargePrime H x ∧ (I (Real.log (Real.log H))).1 ≤ logLevel H x ∧
      logLevel H x < (I (Real.log (Real.log H))).2 ∧ IsSplitIn K x)} =
      {x | (x ∈ (↑P : Set (PrimeIdeal D.F)) ∧ IsLargePrime H x) ∧
        (I (Real.log (Real.log H))).1 ≤ logLevel H x ∧
        logLevel H x < (I (Real.log (Real.log H))).2 ∧ IsSplitIn K x} := by
    ext x
    exact ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩, fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩⟩
  rw [e]
  exact hr

def missingCondition (d : LowDatum D) (m : ℕ) (H : ℝ) (I : ℝ → ℝ × ℝ)
    (w : Residue D d.lattice 1) : PrimeIdeal D.F → Residue D d.lattice 1 → Prop := fun q v =>
  ¬ (IsSplitIn (Kprime d m) q ∧ (I (Real.log (Real.log H))).1 ≤ logLevel H q ∧
    logLevel H q < (I (Real.log (Real.log H))).2 ∧ v = w)

set_option linter.deprecated false in
theorem logLevel_injOn {Ks : List (IntermediateField D.F D.L)} {Is : List (ℝ → ℝ × ℝ)}
    {C₀ w H : ℝ} {P : Finset (PrimeIdeal D.F)} (hreg : RegularSet Ks Is C₀ w H ↑P)
    (hb : 0 < Real.log (Real.log H)) :
    Set.InjOn (logLevel H) {p | p ∈ P ∧ IsLargePrime H p} := by
  intro q hq q' hq' e
  by_contra hne
  apply hreg.2.2.2.1 q ⟨hq.1, hq.2⟩ q' ⟨hq'.1, hq'.2⟩ hne
  set b := Real.log (Real.log H)
  have hθ : 1 < 1 + Real.exp (-b ^ 2) := by
    have := Real.exp_pos (-b ^ 2)
    linarith
  have hlθ : 0 < Real.log (1 + Real.exp (-b ^ 2)) := Real.log_pos hθ
  have hZ : 0 < Real.exp (b ^ 8) := Real.exp_pos _
  have hcell : ∀ x : PrimeIdeal D.F, IsLargePrime H x →
      0 ≤ ⌊Real.log (primeNorm x / Real.exp (b ^ 8)) / Real.log (1 + Real.exp (-b ^ 2))⌋ :=
    fun x hx => Int.floor_nonneg.2 (div_nonneg
      (Real.log_nonneg ((one_le_div hZ).2 (le_of_lt hx))) hlθ.le)
  have hpos : ∀ k : ℤ, 0 ≤ k →
      0 < Real.log (Real.exp (b ^ 8) * (1 + Real.exp (-b ^ 2)) ^ k) := by
    intro k hk
    rw [Real.log_mul hZ.ne' (zpow_pos (by linarith) k).ne', Real.log_zpow, Real.log_exp]
    have h8 : 0 < b ^ 8 := by positivity
    have : 0 ≤ (k : ℝ) * Real.log (1 + Real.exp (-b ^ 2)) :=
      mul_nonneg (by exact_mod_cast hk) hlθ.le
    linarith
  have hll : ∀ x : PrimeIdeal D.F, IsLargePrime H x →
      logLevel H x = Real.log (Real.log (Real.exp (b ^ 8) *
      (1 + Real.exp (-b ^ 2)) ^
        ⌊Real.log (primeNorm x / Real.exp (b ^ 8)) / Real.log (1 + Real.exp (-b ^ 2))⌋)) := by
    intro x hx
    unfold logLevel
    exact if_neg (not_le.2 hx)
  rw [hll q hq.2, hll q' hq'.2] at e
  have h1 := Real.log_injOn_pos (Set.mem_Ioi.2 (hpos _ (hcell q hq.2)))
    (Set.mem_Ioi.2 (hpos _ (hcell q' hq'.2))) e
  have h2 := Real.log_injOn_pos
    (Set.mem_Ioi.2 (mul_pos hZ (zpow_pos (by linarith) _)))
    (Set.mem_Ioi.2 (mul_pos hZ (zpow_pos (by linarith) _))) h1
  exact (zpow_right_strictMono₀ hθ).injective (mul_left_cancel₀ hZ.ne' h2)

end B0199.Moment.Main
