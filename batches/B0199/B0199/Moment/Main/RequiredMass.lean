module

public import B0199.Moment.Main.OffMatchingOn

@[expose] public section

noncomputable section

namespace B0199.Moment.Main

open B0198.Arithmetic B0198.Twists B0199.Cyclic B0199.Moment NumberField Filter Topology

open scoped Classical

variable {D : Datum}

set_option linter.deprecated false in
theorem missing_count_le (hfib : Arith.CharacterFibres) (hbig : Arith.EnlargedSetSpec)
    (hsec : Local.SectionFamiliesP) (htg : Local.TameGeneratorP) (hcount : Arith.CocycleCountP)
    (hmo : Algebra.MatchingOdd) (d : LowDatum D) (m M : ℕ) {H Dstar Con Cw : ℝ} {E : ℕ}
    (hE : ∀ (X : Finset (PChar D.p D.F D.L)) (Y : Finset (PrimeIdeal D.F →₀ ZMod D.p)),
      (∀ χ ∈ X, charShape χ ∈ Y) → ∀ G : (PrimeIdeal D.F →₀ ZMod D.p) → ℝ,
        (∀ g ∈ Y, 0 ≤ G g) → ∑ χ ∈ X, G (charShape χ) ≤ E * ∑ g ∈ Y, G g)
    (hCw : ∀ Y : Finset (PrimeIdeal D.F →₀ ZMod D.p), (∀ g ∈ Y, g ∈ lowShapes D H) →
      (Y.card : ℝ) ≤ Cw * sc D H)
    (hc₂ : 0 < (regConst D).2) (hH : 1 < H) (hb1 : 1 ≤ Real.log (Real.log H))
    {I : ℝ → ℝ × ℝ} (hI : I ∈ windowList m) (w : Residue D d.lattice 1)
    (hwinI : 1 / ((m : ℝ) + 1) * Real.log (Real.log H) ^ (0.35 : ℝ) ≤
      (I (Real.log (Real.log H))).2 - (I (Real.log (Real.log H))).1)
    (hanal : ∀ ns W n : ℕ, (ns : ℝ) ≤ Real.log (Real.log H) ^ (1/10 : ℝ) →
      (W : ℝ) ≤ ((⌈2 * Dstar / (regConst D).2⌉₊ + 1 + 1 : ℕ) : ℝ) *
        Real.log (Real.log H) ^ (1/5 : ℝ) →
      (1 / ((m : ℝ) + 1)) / (8 * Module.finrank D.F (Kprime d m)) *
        Real.log (Real.log H) ^ (0.35 : ℝ) ≤ n →
      (Fintype.card (Residue D d.lattice 1 →+ ZMod D.p) : ℝ) ^
          (Nat.card (Set (Residue D d.lattice 1 × ZMod D.p)) * (W + 1)) *
        ((Fintype.card (Residue D d.lattice 1) : ℝ) ^ (ns + 1) *
          (1 - 1 / (Fintype.card (Residue D d.lattice 1) : ℝ)) ^ n) *
        Real.log (Real.log H) ^ M ≤ 1)
    (hoff : |∑ᶠ g ∈ lowShapes D H ∩ regularShapes (levelFields D m) (windowList m)
        (regConstK D m).1 (regConstK D m).2 H,
        ∑ᶠ zS ∈ {z | IsUnramifiedCocycle d z},
          offMatchingOn d H g.support g Dstar (missingCondition d m H I w) zS /
            ∏ i : LargePosition H g.support, (kernelCard d i.1.1 : ℝ)| ≤
      Con * sc D H * Real.exp (-Real.log (Real.log H))) :
    ({χ | χ ∈ charSample D.p D.L (enlargedSet D) H ∧ χ ∈ LowGood D H ∧
        Arith.RegularP D.p (enlargedSet D) (levelFields D m) (windowList m) (regConstK D m).1
          (regConstK D m).2 H χ ∧
        ∃ τ, τ ∈ representatives D d.lattice 2 χ ∧
          (∀ g, residueMap D d.lattice (show 1 ≤ 2 by norm_num) (τ g) = d.column g) ∧
          IsFull d 2 H χ τ ∧
          ∀ q ∈ largePrimes D H χ, missingCondition d m H I w q
            (inertiaLabel D d.lattice 2 τ χ q)}.ncard : ℝ) *
        Real.log (Real.log H) ^ M ≤
      E * ((extendedCocycles_finite d hcount hbig).toFinset.card * Cw * sc D H +
        abs Con * sc D H * (Real.log (Real.log H) ^ M * Real.exp (-Real.log (Real.log H)))) := by
  set b := Real.log (Real.log H) with hbdef
  have hb0 : 0 < b := by linarith
  have hbM : 0 < b ^ M := pow_pos hb0 M
  set a := missingCondition d m H I w
  have hS := charSample_finite hfib hbig D H
  set Bx := {χ | χ ∈ charSample D.p D.L (enlargedSet D) H ∧ χ ∈ LowGood D H ∧
    Arith.RegularP D.p (enlargedSet D) (levelFields D m) (windowList m) (regConstK D m).1
      (regConstK D m).2 H χ ∧
    ∃ τ, τ ∈ representatives D d.lattice 2 χ ∧
      (∀ g, residueMap D d.lattice (show 1 ≤ 2 by norm_num) (τ g) = d.column g) ∧
      IsFull d 2 H χ τ ∧
      ∀ q ∈ largePrimes D H χ, a q (inertiaLabel D d.lattice 2 τ χ q)}
  have hBf : Bx.Finite := hS.subset fun _ h => h.1
  set Zf := (extendedCocycles_finite d hcount hbig).toFinset
  have hYf : (lowShapes D H ∩ regularShapes (levelFields D m) (windowList m)
      (regConstK D m).1 (regConstK D m).2 H).Finite :=
    (finite_lowShapes D H).subset Set.inter_subset_left
  set Y := hYf.toFinset
  let Pl : Finset (PrimeIdeal D.F) → ℝ := fun P =>
    ∏ i : LargePosition H P, (kernelCard d i.1.1 : ℝ)
  let G : (PrimeIdeal D.F →₀ ZMod D.p) → ℝ := fun g =>
    ∑ zS ∈ Zf, ((labelSet d H g.support g zS ∩ labelFilter H a).ncard : ℝ)
  have hstep1 : (Bx.ncard : ℝ) ≤ ∑ χ ∈ hBf.toFinset, G (charShape χ) := by
    rw [Set.ncard_eq_toFinset_card _ hBf]
    have e : (hBf.toFinset.card : ℝ) = ∑ χ ∈ hBf.toFinset, (1 : ℝ) := by simp
    rw [e]
    refine Finset.sum_le_sum fun χ hχ => ?_
    obtain ⟨-, -, -, τ, hτ⟩ := (Set.Finite.mem_toFinset _).1 hχ
    have hΘf : {θ | θ ∈ representatives D d.lattice 2 χ ∧
        (∀ g, residueMap D d.lattice (show 1 ≤ 2 by norm_num) (θ g) = d.column g) ∧
        IsFull d 2 H χ θ ∧ ∀ q ∈ largePrimes D H χ,
          a q (inertiaLabel D d.lattice 2 θ χ q)}.Finite :=
      (representativesFinite hcount hfib D d 2 χ).subset fun θ h => h.1
    have h1 := (Set.ncard_pos hΘf).2 ⟨τ, hτ⟩
    have h2 := card_full_filter_le_sum_labelSet hfib hbig hsec htg hcount d H χ a
    calc (1 : ℝ) ≤ (({θ | θ ∈ representatives D d.lattice 2 χ ∧
          (∀ g, residueMap D d.lattice (show 1 ≤ 2 by norm_num) (θ g) = d.column g) ∧
          IsFull d 2 H χ θ ∧ ∀ q ∈ largePrimes D H χ,
            a q (inertiaLabel D d.lattice 2 θ χ q)}.ncard : ℕ) : ℝ) := by
          exact_mod_cast h1
      _ ≤ ∑ zS ∈ Zf, ((labelSet d H (supportFinset D χ) (inertiaCoordinate χ) zS ∩
            labelFilter H a).ncard : ℝ) := by exact_mod_cast h2
      _ = G (charShape χ) := Finset.sum_congr rfl fun zS _ => by
          rw [labelSet_filter_ncard_charShape hfib hbig d H χ a zS]
  have hsupp : ∀ χ : PChar D.p D.F D.L,
      (↑(supportFinset D χ) : Set (PrimeIdeal D.F)) = supportSet D.p D.L (enlargedSet D) χ :=
    fun χ => Set.ext fun q => mem_supportFinset hfib hbig
  have hmaps : ∀ χ ∈ hBf.toFinset, charShape χ ∈ Y := by
    intro χ hχ
    obtain ⟨⟨-, hnorm⟩, hlow, hregK, -⟩ := (Set.Finite.mem_toFinset _).1 hχ
    rw [Set.Finite.mem_toFinset]
    refine ⟨?_, ?_⟩
    · simp only [lowShapes, Set.mem_setOf_eq]
      rw [support_charShape hfib hbig χ]
      refine ⟨fun q hq => ?_, ?_, ?_⟩
      · have hq' := (mem_supportFinset hfib hbig).1 hq
        exact ⟨hq'.1, support_norm hfib hbig hq'⟩
      · have e : supportNorm D.p D.L (enlargedSet D) χ = Arith.setNorm (supportFinset D χ) := by
          unfold supportNorm Arith.setNorm
          rw [← hsupp χ, finprod_mem_coe_finset]
        rw [← e]
        exact hnorm
      · have h := lowRegular_of_lowGood hlow
        rw [hsupp χ]
        exact h
    · show RegularSet _ _ _ _ H _
      rw [support_charShape hfib hbig χ, hsupp χ]
      exact hregK
  have hG0 : ∀ g ∈ Y, 0 ≤ G g := fun g _ => Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hstep2 := hE hBf.toFinset Y hmaps G hG0
  have hK : Kprime d m ∈ levelFields D m :=
    List.mem_map.2 ⟨d, Finset.mem_toList.2 (Finset.mem_univ _), rfl⟩
  have hG : ∀ g ∈ Y, G g ≤ ∑ zS ∈ Zf, (1 / b ^ M +
      offMatchingOn d H g.support g Dstar a zS / Pl g.support) := by
    intro g hg
    obtain ⟨⟨-, -, hlow⟩, hregK⟩ := (Set.Finite.mem_toFinset _).1 hg
    have hregK' : RegularSet (levelFields D m) (windowList m) (regConstK D m).1
        (regConstK D m).2 H ↑g.support := hregK
    refine Finset.sum_le_sum fun zS _ => ?_
    set P := g.support
    have hγ : ∀ q : P, g q.1 ≠ 0 := fun q => Finsupp.mem_support_iff.1 q.2
    have hPl : 0 < Pl P := Finset.prod_pos fun i _ => by exact_mod_cast kernelCard_pos d i.1.1
    have hwin : ∀ t : ℝ, (({p ∈ (↑P : Set (PrimeIdeal D.F)) | t ≤ logLevel H p ∧
        logLevel H p ≤ t + (regConst D).2}).ncard : ℝ) ≤ b ^ (1/5 : ℝ) := hlow.1.2.2.1
    set k := ⌈2 * Dstar / (regConst D).2⌉₊ + 1
    set W := ⌈(k : ℝ) * b ^ (1/5 : ℝ)⌉₊
    have hW : ((k : ℕ) : ℝ) * b ^ (1/5 : ℝ) ≤ W := Nat.le_ceil _
    have hb5 : 1 ≤ b ^ (1/5 : ℝ) := Real.one_le_rpow hb1 (by norm_num)
    have hWle : (W : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * b ^ (1/5 : ℝ) := by
      have h := Nat.ceil_lt_add_one (mul_nonneg (Nat.cast_nonneg k) (by linarith : (0 : ℝ) ≤
        b ^ (1/5 : ℝ)))
      push_cast
      nlinarith
    set J := (Finset.univ : Finset P).filter fun p => IsLargePrime H p.1 ∧
      (I b).1 ≤ logLevel H p.1 ∧ logLevel H p.1 < (I b).2 ∧ IsSplitIn (Kprime d m) p.1
    have hJ : ∀ q ∈ J, IsSplitIn (K1 d) q.1 := fun q hq =>
      isSplitIn_K1_of_Kprime d m (Finset.mem_filter.1 hq).2.2.2.2
    have ha : ∀ q ∈ J, IsLargePrime H q.1 ∧ ∀ v, a q.1 v → v ≠ w := by
      intro q hq
      obtain ⟨-, hl, hlo, hhi, hsp⟩ := Finset.mem_filter.1 hq
      exact ⟨hl, fun v hv e => hv ⟨hsp, hlo, hhi, e⟩⟩
    have hcm := card_missing_le hmo d hγ hc₂ hwin W hW J hJ w a ha zS
    have hprod := prod_kernelCard_le d H P
    have hns := card_small_le hlow.1
    have hJc := card_split_ge hregK' hK hI
    have hJb : (1 / ((m : ℝ) + 1)) / (8 * Module.finrank D.F (Kprime d m)) * b ^ (0.35 : ℝ) ≤
        (J.card : ℝ) := by
      refine le_trans ?_ hJc
      have h8 : (0 : ℝ) < 8 * Module.finrank D.F (Kprime d m) := by
        have : FiniteDimensional D.F (Kprime d m) := (Kprime_spec d m hcount hbig).1
        have := (Module.finrank_pos : 0 < Module.finrank D.F (Kprime d m))
        positivity
      rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right h8]
      exact hwinI
    have han := hanal _ W J.card hns hWle hJb
    set q := Fintype.card (Residue D d.lattice 1)
    set μ := Fintype.card (Residue D d.lattice 1 →+ ZMod D.p)
    set σ := Nat.card (Set (Residue D d.lattice 1 × ZMod D.p))
    set ns := ((Finset.univ : Finset P).filter fun p => ¬ IsLargePrime H p.1).card
    have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg _
    have hq1 : 0 ≤ 1 - 1 / (q : ℝ) := by
      rw [sub_nonneg, div_le_one (by exact_mod_cast (Fintype.card_pos : 0 < q))]
      exact_mod_cast (Fintype.card_pos : 0 < q)
    have hμ0 : (0 : ℝ) ≤ (μ : ℝ) ^ (σ * (W + 1)) := pow_nonneg (Nat.cast_nonneg _) _
    have hmatch : (q : ℝ) * (∏ p : P, (kernelCard d p.1 : ℝ)) * (1 - 1 / (q : ℝ)) ^ J.card *
        (μ : ℝ) ^ (σ * (W + 1)) ≤ Pl P / b ^ M := by
      rw [le_div_iff₀ hbM]
      calc (q : ℝ) * (∏ p : P, (kernelCard d p.1 : ℝ)) * (1 - 1 / (q : ℝ)) ^ J.card *
            (μ : ℝ) ^ (σ * (W + 1)) * b ^ M ≤
            (q : ℝ) * (Pl P * (q : ℝ) ^ ns) * (1 - 1 / (q : ℝ)) ^ J.card *
              (μ : ℝ) ^ (σ * (W + 1)) * b ^ M := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprod hq0)
                (pow_nonneg hq1 _)) hμ0) hbM.le
        _ = Pl P * ((μ : ℝ) ^ (σ * (W + 1)) * ((q : ℝ) ^ (ns + 1) *
              (1 - 1 / (q : ℝ)) ^ J.card) * b ^ M) := by ring
        _ ≤ Pl P * 1 := mul_le_mul_of_nonneg_left han hPl.le
        _ = Pl P := mul_one _
    have h3 : ((labelSet d H P g zS ∩ labelFilter H a).ncard : ℝ) * Pl P ≤
        Pl P / b ^ M + offMatchingOn d H P g Dstar a zS := by
      have := hcm
      linarith
    rw [div_add_div _ _ hbM.ne' hPl.ne', le_div_iff₀ (mul_pos hbM hPl)]
    have e : (1 * Pl P + b ^ M * offMatchingOn d H P g Dstar a zS) =
        b ^ M * (Pl P / b ^ M + offMatchingOn d H P g Dstar a zS) := by
      field_simp
    rw [e]
    calc ((labelSet d H P g zS ∩ labelFilter H a).ncard : ℝ) * (b ^ M * Pl P) =
        b ^ M * (((labelSet d H P g zS ∩ labelFilter H a).ncard : ℝ) * Pl P) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 hbM.le
  have hoffY : ∑ g ∈ Y, ∑ zS ∈ Zf, offMatchingOn d H g.support g Dstar a zS / Pl g.support ≤
      |Con| * sc D H * Real.exp (-b) := by
    have e : ∑ᶠ g ∈ lowShapes D H ∩ regularShapes (levelFields D m) (windowList m)
        (regConstK D m).1 (regConstK D m).2 H, ∑ᶠ zS ∈ {z | IsUnramifiedCocycle d z},
          offMatchingOn d H g.support g Dstar a zS /
            ∏ i : LargePosition H g.support, (kernelCard d i.1.1 : ℝ) =
        ∑ g ∈ Y, ∑ zS ∈ Zf, offMatchingOn d H g.support g Dstar a zS / Pl g.support := by
      rw [finsum_mem_eq_finite_toFinset_sum _ hYf]
      refine Finset.sum_congr rfl fun g _ => ?_
      exact finsum_mem_eq_finite_toFinset_sum _ (extendedCocycles_finite d hcount hbig)
    rw [← e]
    refine (le_abs_self _).trans (hoff.trans ?_)
    have hsc0 : 0 ≤ sc D H * Real.exp (-b) := by
      exact mul_nonneg (sc_pos D hH).le (Real.exp_pos _).le
    calc Con * sc D H * Real.exp (-b) = Con * (sc D H * Real.exp (-b)) := by ring
      _ ≤ |Con| * (sc D H * Real.exp (-b)) := mul_le_mul_of_nonneg_right (le_abs_self _) hsc0
      _ = _ := by ring
  have hYc : (Y.card : ℝ) ≤ Cw * sc D H :=
    hCw Y fun g hg => ((Set.Finite.mem_toFinset _).1 hg).1
  have hE0 : (0 : ℝ) ≤ E := Nat.cast_nonneg _
  have hsum : ∑ g ∈ Y, ∑ zS ∈ Zf, (1 / b ^ M +
      offMatchingOn d H g.support g Dstar a zS / Pl g.support) =
      (Y.card : ℝ) * Zf.card * (1 / b ^ M) +
        ∑ g ∈ Y, ∑ zS ∈ Zf, offMatchingOn d H g.support g Dstar a zS / Pl g.support := by
    simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    ring
  have hZ0 : (0 : ℝ) ≤ Zf.card := Nat.cast_nonneg _
  calc (Bx.ncard : ℝ) * b ^ M ≤ (E * ∑ g ∈ Y, G g) * b ^ M :=
        mul_le_mul_of_nonneg_right (hstep1.trans hstep2) hbM.le
    _ ≤ (E * ((Y.card : ℝ) * Zf.card * (1 / b ^ M) +
          ∑ g ∈ Y, ∑ zS ∈ Zf, offMatchingOn d H g.support g Dstar a zS / Pl g.support)) *
          b ^ M := by
        rw [← hsum]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hG) hE0) hbM.le
    _ = E * ((Y.card : ℝ) * Zf.card + (∑ g ∈ Y, ∑ zS ∈ Zf,
          offMatchingOn d H g.support g Dstar a zS / Pl g.support) * b ^ M) := by
        field_simp
    _ ≤ E * (Cw * sc D H * Zf.card + |Con| * sc D H * Real.exp (-b) * b ^ M) := by
        refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hE0
        · exact mul_le_mul_of_nonneg_right hYc hZ0
        · exact mul_le_mul_of_nonneg_right hoffY hbM.le
    _ = _ := by ring

set_option linter.deprecated false in
theorem requiredMass_of_on (hwsc : Arith.WeightedSupportCounts) (hfib : Arith.CharacterFibres)
    (hbig : Arith.EnlargedSetSpec) (hsec : Local.SectionFamiliesP) (htg : Local.TameGeneratorP)
    (hcount : Arith.CocycleCountP) (hsm : Arith.SupportMomentsP) (hmo : Algebra.MatchingOdd)
    (hon : OffMatchingOnP) : RequiredMassP := by
  intro D m hm M
  have hlf := levelFieldsP hcount hbig
  obtain ⟨-, hc₂, -⟩ := regConst_spec hbig hsm D
  obtain ⟨E, hE⟩ := sum_chars_le_sum_shapes hfib hbig D
  obtain ⟨Cw, hCw⟩ := card_shapes_le hwsc hbig D
  choose Dstar Con hCon using fun d : LowDatum D =>
    hon D d (levelFields D m) (windowList m) (regConstK D m).1 (regConstK D m).2
  have hδ : ∀ d : LowDatum D,
      0 < (1 / ((m : ℝ) + 1)) / (8 * Module.finrank D.F (Kprime d m)) := by
    intro d
    have : FiniteDimensional D.F (Kprime d m) := (hlf D d m).1
    have := (Module.finrank_pos : 0 < Module.finrank D.F (Kprime d m))
    positivity
  have hanal : ∀ d : LowDatum D, ∀ᶠ H in atTop, ∀ ns W n : ℕ,
      (ns : ℝ) ≤ Real.log (Real.log H) ^ (1/10 : ℝ) →
      (W : ℝ) ≤ ((⌈2 * Dstar d / (regConst D).2⌉₊ + 1 + 1 : ℕ) : ℝ) *
        Real.log (Real.log H) ^ (1/5 : ℝ) →
      (1 / ((m : ℝ) + 1)) / (8 * Module.finrank D.F (Kprime d m)) *
        Real.log (Real.log H) ^ (0.35 : ℝ) ≤ n →
      (Fintype.card (Residue D d.lattice 1 →+ ZMod D.p) : ℝ) ^
          (Nat.card (Set (Residue D d.lattice 1 × ZMod D.p)) * (W + 1)) *
        ((Fintype.card (Residue D d.lattice 1) : ℝ) ^ (ns + 1) *
          (1 - 1 / (Fintype.card (Residue D d.lattice 1) : ℝ)) ^ n) *
        Real.log (Real.log H) ^ M ≤ 1 := fun d =>
    tendsto_logLog.eventually (eventually_missing_le _ _ _ _ Fintype.card_pos Fintype.card_pos _
      (hδ d) M)
  have hwin : ∀ᶠ H in atTop, ∀ I ∈ (windowList m).toFinset,
      1 / ((m : ℝ) + 1) * Real.log (Real.log H) ^ (0.35 : ℝ) ≤
        (I (Real.log (Real.log H))).2 - (I (Real.log (Real.log H))).1 := by
    rw [Filter.eventually_all_finset]
    intro I hI
    exact tendsto_logLog.eventually
      ((windowList_spec m I (List.mem_toFinset.1 hI)).mono fun b hb => hb.2.2)
  have hexpM : ∀ᶠ H in atTop,
      Real.log (Real.log H) ^ M * Real.exp (-Real.log (Real.log H)) ≤ 1 :=
    tendsto_logLog.eventually
      ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero M).eventually (ge_mem_nhds zero_lt_one))
  refine ⟨∑ d : LowDatum D, ((windowList m).toFinset.card : ℝ) *
    (Fintype.card (Residue D d.lattice 1) : ℝ) *
      (E * ((extendedCocycles_finite d hcount hbig).toFinset.card * Cw + |Con d|)), ?_⟩
  filter_upwards [Filter.eventually_all.2 hCon, Filter.eventually_all.2 hanal, hwin, hexpM,
    eventually_ge_atTop (3 : ℝ), tendsto_logLog.eventually_ge_atTop 1]
    with H hCH hAH hWH hEH hH3 hb1
  have hH1 : (1 : ℝ) < H := by linarith
  have hsc := (sc_pos D hH1).le
  have hbM : 0 ≤ Real.log (Real.log H) ^ M := pow_nonneg (by linarith) M
  have hE0 : (0 : ℝ) ≤ E := Nat.cast_nonneg _
  have hS := charSample_finite hfib hbig D H
  let Bx : (d : LowDatum D) → (ℝ → ℝ × ℝ) → Residue D d.lattice 1 →
      Set (PChar D.p D.F D.L) := fun d I w =>
    {χ | χ ∈ charSample D.p D.L (enlargedSet D) H ∧ χ ∈ LowGood D H ∧
      Arith.RegularP D.p (enlargedSet D) (levelFields D m) (windowList m) (regConstK D m).1
        (regConstK D m).2 H χ ∧
      ∃ τ, τ ∈ representatives D d.lattice 2 χ ∧
        (∀ g, residueMap D d.lattice (show 1 ≤ 2 by norm_num) (τ g) = d.column g) ∧
        IsFull d 2 H χ τ ∧
        ∀ q ∈ largePrimes D H χ, missingCondition d m H I w q
          (inertiaLabel D d.lattice 2 τ χ q)}
  have hbound : ∀ d : LowDatum D, ∀ I ∈ (windowList m).toFinset, ∀ w : Residue D d.lattice 1,
      ((Bx d I w).ncard : ℝ) * Real.log (Real.log H) ^ M ≤
        E * ((extendedCocycles_finite d hcount hbig).toFinset.card * Cw + |Con d|) *
          sc D H := by
    intro d I hI w
    have h := missing_count_le hfib hbig hsec htg hcount hmo d m M hE (hCw H hH3) hc₂ hH1 hb1
      (List.mem_toFinset.1 hI) w (hWH I hI) (hAH d) (hCH d (missingCondition d m H I w))
    refine h.trans ?_
    have hZ : (0 : ℝ) ≤ (extendedCocycles_finite d hcount hbig).toFinset.card :=
      Nat.cast_nonneg _
    have h2 : |Con d| * sc D H * (Real.log (Real.log H) ^ M *
        Real.exp (-Real.log (Real.log H))) ≤ |Con d| * sc D H :=
      mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) hsc) hEH
    calc (E : ℝ) * ((extendedCocycles_finite d hcount hbig).toFinset.card * Cw * sc D H +
          |Con d| * sc D H * (Real.log (Real.log H) ^ M * Real.exp (-Real.log (Real.log H))))
        ≤ E * ((extendedCocycles_finite d hcount hbig).toFinset.card * Cw * sc D H +
          |Con d| * sc D H) := mul_le_mul_of_nonneg_left (by linarith) hE0
      _ = _ := by ring
  set csF := hS.toFinset
  let fB : (d : LowDatum D) → (ℝ → ℝ × ℝ) → Residue D d.lattice 1 → Finset (PChar D.p D.F D.L) :=
    fun d I w => csF.filter fun χ => χ ∈ Bx d I w
  have hfB : ∀ d I w, ((fB d I w).card : ℝ) = ((Bx d I w).ncard : ℝ) := by
    intro d I w
    have e : (↑(fB d I w) : Set (PChar D.p D.F D.L)) = Bx d I w := by
      ext χ
      simp only [fB, Finset.coe_filter, Set.Finite.mem_toFinset, Set.mem_setOf_eq, csF]
      exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩
    rw [← e, Set.ncard_coe_finset]
  set Bset := {χ | χ ∈ charSample D.p D.L (enlargedSet D) H ∧ χ ∈ LowGood D H ∧
    Arith.RegularP D.p (enlargedSet D) (levelFields D m) (windowList m) (regConstK D m).1
      (regConstK D m).2 H χ ∧ ¬ Req D m H χ}
  have hBf : Bset.Finite := hS.subset fun _ h => h.1
  have hsub : hBf.toFinset ⊆ Finset.univ.biUnion fun d : LowDatum D =>
      (windowList m).toFinset.biUnion fun I => Finset.univ.biUnion fun w => fB d I w := by
    intro χ hχ
    obtain ⟨hcs, hlow, hreg, hnreq⟩ := (Set.Finite.mem_toFinset _).1 hχ
    obtain ⟨d, τ, I, w, hτ, hcol, hfull, hI, hw⟩ : ∃ (d : LowDatum D)
        (τ : Gal(D.L/D.F) → Residue D d.lattice 2) (I : ℝ → ℝ × ℝ)
        (w : Residue D d.lattice 1), τ ∈ representatives D d.lattice 2 χ ∧
        (∀ g, residueMap D d.lattice (show 1 ≤ 2 by norm_num) (τ g) = d.column g) ∧
        IsFull d 2 H χ τ ∧ I ∈ windowList m ∧
        ∀ q ∈ largePrimes D H χ, missingCondition d m H I w q
          (inertiaLabel D d.lattice 2 τ χ q) := by
      by_contra hcon
      apply hnreq
      intro d τ hτ hcol hfull I hI w
      by_contra hq
      exact hcon ⟨d, τ, I, w, hτ, hcol, hfull, hI, fun q hq' h => hq ⟨q, hq', h⟩⟩
    refine Finset.mem_biUnion.2 ⟨d, Finset.mem_univ _, Finset.mem_biUnion.2
      ⟨I, List.mem_toFinset.2 hI, Finset.mem_biUnion.2 ⟨w, Finset.mem_univ _, ?_⟩⟩⟩
    exact Finset.mem_filter.2 ⟨hS.mem_toFinset.2 hcs, hcs, hlow, hreg, τ, hτ, hcol, hfull, hw⟩
  have hcard : (Bset.ncard : ℝ) ≤ ∑ d : LowDatum D, ∑ I ∈ (windowList m).toFinset,
      ∑ w : Residue D d.lattice 1, ((Bx d I w).ncard : ℝ) := by
    rw [Set.ncard_eq_toFinset_card _ hBf]
    have h1 := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    refine (Nat.cast_le.2 h1).trans ?_
    push_cast
    refine Finset.sum_le_sum fun d _ => ?_
    refine (Nat.cast_le.2 Finset.card_biUnion_le).trans ?_
    push_cast
    refine Finset.sum_le_sum fun I _ => ?_
    refine (Nat.cast_le.2 Finset.card_biUnion_le).trans ?_
    push_cast
    exact le_of_eq (Finset.sum_congr rfl fun w _ => hfB d I w)
  calc (Bset.ncard : ℝ) * Real.log (Real.log H) ^ M ≤
        (∑ d : LowDatum D, ∑ I ∈ (windowList m).toFinset,
          ∑ w : Residue D d.lattice 1, ((Bx d I w).ncard : ℝ)) *
            Real.log (Real.log H) ^ M := mul_le_mul_of_nonneg_right hcard hbM
    _ = ∑ d : LowDatum D, ∑ I ∈ (windowList m).toFinset,
          ∑ w : Residue D d.lattice 1, ((Bx d I w).ncard : ℝ) * Real.log (Real.log H) ^ M := by
        simp only [Finset.sum_mul]
    _ ≤ ∑ d : LowDatum D, ∑ I ∈ (windowList m).toFinset, ∑ w : Residue D d.lattice 1,
          E * ((extendedCocycles_finite d hcount hbig).toFinset.card * Cw + |Con d|) *
            sc D H :=
        Finset.sum_le_sum fun d _ => Finset.sum_le_sum fun I hI =>
          Finset.sum_le_sum fun w _ => hbound d I hI w
    _ = _ := by
        simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Finset.sum_mul]
        refine Finset.sum_congr rfl fun d _ => ?_
        ring

end B0199.Moment.Main
