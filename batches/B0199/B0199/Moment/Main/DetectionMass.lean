module

public import B0199.Moment.Main.ReferenceInertia
public import B0199.Moment.Main.FirstMomentReduction
public import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Set.Card.Arithmetic

@[expose] public section

noncomputable section

namespace B0199.Moment

open B0198.Arithmetic B0198.Twists B0199.Cyclic NumberField Filter Topology

variable {D : Datum}

theorem cyclotomicModP_eq_one {g : Gal(D.L/D.F)} (hg : g (zetaL D : D.L) = zetaL D) :
    cyclotomicModP D g = 1 := by
  have hp : D.p.Prime := Fact.out
  have : CharZero D.L := charZero_of_injective_algebraMap (algebraMap D.F D.L).injective
  have : NeZero (D.p : D.L) := ⟨Nat.cast_ne_zero.mpr hp.ne_zero⟩
  have : IsAlgClosed D.L := IsAlgClosure.isAlgClosed D.F
  have hζ' : IsPrimitiveRoot (zetaL D : D.L) D.p := isPrimitiveRoot_zeta
  have hs := cyclotomicCharacter.spec (L := D.L) D.p (n := 1) g.toRingEquiv (zetaL D : D.L)
    (by rw [pow_one]; exact hζ'.pow_eq_one)
  set c := (cyclotomicCharacter D.L D.p g.toRingEquiv).val.toZModPow 1 with hc
  change g (zetaL D : D.L) = _ at hs
  rw [hg] at hs
  have hlt : c.val < D.p := by
    have := ZMod.val_lt c
    simpa using this
  have hval : c.val = 1 := by
    have e : (zetaL D : D.L) ^ 1 = (zetaL D : D.L) ^ c.val := by rw [pow_one]; exact hs
    exact (hζ'.pow_inj hp.one_lt hlt e).symm
  have hc1 : c = 1 := by
    have : Fact (1 < D.p ^ 1) := ⟨by rw [pow_one]; exact hp.one_lt⟩
    apply ZMod.val_injective
    rw [hval, ZMod.val_one]
  set x : ℤ_[D.p] := (cyclotomicCharacter D.L D.p g.toRingEquiv : ℤ_[D.p]) with hx
  have h1 : x - 1 ∈ RingHom.ker (PadicInt.toZModPow 1 : ℤ_[D.p] →+* ZMod (D.p ^ 1)) := by
    rw [RingHom.mem_ker, map_sub, map_one]
    change c - 1 = 0
    rw [hc1, sub_self]
  rw [PadicInt.ker_toZModPow, pow_one, ← PadicInt.maximalIdeal_eq_span_p,
    ← PadicInt.ker_toZMod, RingHom.mem_ker, map_sub, map_one, sub_eq_zero] at h1
  exact h1

theorem cyclotomicModP_one : cyclotomicModP D 1 = 1 := by
  unfold cyclotomicModP cyclotomicP
  have e : (1 : Gal(D.L/D.F)).toRingEquiv = 1 := rfl
  rw [e, map_one, Units.val_one, map_one]

theorem cyclotomicModP_mul (g h : Gal(D.L/D.F)) :
    cyclotomicModP D (g * h) = cyclotomicModP D g * cyclotomicModP D h := by
  unfold cyclotomicModP cyclotomicP
  have e : (g * h).toRingEquiv = g.toRingEquiv * h.toRingEquiv := rfl
  rw [e, map_mul, Units.val_mul, map_mul]

theorem dualAction_apply (T : Set (SpaceP D.p D.n)) (g : Gal(D.L/D.F))
    (l : Residue D T 1 →+ ZMod D.p) (x : Residue D T 1) :
    dualAction D T g l x = cyclotomicModP D g * l (residueAct D T 1 g⁻¹ x) := rfl

abbrev residueDistrib (T : Set (SpaceP D.p D.n)) :
    DistribMulAction Gal(D.L/D.F) (Residue D T 1) where
  smul g x := residueAct D T 1 g x
  one_smul := residueAct_one T 1
  mul_smul := residueAct_mul T 1
  smul_zero g := map_zero (residueAct D T 1 g)
  smul_add g := map_add (residueAct D T 1 g)

abbrev dualDistrib (T : Set (SpaceP D.p D.n)) :
    DistribMulAction Gal(D.L/D.F) (Residue D T 1 →+ ZMod D.p) where
  smul g l := dualAction D T g l
  one_smul l := AddMonoidHom.ext fun x => by
    show dualAction D T 1 l x = l x
    rw [dualAction_apply, cyclotomicModP_one, inv_one, residueAct_one, one_mul]
  mul_smul g h l := AddMonoidHom.ext fun x => by
    show dualAction D T (g * h) l x = dualAction D T g (dualAction D T h l) x
    rw [dualAction_apply, dualAction_apply, dualAction_apply, cyclotomicModP_mul, mul_inv_rev,
      residueAct_mul, mul_assoc]
  smul_zero g := AddMonoidHom.ext fun x => by
    show dualAction D T g 0 x = 0
    rw [dualAction_apply, AddMonoidHom.zero_apply, mul_zero]
  smul_add g l l' := AddMonoidHom.ext fun x => by
    show dualAction D T g (l + l') x = dualAction D T g l x + dualAction D T g l' x
    rw [dualAction_apply, dualAction_apply, dualAction_apply, AddMonoidHom.add_apply, mul_add]

theorem residue_module_finite {T : Set (SpaceP D.p D.n)} (hT : IsStableLatticeP D.p D.ρ D.Z T) :
    Finite (Residue D T 1 →+ ZMod D.p) := by
  have := residue_finite hT 1
  have : NeZero D.p := ⟨(Fact.out : D.p.Prime).ne_zero⟩
  exact Finite.of_injective (fun f : Residue D T 1 →+ ZMod D.p => (f : Residue D T 1 → ZMod D.p))
    DFunLike.coe_injective

theorem eventually_pow_mul_exp_le_one {c : ℝ} (hc : 0 < c) (M : ℕ) :
    ∀ᶠ H : ℝ in atTop, Real.log (Real.log H) ^ M * Real.exp (-c * Real.log (Real.log H)) ≤ 1 := by
  have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero M).comp
    (tendsto_id.const_mul_atTop hc)
  have h2 : Tendsto (fun x : ℝ => (c ^ M)⁻¹ * ((c * x) ^ M * Real.exp (-(c * x)))) atTop
      (𝓝 ((c ^ M)⁻¹ * 0)) := h1.const_mul _
  rw [mul_zero] at h2
  have h3 := (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop)
  have h4 := (h2.comp h3).eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  filter_upwards [h4] with H hH
  have e : (c ^ M)⁻¹ * ((c * Real.log (Real.log H)) ^ M *
      Real.exp (-(c * Real.log (Real.log H)))) =
      Real.log (Real.log H) ^ M * Real.exp (-c * Real.log (Real.log H)) := by
    rw [mul_pow, neg_mul, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hc.ne'),
      one_mul]
  have := hH.le
  simp only [Function.comp] at this
  rw [e] at this
  exact this

theorem detection_count (hfib : Arith.CharacterFibres) (hbig : Arith.EnlargedSetSpec)
    (hdet : Arith.FrobeniusDetectionP) (D : Datum) (K : IntermediateField D.F D.L)
    (hfd : FiniteDimensional D.F K) (hgal : IsGalois D.F K)
    (hμ : ∀ x : D.L, x ^ D.p = 1 → x ∈ K)
    (hun : ∀ q : PrimeIdeal D.F, q ∉ enlargedSet D →
      (primeAbove D.L q).inertia Gal(D.L/D.F) ≤ K.fixingSubgroup)
    (U : Type) [AddCommGroup U] [Module (ZMod D.p) U] [Finite U]
    [DistribMulAction Gal(D.L/D.F) U] (hfix : ∀ g ∈ K.fixingSubgroup, ∀ x : U, g • x = x)
    (act : Gal(D.L/D.F) → U → U) (hact : ∀ g x, act g x = g • x) (M : ℕ) :
    ∃ C : ℝ, ∀ᶠ H in atTop,
      ({χ | χ ∈ charSample D.p D.L (enlargedSet D) H ∧
        Arith.RegularP D.p (enlargedSet D) (lowFields D) lowIntervals (regConst D).1
          (regConst D).2 H χ ∧
        DetectionEvent D K act H (supportSet D.p D.L (enlargedSet D) χ)}.ncard : ℝ) *
        Real.log (Real.log H) ^ M ≤ C * sc D H := by
  classical
  obtain ⟨E, C₀, -, -, hsupp, -, hcount, -⟩ := hfib D.p D.F D.L (enlargedSet D) (hbig D).2.1
  obtain ⟨c, C₁, hc, hC₁, hev⟩ := hdet D.p D.odd D.inputs D.F D.L (enlargedSet D)
    (hbig D).2.1 K hfd hgal hμ hun U hfix (selPhi D) (fun q => (selPhi_spec D q).1)
  refine ⟨E * C₁, ?_⟩
  filter_upwards [hev, eventually_pow_mul_exp_le_one hc M,
    eventually_ge_atTop (Real.exp 1)] with H hH hexp hH1
  set b := Real.log (Real.log H)
  set Z := Real.exp (b ^ 8)
  have hb0 : 0 ≤ b := by
    apply Real.log_nonneg
    rw [Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos 1) hH1)]
    exact hH1
  set W := {h : Finset (PrimeIdeal D.F) | Arith.setNorm h ≤ H ∧
    ((h.filter fun q => primeNorm q ≤ Z).card : ℝ) ≤ b ^ (1 / 10 : ℝ) ∧
    ∃ z : Gal(D.L/D.F) → U, IsLocallyConstant z ∧ (∀ g g', z (g * g') = z g + g • z g') ∧
      (∃ g ∈ K.fixingSubgroup, z g ≠ 0) ∧
      (∀ q : PrimeIdeal D.F, q ∉ enlargedSet D → (q ∉ h ∨ Z < primeNorm q) →
        ∀ g ∈ (primeAbove D.L q).inertia Gal(D.L/D.F), z g = 0) ∧
      ∀ q ∈ h, Z < primeNorm q → decomposition D.L (.inl q) ≤ K.fixingSubgroup →
        z (selPhi D q) = 0}
  set 𝒮 : Set (Set (PrimeIdeal D.F)) := {s | ∃ h ∈ W, (h : Set (PrimeIdeal D.F)) = s}
  have hW : {h : Finset (PrimeIdeal D.F) | (h : Set (PrimeIdeal D.F)) ∈ 𝒮 ∧
      Arith.setNorm h ≤ H} = W := by
    ext h
    constructor
    · rintro ⟨⟨h', hh', e⟩, -⟩
      rwa [Finset.coe_injective e] at hh'
    · intro hh
      exact ⟨⟨h, hh, rfl⟩, hh.1⟩
  have hsubset : {χ | χ ∈ charSample D.p D.L (enlargedSet D) H ∧
      Arith.RegularP D.p (enlargedSet D) (lowFields D) lowIntervals (regConst D).1
        (regConst D).2 H χ ∧
      DetectionEvent D K act H (supportSet D.p D.L (enlargedSet D) χ)} ⊆
      {χ | χ ∈ charSample D.p D.L (enlargedSet D) H ∧
        supportSet D.p D.L (enlargedSet D) χ ∈ 𝒮} := by
    rintro χ ⟨hcs, hreg, z, hzl, hzc, hz0, hzi, hzf⟩
    have hfin := (hsupp χ).1
    refine ⟨hcs, hfin.toFinset, ⟨?_, ?_, z, hzl, fun g g' => by rw [hzc, hact], hz0,
      fun q hq hq' => hzi q hq (by simpa using hq'), fun q hq hZ hsplit =>
        hzf q (by simpa using hq) hZ hsplit⟩, by simp⟩
    · have e : Arith.setNorm hfin.toFinset = supportNorm D.p D.L (enlargedSet D) χ := by
        rw [Arith.setNorm, supportNorm, ← finprod_mem_coe_finset, Set.Finite.coe_toFinset]
      rw [e]
      exact hcs.2
    · have h2 := hreg.2.1
      have e : ((hfin.toFinset.filter fun q => primeNorm q ≤ Z).card : ℝ) =
          ({q ∈ supportSet D.p D.L (enlargedSet D) χ | primeNorm q ≤ Z}.ncard : ℝ) := by
        congr 1
        rw [← Set.ncard_coe_finset, Finset.coe_filter]
        congr 1
        ext q
        simp
      rw [e]
      exact h2
  have hS := Main.charSample_finite hfib hbig D H
  have hcard : ({χ | χ ∈ charSample D.p D.L (enlargedSet D) H ∧
      Arith.RegularP D.p (enlargedSet D) (lowFields D) lowIntervals (regConst D).1
        (regConst D).2 H χ ∧
      DetectionEvent D K act H (supportSet D.p D.L (enlargedSet D) χ)}.ncard : ℝ) ≤
      E * (C₁ * scale D.p D.F D.L H * Real.exp (-c * b)) := by
    have h1 := Set.ncard_le_ncard hsubset (hS.subset fun _ h => h.1)
    have h2 := hcount 𝒮 H
    rw [hW] at h2
    have h3 : (E : ℝ) * ∑ᶠ h ∈ W, Arith.supportWeight D.p (enlargedSet D) h ≤
        E * (C₁ * scale D.p D.F D.L H * Real.exp (-c * b)) :=
      mul_le_mul_of_nonneg_left hH (Nat.cast_nonneg E)
    calc _ ≤ (({χ | χ ∈ charSample D.p D.L (enlargedSet D) H ∧
          supportSet D.p D.L (enlargedSet D) χ ∈ 𝒮}.ncard : ℕ) : ℝ) := by exact_mod_cast h1
      _ ≤ _ := h2
      _ ≤ _ := h3
  have hbM : 0 ≤ b ^ M := pow_nonneg hb0 M
  have hsc0 : 0 ≤ scale D.p D.F D.L H := by
    have : 1 < H := lt_of_lt_of_le (by
      have := Real.add_one_le_exp (1 : ℝ)
      linarith) hH1
    exact (Main.sc_pos D this).le
  calc _ ≤ E * (C₁ * scale D.p D.F D.L H * Real.exp (-c * b)) * b ^ M :=
        mul_le_mul_of_nonneg_right hcard hbM
    _ = E * C₁ * scale D.p D.F D.L H * (b ^ M * Real.exp (-c * b)) := by ring
    _ ≤ E * C₁ * scale D.p D.F D.L H * 1 :=
        mul_le_mul_of_nonneg_left hexp (mul_nonneg (mul_nonneg (Nat.cast_nonneg E) hC₁.le) hsc0)
    _ = E * C₁ * sc D H := by rw [mul_one]; rfl

set_option linter.deprecated false in
theorem detectionMass (hfib : Arith.CharacterFibres) (hbig : Arith.EnlargedSetSpec)
    (hdet : Arith.FrobeniusDetectionP) : Main.DetectionMassP := by
  classical
  intro D M
  have hA : ∀ T : lowLattices D, ∃ C : ℝ, ∀ᶠ H in atTop,
      ({χ | χ ∈ charSample D.p D.L (enlargedSet D) H ∧
        Arith.RegularP D.p (enlargedSet D) (lowFields D) lowIntervals (regConst D).1
          (regConst D).2 H χ ∧
        DetectionEvent D (residualField D T.1) (fun g x => residueAct D T.1 1 g x) H
          (supportSet D.p D.L (enlargedSet D) χ)}.ncard : ℝ) *
        Real.log (Real.log H) ^ M ≤ C * sc D H := by
    intro T
    have hT := (lowLattices_spec D).1 T.1 T.2
    obtain ⟨hfix, hfd, hgal⟩ := residualField_spec hT
    have := residue_finite hT 1
    have : NeZero D.p := ⟨(Fact.out : D.p.Prime).ne_zero⟩
    let _ : Module (ZMod D.p) (Residue D T.1 1) :=
      AddCommGroup.zmodModule (residue_one_p_smul T.1)
    let _ := residueDistrib (D := D) T.1
    exact detection_count hfib hbig hdet D (residualField D T.1) hfd hgal
      (fun x hx => roots_mem_residualField T.1 hx)
      (fun q hq => inertia_le_residualField hT (fun h => hq ((hbig D).1 h)))
      (Residue D T.1 1) (fun g hg x => by rw [hfix] at hg; exact hg.1 x) _ (fun _ _ => rfl) M
  have hB : ∀ d : LowDatum D, ∃ C : ℝ, ∀ᶠ H in atTop,
      ({χ | χ ∈ charSample D.p D.L (enlargedSet D) H ∧
        Arith.RegularP D.p (enlargedSet D) (lowFields D) lowIntervals (regConst D).1
          (regConst D).2 H χ ∧
        DetectionEvent D (K1 d) (dualAction D d.lattice) H
          (supportSet D.p D.L (enlargedSet D) χ)}.ncard : ℝ) *
        Real.log (Real.log H) ^ M ≤ C * sc D H := by
    intro d
    have hT := lattice_stable d
    obtain ⟨hfix, hfd, hgal⟩ := K1_spec d
    have := residue_module_finite hT
    let _ := dualDistrib (D := D) d.lattice
    refine detection_count hfib hbig hdet D (K1 d) hfd hgal (fun x hx => roots_mem_K1 d hx)
      (fun q hq => inertia_le_K1 hbig d hq) (Residue D d.lattice 1 →+ ZMod D.p)
      (fun g hg l => ?_) _ (fun _ _ => rfl) M
    have hg0 : g ∈ (residualField D d.lattice).fixingSubgroup :=
      fixingSubgroup_anti (residualField_le_K1 d) hg
    have hk : g ∈ residualKernel d.lattice := by
      rw [← (residualField_spec hT).1]
      exact hg0
    have hk' : g⁻¹ ∈ residualKernel d.lattice := inv_mem hk
    refine AddMonoidHom.ext fun x => ?_
    show dualAction D d.lattice g l x = l x
    rw [dualAction_apply, cyclotomicModP_eq_one hk.2, hk'.1, one_mul]
  choose CA hCA using hA
  choose CB hCB using hB
  refine ⟨∑ T, CA T + ∑ d, CB d, ?_⟩
  filter_upwards [Filter.eventually_all.2 hCA, Filter.eventually_all.2 hCB,
    eventually_ge_atTop (Real.exp 1)] with H eA eB hH1
  set b := Real.log (Real.log H)
  have hb0 : 0 ≤ b := by
    apply Real.log_nonneg
    rw [Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos 1) hH1)]
    exact hH1
  have hS := Main.charSample_finite hfib hbig D H
  set A : lowLattices D → Set (PChar D.p D.F D.L) := fun T =>
    {χ | χ ∈ charSample D.p D.L (enlargedSet D) H ∧
      Arith.RegularP D.p (enlargedSet D) (lowFields D) lowIntervals (regConst D).1
        (regConst D).2 H χ ∧
      DetectionEvent D (residualField D T.1) (fun g x => residueAct D T.1 1 g x) H
        (supportSet D.p D.L (enlargedSet D) χ)}
  set B : LowDatum D → Set (PChar D.p D.F D.L) := fun d =>
    {χ | χ ∈ charSample D.p D.L (enlargedSet D) H ∧
      Arith.RegularP D.p (enlargedSet D) (lowFields D) lowIntervals (regConst D).1
        (regConst D).2 H χ ∧
      DetectionEvent D (K1 d) (dualAction D d.lattice) H
        (supportSet D.p D.L (enlargedSet D) χ)}
  have hsub : {χ | χ ∈ charSample D.p D.L (enlargedSet D) H ∧
      Arith.RegularP D.p (enlargedSet D) (lowFields D) lowIntervals (regConst D).1
        (regConst D).2 H χ ∧
      ¬ DetGood D H (supportSet D.p D.L (enlargedSet D) χ)} ⊆ (⋃ T, A T) ∪ ⋃ d, B d := by
    rintro χ ⟨hcs, hreg, hng⟩
    rw [DetGood, not_and_or] at hng
    rcases hng with h | h
    · push Not at h
      obtain ⟨T, hT, hev⟩ := h
      exact Or.inl (Set.mem_iUnion.2 ⟨⟨T, hT⟩, hcs, hreg, hev⟩)
    · push Not at h
      obtain ⟨d, hev⟩ := h
      exact Or.inr (Set.mem_iUnion.2 ⟨d, hcs, hreg, hev⟩)
  have hfin : ((⋃ T, A T) ∪ ⋃ d, B d).Finite := hS.subset (by
    rintro χ (h | h)
    · obtain ⟨T, hT⟩ := Set.mem_iUnion.1 h
      exact hT.1
    · obtain ⟨d, hd⟩ := Set.mem_iUnion.1 h
      exact hd.1)
  have hc : (({χ | χ ∈ charSample D.p D.L (enlargedSet D) H ∧
      Arith.RegularP D.p (enlargedSet D) (lowFields D) lowIntervals (regConst D).1
        (regConst D).2 H χ ∧
      ¬ DetGood D H (supportSet D.p D.L (enlargedSet D) χ)}.ncard : ℕ) : ℝ) ≤
      ∑ T, ((A T).ncard : ℝ) + ∑ d, ((B d).ncard : ℝ) := by
    have h1 := (Set.ncard_le_ncard hsub hfin).trans (Set.ncard_union_le _ _)
    have h2 := Set.ncard_iUnion_le_of_fintype A
    have h3 := Set.ncard_iUnion_le_of_fintype B
    have : (({χ | χ ∈ charSample D.p D.L (enlargedSet D) H ∧
        Arith.RegularP D.p (enlargedSet D) (lowFields D) lowIntervals (regConst D).1
          (regConst D).2 H χ ∧
        ¬ DetGood D H (supportSet D.p D.L (enlargedSet D) χ)}.ncard : ℕ)) ≤
        ∑ T, (A T).ncard + ∑ d, (B d).ncard := h1.trans (Nat.add_le_add h2 h3)
    exact_mod_cast this
  calc _ ≤ (∑ T, ((A T).ncard : ℝ) + ∑ d, ((B d).ncard : ℝ)) * b ^ M :=
        mul_le_mul_of_nonneg_right hc (pow_nonneg hb0 M)
    _ = ∑ T, ((A T).ncard : ℝ) * b ^ M + ∑ d, ((B d).ncard : ℝ) * b ^ M := by
        rw [add_mul, Finset.sum_mul, Finset.sum_mul]
    _ ≤ ∑ T, CA T * sc D H + ∑ d, CB d * sc D H :=
        add_le_add (Finset.sum_le_sum fun T _ => eA T) (Finset.sum_le_sum fun d _ => eB d)
    _ = (∑ T, CA T + ∑ d, CB d) * sc D H := by rw [add_mul, Finset.sum_mul, Finset.sum_mul]

end B0199.Moment
