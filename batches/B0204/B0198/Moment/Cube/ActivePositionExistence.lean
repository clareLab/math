module

public import B0198.Moment.Cube.ActivePositions
public import B0198.Moment.Cube.LiftLabels
public import B0198.RamifiedCharacters.Arithmetic.QuadraticTwistBound
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.FieldTheory.Galois.Infinite
public import Mathlib.Topology.Algebra.OpenSubgroup
public import Mathlib.FieldTheory.Galois.Profinite

@[expose] public section

noncomputable section

namespace B0198.Moment.Cube

open B0198.Arithmetic B0198.Twists B0198.Moment NumberField

variable {D : Datum}

theorem fixingSubgroup_residualField {T : Set (Space D.n)} (hT : IsStableLattice D.ρ T) :
    (residualField D T).fixingSubgroup = residueKernel hT.2 := by
  have : IsGalois D.F D.L := {}
  have hc : Subgroup.closure {g : Gal(D.L/D.F) | ∀ y ∈ Lat D T, D.ρ g y - y ∈ scaled D T 1} =
      residueKernel hT.2 := Subgroup.closure_eq (residueKernel hT.2)
  unfold residualField
  rw [hc]
  exact InfiniteGalois.fixingSubgroup_fixedField
    ⟨residueKernel hT.2, (residueKernel hT.2).isClosed_of_isOpen (isOpen_residueKernel hT)⟩

theorem finite_lowColumns {T : Set (Space D.n)} (hT : IsStableLattice D.ρ T) :
    {v | IsLowColumn D T v}.Finite := by
  have : IsGalois D.F D.L := {}
  have := residue_finite hT
  have hK := isOpen_residueKernel hT
  rw [← fixingSubgroup_residualField hT] at hK
  have := Subgroup.quotient_finite_of_isOpen _ hK
  let e : (Gal(D.L/D.F) ⧸ (residualField D T).fixingSubgroup → Residue D T 1) →
      Gal(D.L/D.F) → Residue D T 1 :=
    fun f g => f (QuotientGroup.mk g)
  refine (Set.finite_range e).subset fun v hv => ?_
  refine ⟨fun q => v q.out, funext fun g => ?_⟩
  obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul (residualField D T).fixingSubgroup g
  change v (QuotientGroup.mk g : Gal(D.L/D.F) ⧸ (residualField D T).fixingSubgroup).out = v g
  rw [hh]
  exact hv.2.2 g h h.2

theorem column_isLowColumn (d : LowDatum D) : IsLowColumn D d.lattice d.column := by
  have ex : ∃ s : Finset (Gal(D.L/D.F) → Residue D d.lattice 1),
      ∀ v, v ∈ s ↔ IsLowColumn D d.lattice v :=
    ⟨(finite_lowColumns (lowLattice_isStable d)).toFinset,
      fun v => (finite_lowColumns (lowLattice_isStable d)).mem_toFinset⟩
  exact (Classical.epsilon_spec ex d.column).mp d.2.2

theorem column_selTau (hS : IsEnlargedSet D (enlargedSet D)) (d : LowDatum D)
    {p : PrimeIdeal D.F} (hp : p ∉ enlargedSet D) : d.column (selTau D.L p) = 0 := by
  have hc := column_isLowColumn d
  have h1 : d.column 1 = 0 := by
    have e := hc.2.1 1 1
    rw [one_mul, residueAction_one (lowLattice_stable d)] at e
    exact add_left_cancel (e.symm.trans (add_zero _).symm)
  have hτ : selTau D.L p ∈ (residualField D d.lattice).fixingSubgroup := by
    rw [fixingSubgroup_residualField (lowLattice_isStable d)]
    show ∀ y ∈ Lat D d.lattice, D.ρ (selTau D.L p) y - y ∈ scaled D d.lattice 1
    intro y _
    obtain ⟨hP, hl⟩ := B0198.RamifiedCharacters.primeAbove_spec (L := D.L) p
    rw [D.unram p (fun h => hp (hS.1 h)) _ hP hl _
      (selTau_spec (L := D.L) p (odd_of_not_mem_enlargedSet hS hp)).1, one_apply_eq_self,
      sub_self]
    exact zero_mem _
  have e := hc.2.2 1 _ hτ
  rw [one_mul] at e
  rw [e, h1]

theorem eq_zero_of_inertiaLabel (hS : IsEnlargedSet D (enlargedSet D)) (d : LowDatum D)
    {θ : Gal(D.L/D.F) → Residue D d.lattice 2}
    (hcol : ∀ g, residueMap D d.lattice 2 1 (θ g) = d.column g) {p : PrimeIdeal D.F}
    (hp : p ∉ enlargedSet D) (h0 : inertiaLabel d 2 θ p = 0) : θ (selTau D.L p) = 0 := by
  have hred : reduction (T := d.lattice) 1 (θ (selTau D.L p)) = 0 := by
    obtain ⟨y, hy⟩ := QuotientAddGroup.mk_surjective (θ (selTau D.L p))
    have e1 := hcol (selTau D.L p)
    rw [column_selTau hS d hp, ← hy] at e1
    change residueMap D d.lattice 2 1 (toResidue D d.lattice 2 y) = 0 at e1
    rw [residueMap_mk (show 1 ≤ 2 by norm_num)] at e1
    rw [← hy]
    exact e1
  obtain ⟨x, hx⟩ := exists_doubling_of_reduction 1 _ hred
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
  have ex : ∃ s, ∃ y : Lat D d.lattice, θ (selTau D.L p) = toResidue D d.lattice 2 (2 • y) ∧
      s = toResidue D d.lattice 1 y := ⟨_, y, hx.symm, rfl⟩
  obtain ⟨y₁, h₁, h₂⟩ := Classical.epsilon_spec ex
  have h₂' : inertiaLabel d 2 θ p = toResidue D d.lattice 1 y₁ := h₂
  rw [h₁]
  change doubling 1 (toResidue D d.lattice 1 y₁) = 0
  rw [← h₂', h0, map_zero]

theorem cellLogLog_eq (X : ℕ) {p : PrimeIdeal D.F} (h : Real.exp (bOf X ^ 8) < primeNorm p) :
    cellLogLog X p = cellLevel X (cellOf X p) := by
  simp only [cellLogLog, cellLevel, cellOf]
  split_ifs with h0
  · exact absurd h0 (not_le.mpr h)
  · rfl

theorem one_lt_bOf {X : ℕ} (hX : 16 ≤ X) : 1 < bOf X := by
  have h16 : (16 : ℝ) ≤ X := by exact_mod_cast hX
  have hlog : Real.log 16 ≤ Real.log X := Real.log_le_log (by norm_num) h16
  have h4 : Real.log 16 = 4 * Real.log 2 := by
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]
    norm_num
  have he := Real.exp_one_lt_d9
  have h2 := Real.log_two_gt_d9
  have hpos : 0 < Real.log X := by linarith
  unfold bOf
  rw [Real.lt_log_iff_exp_lt hpos]
  linarith

theorem prefixInterval_le {k X : ℕ} (hk : 0 < k) (hb : 1 < bOf X) (i : Fin k) :
    (prefixInterval k X i).2 ≤ bOf X ^ (0.45 : ℝ) := by
  have hW : 0 ≤ bOf X ^ (0.45 : ℝ) - bOf X ^ (0.35 : ℝ) :=
    sub_nonneg.mpr (Real.rpow_le_rpow_of_exponent_le hb.le (by norm_num))
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hi : ((i : ℕ) : ℝ) + 1 ≤ k := by exact_mod_cast i.2
  have h : (((i : ℕ) : ℝ) + 1) * (bOf X ^ (0.45 : ℝ) - bOf X ^ (0.35 : ℝ)) / k ≤
      bOf X ^ (0.45 : ℝ) - bOf X ^ (0.35 : ℝ) := by
    rw [div_le_iff₀ hk', mul_comm _ (k : ℝ)]
    exact mul_le_mul_of_nonneg_right hi hW
  show bOf X ^ (0.35 : ℝ) + (((i : ℕ) : ℝ) + 1) *
    (bOf X ^ (0.45 : ℝ) - bOf X ^ (0.35 : ℝ)) / k ≤ bOf X ^ (0.45 : ℝ)
  linarith

theorem not_lt_of_mem_prefixInterval {k X : ℕ} (hb : 1 < bOf X) {i j : Fin k}
    {c : ℝ} (hi : c ≤ (prefixInterval k X i).2) (hj : (prefixInterval k X j).1 ≤ c)
    (hc : ∀ n : ℕ, 0 < n → n < k →
      c ≠ bOf X ^ (0.35 : ℝ) + n * (bOf X ^ (0.45 : ℝ) - bOf X ^ (0.35 : ℝ)) / k) :
    ¬ i < j := by
  intro hij
  have hW : 0 ≤ bOf X ^ (0.45 : ℝ) - bOf X ^ (0.35 : ℝ) :=
    sub_nonneg.mpr (Real.rpow_le_rpow_of_exponent_le hb.le (by norm_num))
  have hk' : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hij' : (i : ℕ) + 1 ≤ (j : ℕ) := Fin.lt_def.mp hij
  have hle : ((i : ℕ) : ℝ) + 1 ≤ ((j : ℕ) : ℝ) := by exact_mod_cast hij'
  have h : (((i : ℕ) : ℝ) + 1) * (bOf X ^ (0.45 : ℝ) - bOf X ^ (0.35 : ℝ)) / k ≤
      ((j : ℕ) : ℝ) * (bOf X ^ (0.45 : ℝ) - bOf X ^ (0.35 : ℝ)) / k := by
    rw [mul_div_assoc, mul_div_assoc]
    exact mul_le_mul_of_nonneg_right hle (div_nonneg hW hk')
  have hi' : c ≤ bOf X ^ (0.35 : ℝ) + (((i : ℕ) : ℝ) + 1) *
      (bOf X ^ (0.45 : ℝ) - bOf X ^ (0.35 : ℝ)) / k := hi
  have hj' : bOf X ^ (0.35 : ℝ) + ((j : ℕ) : ℝ) *
      (bOf X ^ (0.45 : ℝ) - bOf X ^ (0.35 : ℝ)) / k ≤ c := hj
  have hj0 : 0 < (j : ℕ) := by omega
  exact hc j hj0 j.2 (le_antisymm (by linarith) hj')

theorem exists_base (hS : IsEnlargedSet D (enlargedSet D)) (d : LowDatum D)
    (hsec : IsSectionData d (sectionData d)) {k : ℕ} (a : SquareClass D.F)
    (t : ActiveTuple k D.F) (hpre : ∀ i, t.1 i ∉ enlargedSet D) (hA : t.2.1 ∉ enlargedSet D)
    (hB : t.2.2 ∉ enlargedSet D) :
    ∃ c : SquareClass D.F, ∀ g, quadraticBit D.L a g = quadraticBit D.L c g +
      ∑ i, sectionScalar d (t.1 i) 1 g + sectionScalar d t.2.1 1 g +
        sectionScalar d t.2.2 1 g := by
  have spec : ∀ p, p ∉ enlargedSet D → IsLocallyConstant (sectionScalar d p 1) ∧
      ∀ g h, sectionScalar d p 1 (g * h) = sectionScalar d p 1 g + sectionScalar d p 1 h :=
    fun p hp => ⟨(sectionScalar_spec d hsec p (odd_of_not_mem_enlargedSet hS hp) hp).1,
      (sectionScalar_spec d hsec p (odd_of_not_mem_enlargedSet hS hp) hp).2.1⟩
  have hmul : ∀ i g h, sectionScalar d (t.1 i) 1 (g * h) =
      sectionScalar d (t.1 i) 1 g + sectionScalar d (t.1 i) 1 h := fun i =>
    (spec _ (hpre i)).2
  obtain ⟨c, hc⟩ := exists_squareClass_of_character (L := D.L)
    (fun g => quadraticBit D.L a g + (∑ i, sectionScalar d (t.1 i) 1 g +
      sectionScalar d t.2.1 1 g + sectionScalar d t.2.2 1 g))
    ((isLocallyConstant_quadraticBit a).add (((isLocallyConstant_finset_sum _ _
      fun i _ => (spec _ (hpre i)).1).add (spec _ hA).1).add (spec _ hB).1))
    (by
      intro g h
      simp only [quadraticBit_mul, hmul, (spec _ hA).2, (spec _ hB).2, Finset.sum_add_distrib]
      ring)
  refine ⟨c, fun g => ?_⟩
  have hcg : quadraticBit D.L c g = quadraticBit D.L a g + (∑ i, sectionScalar d (t.1 i) 1 g +
      sectionScalar d t.2.1 1 g + sectionScalar d t.2.2 1 g) := hc g
  rw [hcg]
  have h2 : (2 : ZMod 2) = 0 := by decide
  linear_combination (-(∑ i, sectionScalar d (t.1 i) 1 g + sectionScalar d t.2.1 1 g +
    sectionScalar d t.2.2 1 g)) * h2

theorem oddSupport_base (hS : IsEnlargedSet D (enlargedSet D)) (d : LowDatum D)
    (hsec : IsSectionData d (sectionData d)) {k : ℕ} {a c : SquareClass D.F}
    (t : ActiveTuple k D.F) (hpre : ∀ i, t.1 i ∈ oddSupport (enlargedSet D) a)
    (hA : t.2.1 ∈ oddSupport (enlargedSet D) a) (hB : t.2.2 ∈ oddSupport (enlargedSet D) a)
    (hpi : Function.Injective t.1) (hPA : ∀ i, t.1 i ≠ t.2.1) (hPB : ∀ i, t.1 i ≠ t.2.2)
    (hAB : t.2.1 ≠ t.2.2)
    (hc : ∀ g, quadraticBit D.L a g = quadraticBit D.L c g +
      ∑ i, sectionScalar d (t.1 i) 1 g + sectionScalar d t.2.1 1 g +
        sectionScalar d t.2.2 1 g) (q : PrimeIdeal D.F) :
    q ∈ oddSupport (enlargedSet D) c ↔ q ∈ oddSupport (enlargedSet D) a ∧ (∀ i, t.1 i ≠ q) ∧
      t.2.1 ≠ q ∧ t.2.2 ≠ q := by
  by_cases hqS : q ∈ enlargedSet D
  · exact ⟨fun h => absurd hqS h.1, fun h => absurd hqS h.1.1⟩
  have hq2 := odd_of_not_mem_enlargedSet hS hqS
  have hτ := (selTau_spec (L := D.L) q hq2).1
  have zero : ∀ r, r ∉ enlargedSet D → r ≠ q → sectionScalar d r 1 (selTau D.L q) = 0 :=
    fun r hr hrq => (sectionScalar_spec d hsec r (odd_of_not_mem_enlargedSet hS hr) hr).2.2.2 q
      hqS (Ne.symm hrq) _ hτ
  have one : ∀ r, r ∉ enlargedSet D → sectionScalar d r 1 (selTau D.L r) = 1 :=
    fun r hr => (sectionScalar_spec d hsec r (odd_of_not_mem_enlargedSet hS hr) hr).2.2.1
  have hbit : ∀ b : SquareClass D.F,
      q ∈ oddSupport (enlargedSet D) b ↔ quadraticBit D.L b (selTau D.L q) = 1 := fun b =>
    ⟨fun h => (quadraticBit_selTau_eq_one_iff b q hq2).mpr h.2,
      fun h => ⟨hqS, (quadraticBit_selTau_eq_one_iff b q hq2).mp h⟩⟩
  have hcτ := hc (selTau D.L q)
  by_cases hP : ∃ j, t.1 j = q
  · obtain ⟨j, rfl⟩ := hP
    rw [Finset.sum_eq_single j (fun i _ hij => zero _ (hpre i).1 fun e => hij (hpi e))
        (fun h => absurd (Finset.mem_univ j) h), one _ (hpre j).1,
      zero _ hA.1 (hPA j).symm, zero _ hB.1 (hPB j).symm, (hbit a).mp (hpre j)] at hcτ
    rw [hbit c]
    refine ⟨fun h => ?_, fun h => absurd rfl (h.2.1 j)⟩
    rw [h] at hcτ
    exact absurd hcτ (by decide)
  by_cases hA' : t.2.1 = q
  · subst hA'
    rw [Finset.sum_eq_zero fun i _ => zero _ (hpre i).1 (hPA i), one _ hA.1,
      zero _ hB.1 (Ne.symm hAB), (hbit a).mp hA] at hcτ
    rw [hbit c]
    refine ⟨fun h => ?_, fun h => absurd rfl h.2.2.1⟩
    rw [h] at hcτ
    exact absurd hcτ (by decide)
  by_cases hB' : t.2.2 = q
  · subst hB'
    rw [Finset.sum_eq_zero fun i _ => zero _ (hpre i).1 (hPB i), one _ hB.1,
      zero _ hA.1 hAB, (hbit a).mp hB] at hcτ
    rw [hbit c]
    refine ⟨fun h => ?_, fun h => absurd rfl h.2.2.2⟩
    rw [h] at hcτ
    exact absurd hcτ (by decide)
  have hne : ∀ i, t.1 i ≠ q := fun i e => hP ⟨i, e⟩
  rw [Finset.sum_eq_zero fun i _ => zero _ (hpre i).1 (hne i), zero _ hA.1 hA',
    zero _ hB.1 hB'] at hcτ
  simp only [add_zero] at hcτ
  rw [hbit c, hbit a, hcτ]
  exact ⟨fun h => ⟨h, hne, hA', hB'⟩, fun h => h.1⟩

open scoped Classical in
def gridRecordOf (D : Datum) (k X : ℕ) (p : PrimeIdeal D.F) : GridRecord D k :=
  (cellOf X p, fun m => decide (IsSplitIn ((levelFields D (k + 1)).get m) p))

open scoped Classical in
theorem mem_candidates_gridRecordOf {k X : ℕ} {p : PrimeIdeal D.F} (hp : p ∉ enlargedSet D)
    (hZ : Real.exp (bOf X ^ 8) < primeNorm p) :
    p ∈ candidates D k X (gridRecordOf D k X p) := by
  refine ⟨hp, hZ, rfl, fun m => ?_⟩
  exact (decide_eq_true_iff (p := IsSplitIn ((levelFields D (k + 1)).get m) p)).symm

theorem cell_injective_of_good {k X : ℕ} {a : SquareClass D.F} (ha : a ∈ Good D k X) :
    ∀ p ∈ largePrimes D X a, ∀ q ∈ largePrimes D X a, cellOf X p = cellOf X q → p = q := by
  intro p hp q hq e
  by_contra hne
  exact ha.2.1.2.2.2.1 p ⟨hp.1, hp.2⟩ q ⟨hq.1, hq.2⟩ hne e

theorem oddSupport_finite (S : Finset (PrimeIdeal D.F)) (a : SquareClass D.F) :
    (oddSupport S a).Finite :=
  (B0198.RamifiedCharacters.finite_nonzero_order (Quotient.out a)).subset fun _ hp h =>
    hp.2 (by rw [h]; exact ⟨0, (add_zero 0).symm⟩)

theorem activePositionExistence (hS : IsEnlargedSet D (enlargedSet D)) (d : LowDatum D)
    (hsec : IsSectionData d (sectionData d)) {k X : ℕ} (hk : 7 ≤ k) (hX : 16 ≤ X)
    {a : SquareClass D.F} (hreq : Req D k X a) {θ : Gal(D.L/D.F) → Residue D d.lattice 2}
    (hθ : θ ∈ representatives d 2 a)
    (hcol : ∀ g, residueMap D d.lattice 2 1 (θ g) = d.column g) (hfull : IsFull d 2 X a θ)
    (hend : ∀ p ∈ largePrimes D X a, ∀ i : ℕ, 0 < i → i < k →
      cellLevel X (cellOf X p) ≠ bOf X ^ (0.35 : ℝ) +
        i * (bOf X ^ (0.45 : ℝ) - bOf X ^ (0.35 : ℝ)) / k) :
    ∃ q : Σ fr : CubeFrame D, ActiveTuple fr.k D.F, ∃ h : q.1.d = d, q.1.k = k ∧ q.1.X = X ∧
      q.1.IsAdmissible q.2 ∧ q.1.twistAt q.2 = a ∧
      q.1.IsFirstEligible (q.1.strictLabel 2 q.2 (h ▸ θ)) := by
  obtain ⟨hpreq, pA, hpA, pB, hpB, hsA, hsB, hA1, hA2, hB1, hB2, hβ⟩ :=
    hreq d θ hθ hcol hfull
  have hb := one_lt_bOf hX
  have hk0 : 0 < k := by omega
  have hfin : (largePrimes D X a).Finite :=
    (oddSupport_finite (enlargedSet D) a).subset fun _ hp => hp.1
  have hne : ∀ i : Fin k,
      {p | p ∈ largePrimes D X a ∧ PrefixEligiblePrime d k X θ i p}.Nonempty := by
    intro i
    obtain ⟨p, hpL, hsp, hlab, hlo, hhi⟩ := hpreq i
    refine ⟨p, hpL, ⟨hpL.2, hsp⟩, eq_zero_of_inertiaLabel hS d hcol hpL.1.1 hlab, ?_, ?_⟩
    · rw [← cellLogLog_eq X hpL.2]
      exact hlo
    · rw [← cellLogLog_eq X hpL.2]
      exact hhi
  choose P hP hPmin using fun i =>
    Set.exists_min_image {p | p ∈ largePrimes D X a ∧ PrefixEligiblePrime d k X θ i p}
      (cellOf X) (hfin.subset fun p hp => hp.1) (hne i)
  let E2 : Set (PrimeIdeal D.F × PrimeIdeal D.F) :=
    {pq | pq.1 ∈ largePrimes D X a ∧ pq.2 ∈ largePrimes D X a ∧
      EndpointEligiblePrimes d k X θ pq.1 pq.2}
  have hfin2 : E2.Finite := (hfin.prod hfin).subset fun pq h => ⟨h.1, h.2.1⟩
  have hne2 : E2.Nonempty := by
    refine ⟨(pA, pB), hpA, hpB, ⟨hpA.2, hsA⟩, ⟨hpB.2, hsB⟩, ?_, ?_, ?_, ?_, hβ⟩
    · rw [← cellLogLog_eq X hpA.2]
      exact hA1
    · rw [← cellLogLog_eq X hpA.2]
      exact hA2
    · rw [← cellLogLog_eq X hpB.2]
      exact hB1
    · rw [← cellLogLog_eq X hpB.2]
      exact hB2
  obtain ⟨m₀, hm₀, hm₀min⟩ := Set.exists_min_image E2 (fun pq => cellOf X pq.1) hfin2 hne2
  obtain ⟨m, hm, hmmin⟩ := Set.exists_min_image {pq ∈ E2 | cellOf X pq.1 = cellOf X m₀.1}
    (fun pq => cellOf X pq.2) (hfin2.subset fun _ h => h.1) ⟨m₀, hm₀, rfl⟩
  have hlex : ∀ pq ∈ E2, cellOf X m.1 < cellOf X pq.1 ∨
      (cellOf X m.1 = cellOf X pq.1 ∧ cellOf X m.2 ≤ cellOf X pq.2) := by
    intro pq hpq
    rcases (hm₀min pq hpq).lt_or_eq with h | h
    · left
      rw [hm.2]
      exact h
    · exact Or.inr ⟨hm.2.trans h, hmmin pq ⟨hpq, h.symm⟩⟩
  have h45 : bOf X ^ (0.45 : ℝ) < bOf X ^ (0.72 : ℝ) :=
    Real.rpow_lt_rpow_of_exponent_lt hb (by norm_num)
  have h76 : bOf X ^ (0.76 : ℝ) < bOf X ^ (0.84 : ℝ) :=
    Real.rpow_lt_rpow_of_exponent_lt hb (by norm_num)
  have hEA := hm.1.2.2
  have hPinj : Function.Injective P := by
    intro i j e
    have hi := (hP i).2
    have hj := (hP j).2
    rw [e] at hi
    have hc := hend (P j) (hP j).1
    rcases lt_trichotomy i j with h | h | h
    · exact absurd h (not_lt_of_mem_prefixInterval hb hi.2.2.2 hj.2.2.1 hc)
    · exact h
    · exact absurd h (not_lt_of_mem_prefixInterval hb hj.2.2.2 hi.2.2.1 hc)
  have hPA : ∀ i, P i ≠ m.1 := by
    intro i e
    have h1 := (hP i).2.2.2.2
    rw [e] at h1
    have h2 := prefixInterval_le hk0 hb i
    linarith [hEA.2.2.1]
  have hPB : ∀ i, P i ≠ m.2 := by
    intro i e
    have h1 := (hP i).2.2.2.2
    rw [e] at h1
    have h2 := prefixInterval_le hk0 hb i
    linarith [hEA.2.2.1, hEA.2.2.2.1, hEA.2.2.2.2.1]
  have hAB : m.1 ≠ m.2 := by
    intro e
    have h1 := hEA.2.2.2.1
    rw [e] at h1
    linarith [hEA.2.2.2.2.1]
  let t : ActiveTuple k D.F := (P, m.1, m.2)
  have hoddP : ∀ i, P i ∈ oddSupport (enlargedSet D) a := fun i => (hP i).1.1
  have hoddA : m.1 ∈ oddSupport (enlargedSet D) a := hm.1.1.1
  have hoddB : m.2 ∈ oddSupport (enlargedSet D) a := hm.1.2.1.1
  obtain ⟨c, hc⟩ := exists_base hS d hsec a t (fun i => (hoddP i).1) hoddA.1 hoddB.1
  obtain ⟨I, hI⟩ : ∃ I : Finset (PrimeIdeal D.F), ∀ q, q ∈ I ↔
      q ∈ oddSupport (enlargedSet D) a ∧ (∀ i, P i ≠ q) ∧ m.1 ≠ q ∧ m.2 ≠ q := by
    classical
    exact ⟨(oddSupport_finite (enlargedSet D) a).toFinset.filter
      fun q => (∀ i, P i ≠ q) ∧ m.1 ≠ q ∧ m.2 ≠ q, fun q => by
        rw [Finset.mem_filter, Set.Finite.mem_toFinset]⟩
  let fr : CubeFrame D := ⟨d, k, X, fun i => gridRecordOf D k X (P i), gridRecordOf D k X m.1,
    gridRecordOf D k X m.2, I, c⟩
  have hIm : ∀ p : ↥I, (∀ i, P i ≠ p.1) ∧ m.1 ≠ p.1 ∧ m.2 ≠ p.1 := fun p =>
    ((hI p.1).mp p.2).2
  have hadm : fr.IsAdmissible t := by
    refine ⟨fun i => mem_candidates_gridRecordOf (hoddP i).1 (hP i).1.2,
      mem_candidates_gridRecordOf hoddA.1 hm.1.1.2,
      mem_candidates_gridRecordOf hoddB.1 hm.1.2.1.2, ?_, ?_⟩
    · rintro (p | i | _ | _) (p' | i' | _ | _) e <;>
        simp only [CubeFrame.primeAt] at e <;>
        first
        | rfl
        | exact congrArg Sum.inl (Subtype.ext e)
        | exact congrArg (fun j => Sum.inr (Sum.inl j)) (hPinj e)
        | exact absurd e ((hIm p).1 i').symm
        | exact absurd e (hIm p).2.1.symm
        | exact absurd e (hIm p).2.2.symm
        | exact absurd e ((hIm p').1 i)
        | exact absurd e (hIm p').2.1
        | exact absurd e (hIm p').2.2
        | exact absurd e (hPA i)
        | exact absurd e (hPA i').symm
        | exact absurd e (hPB i)
        | exact absurd e (hPB i').symm
        | exact absurd e hAB
        | exact absurd e hAB.symm
    · exact Set.ext fun q => (oddSupport_base hS d hsec t hoddP hoddA hoddB hPinj hPA hPB hAB
        hc q).trans (hI q).symm
  have htw : fr.twistAt t = a := squareClass_eq_of_quadraticBit (L := D.L) fun g =>
    (fr.twistAt_spec hS hsec t hadm g).trans (hc g).symm
  have hlarge : ∀ Q : Position fr, Real.exp (bOf X ^ 8) < primeNorm (fr.primeAt t Q) →
      fr.primeAt t Q ∈ largePrimes D X a := fun Q hQ =>
    ⟨by rw [← htw]; exact (fr.mem_oddSupport_twistAt hS hsec hadm _).mpr ⟨Q, rfl⟩, hQ⟩
  refine ⟨⟨fr, t⟩, rfl, rfl, rfl, hadm, htw, ?_⟩
  show fr.IsFirstEligible (fr.strictLabel 2 t θ)
  refine ⟨fun i => ⟨(fr.prefixEligible_iff hS hadm θ i _).mpr (hP i).2, fun Q hQ => ?_⟩,
    (fr.endpointEligible_iff hS hadm θ _ _).mpr hEA, fun Q Q' hQ => ?_⟩
  · have h := (fr.prefixEligible_iff hS hadm θ i Q).mp hQ
    rw [fr.positionCell_eq hadm Q]
    exact hPmin i _ ⟨hlarge Q h.1.1, h⟩
  · have h := (fr.endpointEligible_iff hS hadm θ Q Q').mp hQ
    rw [fr.positionCell_eq hadm Q, fr.positionCell_eq hadm Q']
    exact hlex (fr.primeAt t Q, fr.primeAt t Q') ⟨hlarge Q h.1.1, hlarge Q' h.2.1.1, h⟩

theorem activePositionChoice_of (hS : ∀ D : Datum, IsEnlargedSet D (enlargedSet D))
    (hsec : ∀ (D : Datum) (d : LowDatum D), IsSectionData d (sectionData d)) :
    ActivePositionChoice := by
  intro D d k hk
  refine ⟨16, fun X hX a ha θ hθ hcol hfull => ?_⟩
  intro Chosen
  exact ⟨fun q q' hq hq' => activePositionUniqueness_of hS hsec D d k X a
    (cell_injective_of_good ha) θ q q' hq hq',
    fun hend => activePositionExistence (hS D) d (hsec D d) hk hX ha.2.2 hθ hcol hfull hend⟩

end B0198.Moment.Cube
