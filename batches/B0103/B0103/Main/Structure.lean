module

public import B0103.Main.LeastRootDegree
public import B0103.Basic.Torsion
public import Mathlib.Data.Int.GCD
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

@[expose] public section

namespace B0103

open Finset

variable {n p : ℕ} {e : Fin n → ℕ}

theorem one_le_liftWeight (hp : p.Prime) (ℓ : ℕ) : 1 ≤ liftWeight p ℓ :=
  Nat.mul_pos (by have := hp.two_le; omega) (pow_pos hp.pos ℓ)

theorem rootDegree_mono (p : ℕ) (e r : Fin n → ℕ) {R R' : ℕ} (h : R ≤ R') :
    rootDegree p e r R ≤ rootDegree p e r R' := by
  unfold rootDegree
  exact Nat.add_le_add_left (Finset.sum_le_sum_of_subset (Finset.Ico_subset_Ico_right h)) _

theorem le_rootDegree_add (hp : p.Prime) {r : Fin n → ℕ} (hr : r ∈ binomialIndices p e)
    {R : ℕ} (hR : 1 ≤ R) : R ≤ rootDegree p e r R + univ.sup e := by
  rw [← rootLiftData_degree hp hr hR]
  have h1 : ∑ ℓ ∈ range (univ.sup e), rootLiftCount p e r R ℓ ≤
      ∑ ℓ ∈ range (univ.sup e), rootLiftCount p e r R ℓ * liftWeight p ℓ :=
    Finset.sum_le_sum fun ℓ _ => Nat.le_mul_of_pos_right _ (one_le_liftWeight hp ℓ)
  have h2 : ∑ ℓ ∈ range (univ.sup e), rootLiftCount p e r R ℓ = R - initialLayer p e r R :=
    rootLiftData_totalLift hr
  obtain ⟨i, hi⟩ : ∃ i, r i ≠ 0 := by
    by_contra h
    push Not at h
    exact (mem_binomialIndices.1 hr).1 (funext h)
  have h3 := initialLayer_le_sub (p := p) (e := e) (R := R) (Nat.pos_of_ne_zero hi)
  have h4 : e i ≤ univ.sup e := Finset.le_sup (mem_univ i)
  have h5 := initialLayer_le p e r R
  show R ≤ ∑ i, r i + ∑ ℓ ∈ range (univ.sup e), rootLiftCount p e r R ℓ * liftWeight p ℓ +
    univ.sup e
  omega

theorem rootDegree_orderExponent_le {r : Fin n → ℕ} {k : ℕ} (h : 1 ≤ orderExponent p e r k) :
    rootDegree p e r (orderExponent p e r k) ≤ k :=
  Nat.findGreatest_of_ne_zero (P := fun R => rootDegree p e r R ≤ k) (n := k + univ.sup e)
    (m := orderExponent p e r k) rfl (by omega)

theorem le_orderExponent_iff (hp : p.Prime) {r : Fin n → ℕ} (hr : r ∈ binomialIndices p e)
    {k R : ℕ} (hR : 1 ≤ R) : R ≤ orderExponent p e r k ↔ rootDegree p e r R ≤ k := by
  constructor
  · intro h
    exact le_trans (rootDegree_mono p e r h) (rootDegree_orderExponent_le (by omega))
  · intro h
    have := le_rootDegree_add hp hr hR
    exact Nat.le_findGreatest (P := fun R => rootDegree p e r R ≤ k) (by omega) h

variable [NeZero p]

noncomputable def structureMap (p : ℕ) [NeZero p] (e : Fin n → ℕ) (k : ℕ) (r : Fin n → ℕ) :
    CyclicProduct p e → UnitAddCircle :=
  if 1 ≤ orderExponent p e r k then signedRootMap p e r (orderExponent p e r k) else 0

section Structure

variable {k : ℕ} {r : Fin n → ℕ}

theorem hasDegreeAtMost_structureMap (hp : p.Prime) (hr : r ∈ binomialIndices p e) :
    HasDegreeAtMost k (structureMap p e k r) := by
  unfold structureMap
  split_ifs with h
  · exact (hasDegreeAtMost_signedRootMap hp hr h).mono (rootDegree_orderExponent_le h)
  · exact HasDegreeAtMost.zero _

theorem structureMap_zero (hp : p.Prime) (hr : r ∈ binomialIndices p e) :
    structureMap p e k r 0 = 0 := by
  unfold structureMap
  split_ifs with h
  · exact signedRootMap_zero hp hr h
  · rfl

theorem nsmul_structureMap (hr : r ∈ binomialIndices p e) :
    p ^ orderExponent p e r k • structureMap p e k r = 0 := by
  unfold structureMap
  split_ifs with h
  · exact nsmul_signedRootMap hr
  · exact smul_zero _

theorem nsmul_structureMap_eq (hp : p.Prime) (hr : r ∈ binomialIndices p e)
    (h : 1 ≤ orderExponent p e r k) :
    p ^ (orderExponent p e r k - 1) • structureMap p e k r = binomialMap p e r := by
  unfold structureMap
  rw [ite_eq_left h]
  exact nsmul_signedRootMap_eq hp hr h

theorem multiFwdDiff_sum_zsmul_binomialMap_zero (hp : p.Prime) (c : (Fin n → ℕ) → ℤ)
    {s : Fin n → ℕ} (hs : s ∈ binomialIndices p e) :
    multiFwdDiff p e s (∑ r ∈ binomialIndices p e, c r • binomialMap p e r) 0 =
      ZMod.toAddCircle ((c s : ℤ) : ZMod p) := by
  rw [← multiFwdDiffHom_apply, map_sum, Finset.sum_apply, Finset.sum_eq_single s]
  · rw [map_zsmul, Pi.smul_apply, multiFwdDiffHom_apply,
      multiFwdDiff_binomialMap_zero hp (mem_binomialIndices.1 hs).2, ite_eq_left rfl, ← map_zsmul,
      zsmul_eq_mul, mul_one]
  · intro r hr hrs
    rw [map_zsmul, Pi.smul_apply, multiFwdDiffHom_apply,
      multiFwdDiff_binomialMap_zero hp (mem_binomialIndices.1 hr).2, ite_eq_right (Ne.symm hrs),
      smul_zero]
  · intro h
    exact absurd hs h

theorem binomialMap_ne_zero (hp : p.Prime) (hr : r ∈ binomialIndices p e) :
    binomialMap p e r ≠ 0 := by
  intro h
  have h1 := multiFwdDiff_binomialMap_zero (e := e) hp (mem_binomialIndices.1 hr).2 r
  rw [ite_eq_left rfl, h, ← multiFwdDiffHom_apply, map_zero, Pi.zero_apply] at h1
  have h2 := toAddCircle_intCast_ne_zero (p := p) (γ := 1)
    (by exact_mod_cast hp.not_dvd_one)
  rw [Int.cast_one] at h2
  exact h2 h1.symm

theorem addOrderOf_structureMap (hp : p.Prime) (hr : r ∈ binomialIndices p e) :
    addOrderOf (structureMap p e k r) = p ^ orderExponent p e r k := by
  have : Fact p.Prime := ⟨hp⟩
  by_cases h : 1 ≤ orderExponent p e r k
  · obtain ⟨l, hl⟩ : ∃ l, orderExponent p e r k = l + 1 := ⟨_, (Nat.sub_add_cancel h).symm⟩
    have h1 := nsmul_structureMap_eq (k := k) hp hr h
    have h2 := nsmul_structureMap (k := k) hr
    rw [hl, Nat.add_sub_cancel] at h1
    rw [hl] at h2 ⊢
    refine addOrderOf_eq_prime_pow ?_ h2
    rw [h1]
    exact binomialMap_ne_zero hp hr
  · have h0 : orderExponent p e r k = 0 := by omega
    unfold structureMap
    rw [ite_eq_right h, h0, pow_zero, addOrderOf_zero]

end Structure

variable {k : ℕ}

omit [NeZero p] in
theorem pow_nsmul_cyclicProduct (a : CyclicProduct p e) : p ^ univ.sup e • a = 0 := by
  funext i
  rw [Pi.smul_apply, nsmul_eq_mul, (ZMod.natCast_eq_zero_iff _ _).2
    (pow_dvd_pow p (Finset.le_sup (mem_univ i))), zero_mul, Pi.zero_apply]

theorem exists_sum_structureMap (hp : p.Prime) (he : Monotone e) :
    ∀ m (P : CyclicProduct p e → UnitAddCircle), HasDegreeAtMost k P → P 0 = 0 →
      p ^ m • P = 0 → ∃ A : (Fin n → ℕ) → ℕ,
        P = ∑ r ∈ binomialIndices p e, A r • structureMap p e k r := by
  intro m
  induction m with
  | zero =>
    intro P _ _ hP
    rw [pow_zero, one_smul] at hP
    exact ⟨0, by rw [hP]; simp⟩
  | succ m ih =>
    intro P hPk hP0 hPm
    obtain ⟨a, ha, hPa⟩ := exists_expansion hp (m + 1) P hPm hP0
    have hcmp := nsmul_expansion (e := e) hp (R := m + 1) (by omega) a
    rw [← hPa, Nat.add_sub_cancel] at hcmp
    have hPk' : HasDegreeAtMost k
        (∑ r ∈ binomialIndices p e, ∑ j ∈ Icc 1 (m + 1), a r j • signedRootMap p e r j) := by
      rw [← hPa]
      exact hPk
    have hl : ∀ r ∈ binomialIndices p e, a r (m + 1) ≠ 0 → m + 1 ≤ orderExponent p e r k :=
      fun r hr hne => (le_orderExponent_iff hp hr (by omega)).2
        (rootDegree_le_of_hasDegreeAtMost hp he a ha hPk' hr
          (Finset.mem_Icc.2 ⟨by omega, le_rfl⟩) hne)
    set c := ∑ r ∈ binomialIndices p e,
      (a r (m + 1) * p ^ (orderExponent p e r k - (m + 1))) • structureMap p e k r with hc
    have hpc : p ^ m • c = p ^ m • P := by
      rw [hcmp, hc, Finset.smul_sum]
      refine Finset.sum_congr rfl fun r hr => ?_
      by_cases h0 : a r (m + 1) = 0
      · simp [h0]
      · have hlr := hl r hr h0
        rw [smul_smul, show p ^ m * (a r (m + 1) * p ^ (orderExponent p e r k - (m + 1))) =
            a r (m + 1) * p ^ (orderExponent p e r k - 1) by
              rw [mul_left_comm, ← pow_add]
              congr 2
              omega,
          mul_smul, nsmul_structureMap_eq hp hr (by omega)]
    have hcdeg : HasDegreeAtMost k c :=
      HasDegreeAtMost.sum _ fun r hr => (hasDegreeAtMost_structureMap hp hr).nsmul _
    have hc0 : c 0 = 0 := by
      rw [hc, Finset.sum_apply]
      exact Finset.sum_eq_zero fun r hr => by
        rw [Pi.smul_apply, structureMap_zero hp hr, smul_zero]
    obtain ⟨A, hA⟩ := ih (P - c) (hPk.sub hcdeg) (by rw [Pi.sub_apply, hP0, hc0, sub_zero])
      (by rw [smul_sub, hpc, sub_self])
    refine ⟨fun r => A r + a r (m + 1) * p ^ (orderExponent p e r k - (m + 1)), ?_⟩
    rw [← sub_add_cancel P c, hA, hc, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r _ => (add_smul _ _ _).symm

theorem nsmul_eq_zero_of_hasDegreeAtMost {P : CyclicProduct p e → UnitAddCircle}
    (hP : HasDegreeAtMost k P) (hP0 : P 0 = 0) : p ^ (univ.sup e * k) • P = 0 := by
  funext x
  have h := nsmul_pow_sub_eq_zero (Nat.one_le_iff_ne_zero.2 (pow_ne_zero _ (NeZero.ne p)))
    pow_nsmul_cyclicProduct hP x
  rw [hP0, sub_zero, ← pow_mul] at h
  rw [Pi.smul_apply, h, Pi.zero_apply]

theorem dvd_of_sum_zsmul_eq_zero (hp : p.Prime) (D : (Fin n → ℕ) → ℤ)
    (h : ∑ r ∈ binomialIndices p e, D r • structureMap p e k r = 0) :
    ∀ r ∈ binomialIndices p e, ((p ^ orderExponent p e r k : ℕ) : ℤ) ∣ D r := by
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  suffices hs : ∀ t, (∀ r ∈ binomialIndices p e, p ^ t • D r • structureMap p e k r = 0) →
      ∀ r ∈ binomialIndices p e, D r • structureMap p e k r = 0 by
    intro r hr
    have h0 := hs ((binomialIndices p e).sup fun r => orderExponent p e r k) (fun r hr => by
      have hle : orderExponent p e r k ≤ (binomialIndices p e).sup
          fun r => orderExponent p e r k :=
        Finset.le_sup (f := fun r => orderExponent p e r k) hr
      rw [show (binomialIndices p e).sup (fun r => orderExponent p e r k) =
          ((binomialIndices p e).sup fun r => orderExponent p e r k) - orderExponent p e r k +
            orderExponent p e r k by omega, pow_add, mul_smul,
        smul_comm (p ^ orderExponent p e r k) (D r), nsmul_structureMap hr, smul_zero,
        smul_zero]) r hr
    rw [← addOrderOf_structureMap (k := k) hp hr]
    exact (addOrderOf_dvd_iff_zsmul_eq_zero).2 h0
  intro t
  induction t with
  | zero =>
    intro h0 r hr
    simpa using h0 r hr
  | succ t ih =>
    intro ht
    apply ih
    have hx : ∀ r, ∃ c : ℤ, r ∈ binomialIndices p e →
        p ^ t • D r • structureMap p e k r = c • binomialMap p e r := by
      intro r
      by_cases hr : r ∈ binomialIndices p e
      · by_cases hl : 1 ≤ orderExponent p e r k
        · have h1 := ht r hr
          rw [← natCast_zsmul, smul_smul] at h1
          have h2 := (addOrderOf_dvd_iff_zsmul_eq_zero).2 h1
          rw [addOrderOf_structureMap hp hr] at h2
          obtain ⟨l, hl'⟩ : ∃ l, orderExponent p e r k = l + 1 := ⟨_, (Nat.sub_add_cancel hl).symm⟩
          rw [hl'] at h2
          push_cast at h2
          have h3 : (p : ℤ) * (p : ℤ) ^ l ∣ (p : ℤ) * ((p : ℤ) ^ t * D r) := by
            have e1 : (p : ℤ) ^ (l + 1) = (p : ℤ) * (p : ℤ) ^ l := pow_succ' _ _
            have e2 : (p : ℤ) ^ (t + 1) * D r = (p : ℤ) * ((p : ℤ) ^ t * D r) := by ring
            rw [← e1, ← e2]
            exact h2
          obtain ⟨c, hc⟩ := (mul_dvd_mul_iff_left hp0).1 h3
          refine ⟨c, fun _ => ?_⟩
          have hb := nsmul_structureMap_eq (k := k) hp hr hl
          rw [hl', Nat.add_sub_cancel] at hb
          rw [← natCast_zsmul, smul_smul]
          push_cast
          rw [hc, mul_comm, mul_smul, ← Nat.cast_pow, natCast_zsmul, hb]
        · refine ⟨0, fun _ => ?_⟩
          have : structureMap p e k r = 0 := by
            unfold structureMap
            rw [ite_eq_right hl]
          rw [this, smul_zero, smul_zero, zero_smul]
      · exact ⟨0, fun h => absurd h hr⟩
    choose c hc using hx
    have hsum : ∑ r ∈ binomialIndices p e, c r • binomialMap p e r = 0 := by
      rw [← Finset.sum_congr rfl fun r hr => hc r hr, ← Finset.smul_sum, h, smul_zero]
    intro r hr
    have hread := multiFwdDiff_sum_zsmul_binomialMap_zero (e := e) hp c hr
    rw [hsum, ← multiFwdDiffHom_apply, map_zero, Pi.zero_apply] at hread
    have hdvd : (p : ℤ) ∣ c r := by
      by_contra hnd
      exact toAddCircle_intCast_ne_zero hnd hread.symm
    obtain ⟨q, hq⟩ := hdvd
    rw [hc r hr, hq, mul_comm, mul_smul, natCast_zsmul, nsmul_binomialMap, smul_zero]

theorem exists_unique_coefficients (hp : p.Prime) (he : Monotone e)
    {P : CyclicProduct p e → UnitAddCircle} (hP : HasDegreeAtMost k P) (hP0 : P 0 = 0) :
    ∃! A : (Fin n → ℕ) → ℕ, (∀ r ∉ binomialIndices p e, A r = 0) ∧
      (∀ r ∈ binomialIndices p e, A r < p ^ orderExponent p e r k) ∧
      P = ∑ r ∈ binomialIndices p e, A r • structureMap p e k r := by
  obtain ⟨A, hA⟩ := exists_sum_structureMap hp he _ P hP hP0
    (nsmul_eq_zero_of_hasDegreeAtMost hP hP0)
  refine ⟨fun r => if r ∈ binomialIndices p e then A r % p ^ orderExponent p e r k else 0,
    ⟨fun r hr => by simp [hr], fun r hr => by
      simp only [hr, ite_true]
      exact Nat.mod_lt _ (pow_pos (NeZero.pos p) _), ?_⟩, ?_⟩
  · rw [hA]
    refine Finset.sum_congr rfl fun r hr => ?_
    simp only [hr, ite_true]
    conv_lhs => rw [← Nat.mod_add_div (A r) (p ^ orderExponent p e r k)]
    rw [add_smul, mul_smul, smul_comm, nsmul_structureMap hr, smul_zero, add_zero]
  · rintro B ⟨hB0, hBlt, hBP⟩
    funext r
    by_cases hr : r ∈ binomialIndices p e
    · simp only [hr, ite_true]
      have hrel : ∑ r ∈ binomialIndices p e,
          ((B r : ℤ) - ((A r % p ^ orderExponent p e r k : ℕ) : ℤ)) • structureMap p e k r = 0 := by
        simp only [sub_smul, Finset.sum_sub_distrib, natCast_zsmul]
        rw [← hBP, sub_eq_zero, hA]
        refine Finset.sum_congr rfl fun r hr => ?_
        conv_lhs => rw [← Nat.mod_add_div (A r) (p ^ orderExponent p e r k)]
        rw [add_smul, mul_smul, smul_comm, nsmul_structureMap hr, smul_zero, add_zero]
      have hd := dvd_of_sum_zsmul_eq_zero hp _ hrel r hr
      have h2 := Nat.mod_lt (A r) (pow_pos (NeZero.pos p) (orderExponent p e r k))
      generalize A r % p ^ orderExponent p e r k = q at hd h2 ⊢
      have h1 := hBlt r hr
      have h3 := Int.eq_zero_of_abs_lt_dvd hd (abs_sub_lt_iff.2 ⟨by omega, by omega⟩)
      omega
    · simp only [hr, ite_false]
      exact hB0 r hr

theorem exists_div_unitAddCircle {m : ℕ} (hm : 1 ≤ m) (x : UnitAddCircle) :
    ∃ t : UnitAddCircle, m • t = x := by
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
  refine ⟨((y / m : ℝ) : UnitAddCircle), ?_⟩
  rw [← AddCircle.coe_nsmul, nsmul_eq_mul]
  congr 1
  have : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  field_simp

theorem roots_iff (hp : p.Prime) (he : Monotone e) {m : ℕ} (hm : 1 ≤ m)
    {P : CyclicProduct p e → UnitAddCircle} (_hP : HasDegreeAtMost k P) (A : (Fin n → ℕ) → ℕ)
    (hA : (P - fun _ => P 0) = ∑ r ∈ binomialIndices p e, A r • structureMap p e k r) :
    (∃ S : CyclicProduct p e → UnitAddCircle, HasDegreeAtMost k S ∧ m • S = P) ↔
      ∀ r ∈ binomialIndices p e,
        p ^ min (padicValNat p m) (orderExponent p e r k) ∣ A r := by
  have hpm : p ^ padicValNat p m ∣ m := by
    rw [Nat.padicValNat_def]
    exact pow_multiplicity_dvd p m
  constructor
  · rintro ⟨S, hS, hSP⟩
    have hS0 : (S - fun _ => S 0 : CyclicProduct p e → UnitAddCircle) 0 = 0 := by simp
    obtain ⟨B, hB⟩ := exists_sum_structureMap hp he _ _ (hS.sub (HasDegreeAtMost.const k _))
      hS0 (nsmul_eq_zero_of_hasDegreeAtMost (hS.sub (HasDegreeAtMost.const k _)) hS0)
    have hrel : ∑ r ∈ binomialIndices p e,
        ((A r : ℤ) - (m * B r : ℕ)) • structureMap p e k r = 0 := by
      simp only [sub_smul, Finset.sum_sub_distrib, natCast_zsmul]
      rw [← hA, sub_eq_zero]
      have : (P - fun _ => P 0) = m • (S - fun _ => S 0) := by
        rw [← hSP, smul_sub]
        funext x
        simp
      rw [this, hB, Finset.smul_sum]
      exact Finset.sum_congr rfl fun r _ => (mul_smul _ _ _).symm
    intro r hr
    have hd := dvd_of_sum_zsmul_eq_zero hp _ hrel r hr
    have h1 : ((p ^ min (padicValNat p m) (orderExponent p e r k) : ℕ) : ℤ) ∣
        ((p ^ orderExponent p e r k : ℕ) : ℤ) :=
      Int.natCast_dvd_natCast.2 (pow_dvd_pow p (min_le_right _ _))
    have h2 : ((p ^ min (padicValNat p m) (orderExponent p e r k) : ℕ) : ℤ) ∣
        ((m * B r : ℕ) : ℤ) :=
      Int.natCast_dvd_natCast.2 (dvd_mul_of_dvd_left
        ((pow_dvd_pow p (min_le_left _ _)).trans hpm) _)
    have h3 := dvd_add (h1.trans hd) h2
    rw [sub_add_cancel] at h3
    exact Int.natCast_dvd_natCast.1 h3
  · intro hdiv
    set s := padicValNat p m with hs
    have hmpos : m ≠ 0 := by omega
    obtain ⟨m', hm'⟩ := hpm
    have hcop : Nat.Coprime p m' := by
      have h := Nat.coprime_ordCompl hp hmpos
      rwa [Nat.factorization_def m hp, ← Nat.padicValNat_def, ← hs, hm',
        Nat.mul_div_cancel_left _ (pow_pos hp.pos _)] at h
    have hT : ∀ r ∈ binomialIndices p e, ∃ T : CyclicProduct p e → UnitAddCircle,
        HasDegreeAtMost k T ∧ m • T = A r • structureMap p e k r := by
      intro r hr
      obtain ⟨c, hc⟩ := hdiv r hr
      by_cases hsl : orderExponent p e r k ≤ s
      · refine ⟨0, HasDegreeAtMost.zero _, ?_⟩
        rw [smul_zero, hc, min_eq_right hsl, mul_comm, mul_smul, nsmul_structureMap hr,
          smul_zero]
      · have h1 : 1 < p ^ orderExponent p e r k :=
          Nat.one_lt_pow (by omega) hp.one_lt
        obtain ⟨u, -, hu⟩ := Nat.exists_mul_mod_eq_one_of_coprime
          (Nat.Coprime.pow_left (orderExponent p e r k) hcop).symm h1
        refine ⟨(c * u) • structureMap p e k r,
          (hasDegreeAtMost_structureMap hp hr).nsmul _, ?_⟩
        rw [← mul_smul, hc, min_eq_left (by omega)]
        have hq := Nat.mod_add_div (m' * u) (p ^ orderExponent p e r k)
        rw [hu] at hq
        have key : m * (c * u) = p ^ s * c + p ^ orderExponent p e r k *
            (p ^ s * c * (m' * u / p ^ orderExponent p e r k)) := by
          rw [hm']
          calc p ^ s * m' * (c * u) = p ^ s * c * (m' * u) := by ring
            _ = p ^ s * c * (1 + p ^ orderExponent p e r k *
                (m' * u / p ^ orderExponent p e r k)) := by conv_lhs => rw [← hq]
            _ = _ := by ring
        rw [key, add_smul, mul_smul (p ^ orderExponent p e r k),
          smul_comm (p ^ orderExponent p e r k), nsmul_structureMap hr, smul_zero, add_zero]
    choose! T hTk hTm using hT
    obtain ⟨t, ht⟩ := exists_div_unitAddCircle hm (P 0)
    refine ⟨(∑ r ∈ binomialIndices p e, T r) + fun _ => t, ?_, ?_⟩
    · exact (HasDegreeAtMost.sum _ hTk).add (HasDegreeAtMost.const k t)
    · rw [smul_add, Finset.smul_sum, Finset.sum_congr rfl hTm, ← hA]
      funext x
      simp [ht]

theorem polynomialMapStructure :
    ∀ p : ℕ, p.Prime → ∀ (n : ℕ) (e : Fin n → ℕ), (∀ i, 1 ≤ e i) → Monotone e → ∀ k : ℕ,
      ∃ Q : (Fin n → ℕ) → CyclicProduct p e → UnitAddCircle,
        (∀ r ∈ binomialIndices p e, HasDegreeAtMost k (Q r) ∧ Q r 0 = 0 ∧
          addOrderOf (Q r) = p ^ orderExponent p e r k ∧
          (1 ≤ orderExponent p e r k →
            p ^ (orderExponent p e r k - 1) • Q r = binomialMap p e r)) ∧
        (∀ P : CyclicProduct p e → UnitAddCircle, HasDegreeAtMost k P → P 0 = 0 →
          ∃! A : (Fin n → ℕ) → ℕ, (∀ r ∉ binomialIndices p e, A r = 0) ∧
            (∀ r ∈ binomialIndices p e, A r < p ^ orderExponent p e r k) ∧
            P = ∑ r ∈ binomialIndices p e, A r • Q r) ∧
        ∀ m : ℕ, 1 ≤ m → ∀ P : CyclicProduct p e → UnitAddCircle, HasDegreeAtMost k P →
          ∀ A : (Fin n → ℕ) → ℕ, (P - fun _ => P 0) = ∑ r ∈ binomialIndices p e, A r • Q r →
            ((∃ S : CyclicProduct p e → UnitAddCircle, HasDegreeAtMost k S ∧ m • S = P) ↔
              ∀ r ∈ binomialIndices p e,
                p ^ min (padicValNat p m) (orderExponent p e r k) ∣ A r) := by
  intro p hp n e _ he k
  have : NeZero p := ⟨hp.ne_zero⟩
  refine ⟨structureMap p e k, fun r hr => ⟨hasDegreeAtMost_structureMap hp hr,
    structureMap_zero hp hr, addOrderOf_structureMap hp hr,
    fun h => nsmul_structureMap_eq hp hr h⟩,
    fun P hP hP0 => exists_unique_coefficients hp he hP hP0,
    fun m hm P hP A hA => roots_iff hp he hm hP A hA⟩

end B0103
