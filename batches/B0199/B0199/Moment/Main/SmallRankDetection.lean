module

public import B0199.Moment.Main.DetectionMass
public import B0199.Moment.Local.PhaseConditions
public import B0199.Moment.Means.Conditions

@[expose] public section

noncomputable section

namespace B0199.Moment

open B0198.Arithmetic B0198.Twists B0198.Cohomology B0199.Cyclic NumberField Filter Topology

variable {D : Datum}

theorem eq_of_sub_mem_prime (q : PrimeIdeal D.F) (P : Ideal (𝓞 D.L))
    (hq : (D.p : 𝓞 D.F) ∉ q.asIdeal) [P.LiesOver q.asIdeal] {a b : 𝓞 D.L} (ha : a ^ D.p = 1)
    (hb : b ^ D.p = 1) (hab : a - b ∈ P) : a = b := by
  have hp : D.p.Prime := Fact.out
  have hbb : b * b ^ (D.p - 1) = 1 := by
    rw [← pow_succ', Nat.sub_add_cancel hp.one_le, hb]
  set c := a * b ^ (D.p - 1) with hc
  have hcp : c ^ D.p = 1 := by
    rw [hc, mul_pow, ha, ← pow_mul, mul_comm (D.p - 1) D.p, pow_mul, hb, one_pow, one_mul]
  have hc1 : c - 1 ∈ P := by
    have e : c - 1 = (a - b) * b ^ (D.p - 1) := by rw [hc, sub_mul, hbb]
    rw [e]
    exact P.mul_mem_right _ hab
  by_cases e : c = 1
  · calc a = a * (b * b ^ (D.p - 1)) := by rw [hbb, mul_one]
      _ = c * b := by rw [hc]; ring
      _ = b := by rw [e, one_mul]
  exfalso
  have prim : IsPrimitiveRoot c D.p := IsPrimitiveRoot.iff_orderOf.mpr (orderOf_eq_prime hcp e)
  have hm : Ideal.Quotient.mk P c = 1 := by
    rw [← map_one (Ideal.Quotient.mk P), Ideal.Quotient.eq]
    exact hc1
  have hsum := congrArg (Ideal.Quotient.mk P) (prim.geom_sum_eq_zero hp.one_lt)
  rw [map_sum, map_zero] at hsum
  simp only [map_pow, hm, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    mul_one] at hsum
  have hpP : (D.p : 𝓞 D.L) ∈ P := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast]
    exact hsum
  apply hq
  rw [Ideal.mem_of_liesOver P q.asIdeal, map_natCast]
  exact hpP

theorem frobenius_fixes_root (q : PrimeIdeal D.F) (hq : (D.p : 𝓞 D.F) ∉ q.asIdeal)
    (hN : Ideal.absNorm q.asIdeal ≡ 1 [MOD D.p]) {ξ : D.L} (hξ : ξ ^ D.p = 1) :
    selPhi D q ξ = ξ := by
  have over := B0198.RamifiedCharacters.primeAbove_spec (L := D.L) q
  have := over.2
  have hp : D.p.Prime := Fact.out
  have hφ := (selPhi_spec D q).1
  have hN' : Nat.card (𝓞 D.F ⧸ q.asIdeal) ≡ 1 [MOD D.p] := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply] at hN
    exact hN
  let a : 𝓞 D.L := ⟨ξ, IsIntegral.of_pow hp.pos (by rw [hξ]; exact isIntegral_one)⟩
  have ha : a ^ D.p = 1 := RingOfIntegers.ext hξ
  have hpow : a ^ Nat.card (𝓞 D.F ⧸ q.asIdeal) = a := by
    conv_lhs => rw [← Nat.mod_add_div (Nat.card (𝓞 D.F ⧸ q.asIdeal)) D.p]
    rw [pow_add, pow_mul, ha, one_pow, mul_one, hN', Nat.mod_eq_of_lt hp.one_lt, pow_one]
  have hφa : (selPhi D q • a) ^ D.p = 1 := by rw [← smul_pow', ha, smul_one]
  have hmem := hφ a
  rw [hpow] at hmem
  have e := eq_of_sub_mem_prime q (primeAbove D.L q) hq hφa ha hmem
  exact congrArg (fun t : 𝓞 D.L => (t : D.L)) e

theorem cyclotomicModP_selPhi (q : PrimeIdeal D.F) (hq : (D.p : 𝓞 D.F) ∉ q.asIdeal)
    (hN : Ideal.absNorm q.asIdeal ≡ 1 [MOD D.p]) : cyclotomicModP D (selPhi D q) = 1 :=
  cyclotomicModP_eq_one (frobenius_fixes_root q hq hN zeta_pow_p)

theorem isLocallyConstant_smul {U : Type} [AddCommGroup U] [DistribMulAction Gal(D.L/D.F) U]
    (hst : ∀ x : U, IsOpen (MulAction.stabilizer Gal(D.L/D.F) x : Set Gal(D.L/D.F))) (x : U) :
    IsLocallyConstant fun g : Gal(D.L/D.F) => g • x := by
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun g₀ => ?_
  have o : IsOpen ((fun k => g₀⁻¹ * k) ⁻¹' (MulAction.stabilizer Gal(D.L/D.F) x :
      Set Gal(D.L/D.F))) := (hst x).preimage (continuous_const.mul continuous_id)
  have m : g₀ ∈ (fun k => g₀⁻¹ * k) ⁻¹' (MulAction.stabilizer Gal(D.L/D.F) x :
      Set Gal(D.L/D.F)) := by
    change g₀⁻¹ * g₀ ∈ MulAction.stabilizer Gal(D.L/D.F) x
    rw [inv_mul_cancel]
    exact Subgroup.one_mem _
  refine Filter.mem_of_superset (o.mem_nhds m) fun k hk => ?_
  have e : (g₀⁻¹ * k) • x = x := hk
  rw [mul_smul, inv_smul_eq_iff] at e
  exact e

theorem isOpen_stabilizer_residue {T : Set (SpaceP D.p D.n)}
    (hT : IsStableLatticeP D.p D.ρ D.Z T) (x : Residue D T 1) :
    IsOpen (@MulAction.stabilizer Gal(D.L/D.F) (Residue D T 1) _
      (residueDistrib T).toMulAction x : Set Gal(D.L/D.F)) := by
  let _ := residueDistrib (D := D) T
  refine Subgroup.isOpen_mono (H₁ := residualKernel T) (fun g hg => ?_)
    (isOpen_residualKernel hT)
  rw [MulAction.mem_stabilizer_iff]
  exact hg.1 x

theorem isLocallyConstant_finset_sum {α β ι : Type} [TopologicalSpace α] [AddCommMonoid β]
    (s : Finset ι) (f : ι → α → β) (hf : ∀ i ∈ s, IsLocallyConstant (f i)) :
    IsLocallyConstant fun a => ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact IsLocallyConstant.const 0
  | insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (hf j (Finset.mem_insert_self j s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem dualAction_finset_sum (T : Set (SpaceP D.p D.n)) {ι : Type} (s : Finset ι)
    (g : Gal(D.L/D.F)) (f : ι → Residue D T 1 →+ ZMod D.p) :
    dualAction D T g (∑ i ∈ s, f i) = ∑ i ∈ s, dualAction D T g (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine AddMonoidHom.ext fun x => ?_
    rw [Finset.sum_empty, Finset.sum_empty, dualAction_apply, AddMonoidHom.zero_apply,
      AddMonoidHom.zero_apply, mul_zero]
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj, ← ih]
    refine AddMonoidHom.ext fun x => ?_
    rw [AddMonoidHom.add_apply, dualAction_apply, dualAction_apply, dualAction_apply,
      AddMonoidHom.add_apply, mul_add]

theorem residueAct_inertia {T : Set (SpaceP D.p D.n)} {q : PrimeIdeal D.F} (hq : q ∉ D.S)
    {g : Gal(D.L/D.F)} (hg : g ∈ (primeAbove D.L q).inertia Gal(D.L/D.F)) (x : Residue D T 1) :
    residueAct D T 1 g x = x :=
  (inertia_mem_residualKernel T hq hg).1 x

theorem smallRankDetection (hfib : Arith.CharacterFibres) (hbig : Arith.EnlargedSetSpec)
    (hsec : Local.SectionFamiliesP) (hcup : Local.CupReciprocityOdd)
    (htce : Local.TameCupErrorOdd) (hunr : Means.UnramifiedCupCoboundary) :
    Main.SmallRankDetectionP := by
  classical
  intro D H χ hcs hdg d l hA hB t₀ ht₀
  by_contra hne
  have hT := lattice_stable d
  obtain ⟨-, -, -, -, hsupp, -⟩ := hfib D.p D.F D.L (enlargedSet D) (hbig D).2.1
  set h := supportSet D.p D.L (enlargedSet D) χ with hh
  have hfin : h.Finite := (hsupp χ).1
  set Z := Real.exp (Real.log (Real.log H) ^ 8)
  set sF := hfin.toFinset.filter fun q => primeNorm q ≤ Z
  have hsF : ∀ t, t ∈ sF ↔ t ∈ smallPrimes D H h := by
    intro t
    simp [sF, smallPrimes, Z]
  have hS'h : ∀ q ∈ h, q ∉ enlargedSet D := fun q hq => hq.1
  have hSh : ∀ q ∈ h, q ∉ D.S := fun q hq hS => hq.1 ((hbig D).1 hS)
  have hph : ∀ q ∈ h, (D.p : 𝓞 D.F) ∉ q.asIdeal := fun q hq => ((hsupp χ).2 q hq).1
  have hNh : ∀ q ∈ h, Ideal.absNorm q.asIdeal ≡ 1 [MOD D.p] := fun q hq => ((hsupp χ).2 q hq).2
  have hsec' := hsec D d
  have secD := hsec'.2.1
  have secV := hsec'.1
  have hlfix : ∀ t ∈ sF, dualAction D d.lattice (selPhi D t) (l t) = l t := by
    intro t ht
    have htS := (hsF t).1 ht
    refine AddMonoidHom.ext fun x => ?_
    rw [dualAction_apply, cyclotomicModP_selPhi t (hph t htS.1) (hNh t htS.1), one_mul]
    have := hA t htS (residueAct D d.lattice 1 (selPhi D t)⁻¹ x)
    rw [← residueAct_mul, mul_inv_cancel, residueAct_one] at this
    exact this.symm
  have specR := fun t (ht : t ∈ sF) =>
    secD t (hS'h t ((hsF t).1 ht).1) (hNh t ((hsF t).1 ht).1) (l t) (hlfix t ht)
  set z : Gal(D.L/D.F) → (Residue D d.lattice 1 →+ ZMod D.p) := fun g =>
    ∑ t ∈ sF, sectionDual d t (l t) g with hz
  have hzc : ∀ g g', z (g * g') = z g + dualAction D d.lattice g (z g') := by
    intro g g'
    simp only [hz, dualAction_finset_sum]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun t ht => (specR t ht).2.1 g g'
  have hzl : IsLocallyConstant z := isLocallyConstant_finset_sum sF _ fun t ht => (specR t ht).1
  have hzin : ∀ r : PrimeIdeal D.F, r ∉ enlargedSet D → r ∉ sF →
      ∀ g ∈ (primeAbove D.L r).inertia Gal(D.L/D.F), z g = 0 := by
    intro r hr hrs g hg
    refine Finset.sum_eq_zero fun t ht => (specR t ht).2.2.2.1 r hr ?_ g hg
    rintro rfl
    exact hrs ht
  have hzτ : ∀ t ∈ sF, z (selTau D t) = l t := by
    intro t ht
    have htS := (hsF t).1 ht
    show ∑ t' ∈ sF, sectionDual d t' (l t') (selTau D t) = l t
    rw [Finset.sum_eq_single t]
    · exact (specR t ht).2.2.1
    · intro t' ht' hne'
      exact (specR t' ht').2.2.2.1 t (hS'h t htS.1) (Ne.symm hne') _
        (selTau_spec D t (hSh t htS.1)).1
    · intro h'
      exact absurd ht h'
  have ht₀F : t₀ ∈ sF := (hsF t₀).2 ht₀
  have ht₀h := ht₀.1
  apply hdg.2 d
  refine ⟨z, hzl, hzc, ⟨selTau D t₀, inertia_le_K1 hbig d (hS'h t₀ ht₀h)
    (selTau_spec D t₀ (hSh t₀ ht₀h)).1, by rw [hzτ t₀ ht₀F]; exact hne⟩, ?_, ?_⟩
  · intro q hq hor g hg
    refine hzin q hq (fun hqs => ?_) g hg
    have hqS := (hsF q).1 hqs
    rcases hor with h1 | h1
    · exact h1 hqS.1
    · exact absurd hqS.2 (not_le.2 h1)
  · intro i hi hZi hsplit
    have hiS' := hS'h i hi
    have hiS := hSh i hi
    have hip := hph i hi
    have hiN := hNh i hi
    have hiF : i ∉ sF := fun his => absurd ((hsF i).1 his).2 (not_le.2 hZi)
    have hφi : selPhi D i ∈ (K1 d).fixingSubgroup := hsplit _ (selPhi_spec D i).2
    have hφi0 : selPhi D i ∈ residualKernel d.lattice := by
      rw [← (residualField_spec hT).1]
      exact fixingSubgroup_anti (residualField_le_K1 d) hφi
    refine AddMonoidHom.ext fun s => ?_
    let _ : Module (ZMod D.p) (Residue D d.lattice 1) :=
      AddCommGroup.zmodModule (residue_one_p_smul d.lattice)
    let _ := residueDistrib (D := D) d.lattice
    have hst := isOpen_stabilizer_residue hT
    have hsfix : residueAct D d.lattice 1 (selPhi D i) s = s := hφi0.1 s
    obtain ⟨hul, huc, huτ, huin, hu3⟩ := secV i hiS' hiN s hsfix
    set u : Gal(D.L/D.F) → Residue D d.lattice 1 := sectionV d i s
    have hw : ∀ g g' x, z (g * g') x =
        z g x + cyclotomicModP D g * z g' (g⁻¹ • x) := by
      intro g g' x
      rw [hzc, AddMonoidHom.add_apply, dualAction_apply]
      rfl
    have hfinU := residue_finite hT 1
    set Zs := insert i sF
    have hZs : ∀ q ∈ Zs, (D.p : 𝓞 D.F) ∉ q.asIdeal ∧ Ideal.absNorm q.asIdeal ≡ 1 [MOD D.p] ∧
        ∀ g ∈ (primeAbove D.L q).inertia Gal(D.L/D.F), ∀ x : Residue D d.lattice 1,
          g • x = x := by
      intro q hq
      have hqh : q ∈ h := by
        rcases Finset.mem_insert.1 hq with rfl | hq'
        · exact hi
        · exact ((hsF q).1 hq').1
      exact ⟨hph q hqh, hNh q hqh, fun g hg x => residueAct_inertia (hSh q hqh) hg x⟩
    have hloc : ∀ v : B0198.Arithmetic.Place D.F, (∀ q ∈ Zs, v ≠ .inl q) →
        ∃ b : decomposition D.L v → ZMod D.p, IsLocallyConstant b ∧
          ∀ g h' : decomposition D.L v, (fun g h' => z g (g • u h')) g h' =
            b g + cyclotomicModP D g * b h' - b (g * h') := by
      intro v hv
      by_cases hold : IsOld (enlargedSet D) v
      · obtain ⟨x, hx⟩ := hu3 hsplit v hold
        refine ⟨fun g => -(z g.1 (g.1 • x)), ?_, fun g h' => ?_⟩
        · have h1 : IsLocallyConstant fun g : Gal(D.L/D.F) => z g (g • x) := by
            have hc : IsLocallyConstant fun g : Gal(D.L/D.F) => (z g, g • x) :=
              hzl.prodMk (isLocallyConstant_smul hst x)
            exact hc.comp fun p => p.1 p.2
          exact (h1.comp_continuous continuous_subtype_val).neg
        · show z g.1 (g.1 • u h'.1) = -(z g.1 (g.1 • x)) + cyclotomicModP D g.1 *
            -(z h'.1 (h'.1 • x)) - -(z (g.1 * h'.1) ((g.1 * h'.1) • x))
          have hx' : u h'.1 = residueAct D d.lattice 1 h'.1 x - x := hx h'.1 h'.2
          rw [hx']
          show z g.1 (g.1 • (h'.1 • x - x)) = _
          rw [hw, smul_sub, map_sub, mul_smul, inv_smul_smul]
          ring
      · obtain ⟨q, rfl⟩ : ∃ q, v = .inl q := by
          cases v with
          | inl q => exact ⟨q, rfl⟩
          | inr w => exact absurd trivial hold
        have hqS' : q ∉ enlargedSet D := hold
        have hqS : q ∉ D.S := fun hS => hqS' ((hbig D).1 hS)
        have hqi : q ≠ i := fun e => hv i (Finset.mem_insert_self i sF) (by rw [e])
        have hqF : q ∉ sF := fun hq => hv q (Finset.mem_insert_of_mem hq) rfl
        exact hunr D (Residue D d.lattice 1) hst u z hul hzl huc hw q
          (notMem_of_notMem_S hqS) (fun g hg x => residueAct_inertia hqS hg x)
          (fun g hg => ⟨huin q hqS' hqi g hg, hzin q hqS' hqF g hg⟩)
    have hfrob : ∀ q ∈ Zs, selPhi D q ∈ frobLifts D q := fun q _ => ⟨0, by rw [pow_zero, mul_one]⟩
    have hrec := hcup D (Residue D d.lattice 1) hst u z hul hzl huc hw Zs hZs hloc (selPhi D)
      hfrob
    have hterm : ∀ q ∈ Zs, relationError (selPhi D q) (selTau D q) (Ideal.absNorm q.asIdeal)
        (fun g h' => z g (g • u h')) = z (selPhi D q) (u (selTau D q)) -
          z (selTau D q) (u (selPhi D q)) := fun q hq =>
      htce D (Residue D d.lattice 1) hst u z hul hzl huc hw q (hZs q hq).1 (hZs q hq).2.1
        (hZs q hq).2.2 (selPhi D q) (hfrob q hq)
    rw [Finset.sum_congr rfl hterm, Finset.sum_insert hiF] at hrec
    have hτi : z (selTau D i) = 0 := hzin i hiS' hiF _ (selTau_spec D i hiS).1
    have hsum : ∑ t ∈ sF, (z (selPhi D t) (u (selTau D t)) - z (selTau D t) (u (selPhi D t))) =
        -∑ t ∈ sF, l t (sectionV d i s (selPhi D t)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun t ht => ?_
      have htS := (hsF t).1 ht
      have hti : t ≠ i := fun e => hiF (e ▸ ht)
      have hu0 : u (selTau D t) = 0 :=
        huin t (hS'h t htS.1) hti _ (selTau_spec D t (hSh t htS.1)).1
      rw [hu0, map_zero, zero_sub, hzτ t ht]
    have hB' := hB i ⟨hi, hZi⟩ hsplit s
    have hsetF : smallPrimes D H h = (sF : Set (PrimeIdeal D.F)) := by
      ext t
      rw [Finset.mem_coe, hsF]
    rw [hsetF, finsum_mem_coe_finset] at hB'
    have huτ' : u (selTau D i) = s := huτ
    rw [hsum, hB', neg_zero, add_zero, hτi, AddMonoidHom.zero_apply, sub_zero, huτ'] at hrec
    simpa using hrec

end B0199.Moment
