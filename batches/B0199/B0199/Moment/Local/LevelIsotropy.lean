module

public import B0199.Moment.Local.LevelConditions

public section

namespace B0199.Moment.Local

open B0198.Arithmetic B0198.Twists B0198.Cohomology B0199.Cyclic NumberField B0199.Moment
open Topology Filter

variable {D : Datum}

section Unit

variable (D)

@[expose] noncomputable def scaledInvUnit : (EndP D)ˣ where
  val := (D.p : ℚ_[D.p]) • lamInvP D
  inv := (D.p : ℚ_[D.p])⁻¹ • lam D
  val_inv := by
    rw [smul_mul_smul_comm, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Fact.out : D.p.Prime).ne_zero),
      one_smul, lamInvP_mul]
  inv_val := by
    rw [smul_mul_smul_comm, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Fact.out : D.p.Prime).ne_zero),
      one_smul, mul_lamInvP]

theorem scaledInvUnit_val : (scaledInvUnit D : EndP D) = (D.p : ℚ_[D.p]) • lamInvP D := rfl

theorem scaledInv_commute (a : ℕ) (g : Gal(D.L/D.F)) :
    Commute ((D.p : ℚ_[D.p]) • lamInvP D) (D.Z ^ a * D.ρ g) :=
  (((lamInvP_commute_Z D).pow_right a).mul_right (lamInvP_commute_rho D g)).smul_left _

end Unit

variable (d : LowDatum D) (χ : PChar D.p D.F D.L) (m : ℕ) (h : PairingLawsP d χ m)

theorem localCup_eq (v : B0198.Arithmetic.Place D.F)
    (x y : decomposition D.L v → Residue D d.lattice (m + 1)) (g k : decomposition D.L v) :
    (pairingLP d χ m h).localCup (localL D.F D.L v) x y g k =
      levelFormP d m (x g) (twistedAct D d.lattice (m + 1) χ g (y k)) :=
  rfl

theorem scaledInv_pow_lat (hOC : Algebra.OperatorCoefficients) (j : ℕ) :
    ∀ z ∈ Lat D d.lattice, (((D.p : ℚ_[D.p]) • lamInvP D) ^ j) z ∈ Lat D d.lattice := by
  induction j with
  | zero => intro z hz; simpa using hz
  | succ j ih =>
    intro z hz
    rw [pow_succ', mul_apply_eq_comp]
    exact scaledInv_lat D hOC d.lattice (B0199.Moment.lattice_stable d) _ (ih z hz)

theorem allowed_isotropic (hOC : Algebra.OperatorCoefficients) (v : B0198.Arithmetic.Place D.F)
    (x y : decomposition D.L v → Residue D d.lattice (m + 1))
    (hx : x ∈ localAllowed D d.lattice (m + 1) χ v)
    (hy : y ∈ localAllowed D d.lattice (m + 1) χ v) :
    IsBoundary ((pairingLP d χ m h).localCup (localL D.F D.L v) x y) := by
  classical
  have hp : D.p.Prime := Fact.out
  have hp0 : (D.p : ℚ_[D.p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hT := B0199.Moment.lattice_stable d
  obtain ⟨U, hUo, hUn, hU, hxU⟩ := hx
  obtain ⟨W, hWo, -, hW, hyW⟩ := hy
  have hcup : ∀ g k : decomposition D.L v,
      (pairingLP d χ m h).localCup (localL D.F D.L v) x y g k =
        rootOfUnityValue D (QuotientAddGroup.mk (D.β (formScale D d.lattice
          ((lamInvP D ^ (m + 1)) (U.1 g))) (twistP D.p D.ρ D.Z χ.1 g (W.1 k)))) := by
    intro g k
    rw [localCup_eq, hxU g, hyW k, twistedAct_mk, levelFormP_mk, levelPairing_eq]
  have hWc : ∀ g k : decomposition D.L v,
      twistP D.p D.ρ D.Z χ.1 g (W.1 k) = W.1 (g * k) - W.1 g :=
    fun g k => eq_sub_of_add_eq' (W.2.2 g k).symm
  by_cases hv : IsOld D.S v
  · set j := m + 1 with hj
    let eU : (EndP D)ˣ := scaledInvUnit D ^ j
    have heq : (eU : EndP D) = ((D.p : ℚ_[D.p]) • lamInvP D) ^ j :=
      Units.val_pow_eq_pow_val _ j
    have hcomm : ∀ (a : ℕ) (g : Gal(D.L/D.F)), Commute (eU : EndP D) (D.Z ^ a * D.ρ g) := by
      intro a g
      rw [heq]
      exact (scaledInv_commute D a g).pow_left j
    have heLat : ∀ z ∈ Lat D d.lattice, (eU : EndP D) z ∈ Lat D d.lattice := by
      rw [heq]
      exact scaledInv_pow_lat d hOC j
    have heZ : ∀ z, (eU : EndP D) (D.Z z) = D.Z ((eU : EndP D) z) := by
      intro z
      have e := congrArg (fun f : EndP D => f z) (hcomm 1 1).eq
      simpa [mul_apply_eq_comp] using e
    have heρ : ∀ g z, (eU : EndP D) (D.ρ g z) = D.ρ g ((eU : EndP D) z) := by
      intro g z
      have e := congrArg (fun f : EndP D => f z) (hcomm 0 g).eq
      simpa [mul_apply_eq_comp] using e
    let eL : SpaceP D.p D.n ≃ₗ[ℚ_[D.p]] SpaceP D.p D.n :=
      LinearEquiv.ofLinearMap (eU : EndP D) ((eU⁻¹ : (EndP D)ˣ) : EndP D)
        (LinearMap.ext fun z => congrArg (fun f : EndP D => f z) (Units.mul_inv eU))
        (LinearMap.ext fun z => congrArg (fun f : EndP D => f z) (Units.inv_mul eU))
    have hVcoc : ∀ g k : decomposition D.L v, (eU : EndP D) (U.1 (g * k)) =
        (eU : EndP D) (U.1 g) + localTwistP D.p D.L D.ρ D.Z v
          (χ.1.comp (decomposition D.L v).subtype) g ((eU : EndP D) (U.1 k)) := by
      intro g k
      rw [U.2.2 g k, map_add]
      congr 1
      have e := congrArg (fun f : EndP D => f (U.1 k))
        (hcomm (Multiplicative.toAdd (χ.1 g)).val g).eq
      exact e
    let V : cocyclesP D.p
        (localTwistP D.p D.L D.ρ D.Z v (χ.1.comp (decomposition D.L v).subtype)) :=
      ⟨fun g => (eU : EndP D) (U.1 g),
        (LinearMap.continuous_of_finiteDimensional _).comp U.2.1, hVcoc⟩
    have hCV : Submodule.Quotient.mk V ∈ D.C v (χ.1.comp (decomposition D.L v).subtype) :=
      D.stable eL heρ heZ v _ U V (fun _ => rfl) (hUo hv)
    have hVT : ∀ g, V.1 g ∈ d.lattice := fun g => B0199.Moment.lat_subset hT (heLat _ (hU g))
    have hWT : ∀ g, W.1 g ∈ d.lattice := fun g => B0199.Moment.lat_subset hT (hW g)
    obtain ⟨b, hb, hbe⟩ := (B0199.Moment.formScale_spec D hT).2.2.2.2 v hv
      (χ.1.comp (decomposition D.L v).subtype) V W hVT hWT hCV (hWo hv) j (Nat.succ_pos m)
    have ht : ∀ g k : decomposition D.L v,
        D.β (formScale D d.lattice ((eU : EndP D) (U.1 g))) (twistP D.p D.ρ D.Z χ.1 g (W.1 k)) ∈
          PadicInt.subring D.p := fun g k =>
      formScale_integral hT (heLat _ (hU g)) (lat_twist D d.lattice χ.1 g _ (hW k))
    have hrel : ∀ z, formScale D d.lattice ((lamInvP D ^ j) z) =
        ((D.p : ℚ_[D.p]) ^ j)⁻¹ • formScale D d.lattice ((eU : EndP D) z) := by
      intro z
      rw [heq, smul_pow, LinearMap.smul_apply, map_smul, smul_smul,
        inv_mul_cancel₀ (pow_ne_zero _ hp0), one_smul]
    refine ⟨fun g => rootValue D j ((b g).val : ℤ_[D.p]),
      hb.comp fun a => rootValue D j (a.val : ℤ_[D.p]), fun (g k : decomposition D.L v) => ?_⟩
    rw [hcup g k, hrel, map_smul, LinearMap.smul_apply, smul_eq_mul,
      rootOfUnityValue_mk D _ j ⟨_, ht g k⟩ (by
        rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hp0), one_mul])]
    change rootValue D j ((b g).val : ℤ_[D.p]) +
      Additive.ofMul ((g : Gal(D.L/D.F)) • Additive.toMul (rootValue D j ((b k).val : ℤ_[D.p]))) -
        rootValue D j ((b (g * k)).val : ℤ_[D.p]) = _
    rw [rootValue_smul, ← rootValue_add, ← rootValue_sub]
    apply rootValue_congr
    rw [← B0199.Moment.reductionP_coe D j ⟨_, ht g k⟩]
    change _ = reductionP D.p j
      (D.β (formScale D d.lattice (V.1 g)) (localTwistP D.p D.L D.ρ D.Z v
        (χ.1.comp (decomposition D.L v).subtype) g (W.1 k)))
    rw [hbe g k]
    simp only [map_sub, map_add, map_mul, map_natCast, ZMod.natCast_zmod_val]
  · have h0 := hUn hv
    rw [Submodule.Quotient.mk_eq_zero] at h0
    obtain ⟨x₀, hx₀⟩ := h0
    set c := formScale D d.lattice
    let Bq : decomposition D.L v → ℚ_[D.p] := fun g => D.β (c ((lamInvP D ^ (m + 1)) x₀)) (W.1 g)
    have hBq : Continuous Bq := (LinearMap.continuous_of_finiteDimensional _).comp W.2.1
    have hBloc : IsLocallyConstant fun g => (QuotientAddGroup.mk (Bq g) : Algebra.QpModZp D.p) := by
      rw [IsLocallyConstant.iff_eventually_eq]
      intro g0
      have ho : IsOpen (Metric.closedBall (0 : ℚ_[D.p]) 1) :=
        IsUltrametricDist.isOpen_closedBall 0 one_ne_zero
      have hc : Continuous fun g => Bq g - Bq g0 := hBq.sub continuous_const
      have hmem : (fun g => Bq g - Bq g0) g0 ∈ Metric.closedBall (0 : ℚ_[D.p]) 1 := by
        simp
      filter_upwards [hc.continuousAt.preimage_mem_nhds (ho.mem_nhds hmem)] with g hg
      rw [QuotientAddGroup.eq]
      show _ ∈ PadicInt.subring D.p
      rw [PadicInt.mem_subring_iff, neg_add_eq_sub, ← norm_neg, neg_sub]
      simpa using hg
    refine ⟨fun g => rootOfUnityValue D (QuotientAddGroup.mk (Bq g)),
      hBloc.comp (rootOfUnityValue D), fun (g k : decomposition D.L v) => ?_⟩
    rw [hcup g k]
    have e1 : D.β (c ((lamInvP D ^ (m + 1)) (U.1 g))) (twistP D.p D.ρ D.Z χ.1 g (W.1 k)) =
        Bq g + (cyclotomicP D.p D.L (g : Gal(D.L/D.F)) : ℚ_[D.p]) * Bq k - Bq (g * k) := by
      have hU0 : U.1 g = twistP D.p D.ρ D.Z χ.1 g x₀ - x₀ := hx₀ g
      rw [hU0, map_sub, map_sub, map_sub, LinearMap.sub_apply,
        beta_twist d χ (g : Gal(D.L/D.F)) (m + 1) x₀
        (W.1 k), hWc g k, map_sub]
      simp only [Bq]
      ring
    rw [e1]
    change rootOfUnityValue D (QuotientAddGroup.mk (Bq g)) +
      Additive.ofMul ((g : Gal(D.L/D.F)) •
        Additive.toMul (rootOfUnityValue D (QuotientAddGroup.mk (Bq k)))) -
          rootOfUnityValue D (QuotientAddGroup.mk (Bq (g * k))) = _
    rw [← rootOfUnityValue_cyclotomic, ← rootHom_apply, ← rootHom_apply, ← rootHom_apply,
      ← rootHom_apply, ← map_add, ← map_sub, ← QuotientAddGroup.mk_add, ← QuotientAddGroup.mk_sub]

end B0199.Moment.Local
