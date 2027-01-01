module

public import B0199.Moment.Cube.SplitLocal

@[expose] public section

noncomputable section

namespace B0199.Moment.Cube

open B0198.Arithmetic B0198.Twists B0199.Cyclic B0199.Moment
open scoped Pointwise

variable {D : Datum} {T : Set (SpaceP D.p D.n)}

theorem conj_mem_inertia {K L : Type} [Field K] [NumberField K] [Field L] [Algebra K L]
    (P : Ideal (NumberField.RingOfIntegers L)) (φ τ : Gal(L/K))
    (hφ : φ ∈ MulAction.stabilizer Gal(L/K) P) (hτ : τ ∈ P.inertia Gal(L/K)) :
    φ * τ * φ⁻¹ ∈ P.inertia Gal(L/K) := by
  rw [Ideal.mem_inertia] at hτ ⊢
  intro x
  have h := Ideal.smul_mem_pointwise_smul φ _ P (hτ (φ⁻¹ • x))
  rw [MulAction.mem_stabilizer_iff.mp hφ] at h
  simpa only [smul_sub, smul_inv_smul, mul_smul] using h

theorem crossed_tau_fixed (hT : Local.TameGeneratorP) (hζ : Main.ZetaSpec)
    (hTs : IsStableLatticeP D.p D.ρ D.Z T) {q : PrimeIdeal D.F} (hqS : q ∉ D.S)
    (hpq : (D.p : NumberField.RingOfIntegers D.F) ∉ q.asIdeal)
    (hN : Ideal.absNorm q.asIdeal ≡ 1 [MOD D.p]) (χ : PChar D.p D.F D.L)
    (hγ : Multiplicative.toAdd (χ.1 (selTau D q)) ≠ 0) (θ : Gal(D.L/D.F) → Residue D T 1)
    (hθ : IsLocallyConstant θ) (hc : ∀ g h, θ (g * h) = θ g + residueAct D T 1 g (θ h)) :
    residueAct D T 1 (selPhi D q) (θ (selTau D q)) = θ (selTau D q) := by
  have hp : D.p.Prime := Fact.out
  have : NeZero D.p := ⟨hp.ne_zero⟩
  have : Fact (1 < D.p) := ⟨hp.one_lt⟩
  have : Finite (Residue D T 1) := residue_finite hTs 1
  have hpM : ∀ x : Residue D T 1, D.p • x = 0 := fun x => by
    simpa using residue_pow_nsmul_eq_zero (D := D) (T := T) 1 x
  obtain ⟨hnorm, hφd, hφF, -⟩ := hT D q hpq
  obtain ⟨hP, hl⟩ := primeAbove_spec (L := D.L) q
  set τ := selTau D q
  set φ := selPhi D q
  set N := Ideal.absNorm q.asIdeal
  have hτI : τ ∈ inertiaAt D q := hnorm.1
  have triv : ∀ s ∈ inertiaAt D q, ∀ x, residueAct D T 1 s x = x := fun s hs x =>
    residueAct_eq_self T (rho_inertia hqS hs) x
  have h1 : θ 1 = 0 := by
    have e := hc 1 1
    rw [mul_one, residueAct_one] at e
    exact left_eq_add.mp e
  have hI : ∀ s ∈ inertiaAt D q, ∀ t, θ (s * t) = θ s + θ t := fun s hs t => by
    rw [hc, triv s hs]
  have hNp : (N : ZMod D.p) = 1 := by
    have e := (ZMod.natCast_eq_natCast_iff N 1 D.p).mpr hN
    rwa [Nat.cast_one] at e
  have hNs : ∀ x : Residue D T 1, N • x = x := fun x => by
    have e : N % D.p = 1 := by
      have h := hN
      unfold Nat.ModEq at h
      rw [h, Nat.mod_eq_of_lt hp.one_lt]
    rw [← nsmul_mod_eq (hpM x), e, one_nsmul]
  have hpow : ∀ k : ℕ, θ (τ ^ k) = k • θ τ := by
    intro k
    induction k with
    | zero => rw [pow_zero, h1, zero_smul]
    | succ k ih => rw [pow_succ, hI _ (pow_mem hτI k), ih, succ_nsmul]
  have hconjI : φ * τ * φ⁻¹ ∈ inertiaAt D q := conj_mem_inertia _ φ τ hφd hτI
  have hconj : θ (φ * τ * φ⁻¹) = residueAct D T 1 φ (θ τ) := by
    have e1 := hc (φ * τ) φ⁻¹
    have e2 := hc φ τ
    have e3 := hc φ φ⁻¹
    rw [mul_inv_cancel, h1] at e3
    rw [e1, e2, residueAct_mul, triv τ hτI]
    have e4 : θ φ + residueAct D T 1 φ (θ φ⁻¹) = 0 := e3.symm
    calc θ φ + residueAct D T 1 φ (θ τ) + residueAct D T 1 φ (θ φ⁻¹)
        = residueAct D T 1 φ (θ τ) + (θ φ + residueAct D T 1 φ (θ φ⁻¹)) := by abel
      _ = residueAct D T 1 φ (θ τ) := by rw [e4, add_zero]
  set g₀ := φ * τ * φ⁻¹ * (τ ^ N)⁻¹ with hg₀def
  have hg₀ : g₀ ∈ inertiaAt D q := mul_mem hconjI (inv_mem (pow_mem hτI N))
  have hinvN : θ ((τ ^ N)⁻¹) = -θ τ := by
    have e := hI (τ ^ N) (pow_mem hτI N) (τ ^ N)⁻¹
    rw [mul_inv_cancel, h1, hpow, hNs] at e
    exact (neg_eq_of_add_eq_zero_right e.symm).symm
  have hθg₀ : θ g₀ = residueAct D T 1 φ (θ τ) - θ τ := by
    rw [hg₀def, hI _ hconjI, hconj, hinvN, sub_eq_add_neg]
  have hχg₀ : Multiplicative.toAdd (χ.1 g₀) = 0 := by
    rw [hg₀def]
    simp only [map_mul, map_inv, map_pow, toAdd_mul, toAdd_inv, toAdd_pow, nsmul_eq_mul,
      hNp, one_mul]
    abel
  let ψ : (primeAbove D.L q).inertia Gal(D.L/D.F) →*
      Multiplicative (Residue D T 1 × ZMod D.p) :=
    { toFun := fun s => Multiplicative.ofAdd (θ s.1, Multiplicative.toAdd (χ.1 s.1))
      map_one' := by
        show Multiplicative.ofAdd (θ 1, Multiplicative.toAdd (χ.1 1)) = 1
        rw [h1, map_one, toAdd_one]
        rfl
      map_mul' := fun a b => by
        show Multiplicative.ofAdd (θ (a.1 * b.1), Multiplicative.toAdd (χ.1 (a.1 * b.1))) = _
        rw [hI a.1 a.2, map_mul, toAdd_mul]
        rfl }
  let _ : TopologicalSpace (Multiplicative (Residue D T 1 × ZMod D.p)) := ⊥
  have _ : DiscreteTopology (Multiplicative (Residue D T 1 × ZMod D.p)) := ⟨rfl⟩
  have hcont : Continuous ψ :=
    ((IsLocallyConstant.comp₂ hθ (χ.2.comp Multiplicative.toAdd) fun a b =>
      Multiplicative.ofAdd (a, b)).comp_continuous continuous_subtype_val).continuous
  have hpg : IsPGroup D.p (Multiplicative (Residue D T 1 × ZMod D.p)) := fun x =>
    ⟨1, by
      rw [pow_one, ← ofAdd_toAdd x, ← ofAdd_nsmul]
      have e : D.p • Multiplicative.toAdd x = 0 :=
        Prod.ext (by rw [Prod.smul_fst, Prod.fst_zero]; exact hpM _)
          (by rw [Prod.smul_snd, Prod.snd_zero, nsmul_eq_mul, ZMod.natCast_self, zero_mul])
      rw [e, ofAdd_zero]⟩
  obtain ⟨π, y, hπ, hy⟩ := exists_uniformiser_root (L := D.L) q hp.pos
  have hτy : τ y = (zetaL D : D.L) * y := hnorm.2 π y hπ hy
  have hmem := Local.inertia_image_cyclic q (primeAbove D.L q) hpq hP hl (zetaL D : D.L)
    (IsPrimitiveRoot.coe_units_iff.mpr (hζ D)) π y hy ⟨τ, hτI⟩ hτy _ ψ hcont hpg ⟨g₀, hg₀⟩
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hmem
  have e := congrArg Multiplicative.toAdd hk
  rw [toAdd_zpow] at e
  have e1 : k • θ τ = θ g₀ := congrArg Prod.fst e
  have e2 : k • Multiplicative.toAdd (χ.1 τ) = Multiplicative.toAdd (χ.1 g₀) :=
    congrArg Prod.snd e
  rw [hχg₀, zsmul_eq_mul] at e2
  have hk0 : (k : ZMod D.p) = 0 := (mul_eq_zero.mp e2).resolve_right hγ
  obtain ⟨j, rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd k D.p).mp hk0
  rw [← smul_smul, natCast_zsmul, hpM, hθg₀] at e1
  exact (sub_eq_zero.mp e1.symm)

end B0199.Moment.Cube
