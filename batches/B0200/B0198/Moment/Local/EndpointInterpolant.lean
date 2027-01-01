module

public import B0198.Moment.Local.LocalInterpolants
public import B0198.RamifiedCharacters.Arithmetic.ExplicitLocalCrossedHomomorphism
public import B0198.RamifiedCharacters.Arithmetic.QuadraticInertiaProduct

@[expose] public section

namespace B0198.Moment.Local

open B0198.Arithmetic B0198.Twists NumberField B0198.Moment B0198.RamifiedCharacters

def signMap {M : Type} [AddCommGroup M] (b : Bool) : M →+ M where
  toFun := sign b
  map_zero' := by cases b <;> simp [sign]
  map_add' x y := by cases b <;> simp [sign, add_comm]

theorem signMap_apply {M : Type} [AddCommGroup M] (b : Bool) (z : M) :
    signMap b z = if b then -z else z := rfl

theorem signMap_involutive {M : Type} [AddCommGroup M] (b : Bool) :
    Function.Involutive (signMap (M := M) b) := by
  intro z
  cases b <;> simp [signMap_apply]

variable {D : Datum}

theorem residueMap_signMap {T : Set (Space D.n)} {k l : ℕ} (hkl : l ≤ k) (b : Bool)
    (x : Residue D T k) :
    residueMap D T k l (signMap b x) = signMap b (residueMap D T k l x) := by
  cases b <;> simp [signMap_apply, residueMap_neg hkl]

theorem corner_unique (d : LowDatum D) {p : PrimeIdeal D.F} (odd : (2 : 𝓞 D.F) ∉ p.asIdeal)
    {K k : ℕ} (hK : 0 < K) (hk : k ≤ K)
    (hρ : ∀ g : decomposition D.L (.inl p), ∀ y ∈ Lat D d.lattice,
      D.ρ g.1 y - y ∈ scaled D d.lattice K)
    (τ φ : decomposition D.L (.inl p)) (hτ : τ.1 = selTau D.L p)
    (hy : ∀ c : 𝓞 D.L, φ.1 • c - c ^ Nat.card (𝓞 D.F ⧸ p.asIdeal) ∈ primeAbove D.L p)
    (a : SquareClass D.F) (b t : Bool)
    (hχτ : quadraticCharacter D.L a τ.1 = if b then -1 else 1)
    (hχφ : quadraticCharacter D.L a φ.1 = if b || !t then 1 else -1)
    (u v : Residue D d.lattice k) {X Y : decomposition D.L (.inl p) → Residue D d.lattice k}
    (hX : ∀ g h, X (g * h) = X g + twistedAction D d.lattice k a g.1 (X h))
    (hY : ∀ g h, Y (g * h) = Y g + twistedAction D d.lattice k a g.1 (Y h))
    (Xτ : X τ = u + signMap (!b) u) (Xφ : X φ = v - signMap (!b) v)
    (Yτ : Y τ = u + signMap (!b) u) (Yφ : Y φ = v - signMap (!b) v) : X = Y := by
  have hT := lowDatum_stable d
  have over := primeAbove_spec (L := D.L) p
  have hx : τ.1 ∈ (primeAbove D.L p).inertia Gal(D.L/D.F) := by
    rw [hτ]
    exact (selTau_spec p odd).1
  have mx : ∃ c : D.F, ∃ z : D.L, z ^ 2 = algebraMap D.F D.L c ∧ τ.1 z ≠ z := by
    rw [hτ]
    exact (selTau_spec p odd).2
  obtain ⟨π, lπ, -, πx, πy, -⟩ := quadratic_inertia_product D.F D.L p (primeAbove D.L p) odd
    over.1 over.2 τ φ hx mx hy K hK
  let ρ : decomposition D.L (.inl p) →* ℤˣ :=
    (quadraticCharacter D.L a).comp (decomposition D.L (.inl p)).subtype
  have lρ : IsLocallyConstant ρ :=
    (quadraticCharacter_locallyConstant (D := D) a).comp_continuous continuous_subtype_val
  have act : ∀ g z, twistedAction D d.lattice k a g.1 z = ρ g • z := fun g z => by
    rw [twistedAction_of_trivial hT hk (hρ g), Units.smul_def]
    rfl
  have exp : ∀ z : ℤˣ, z ^ (2 ^ K : ℕ) = 1 := by
    intro z
    obtain ⟨K', rfl⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩
    rw [pow_succ, pow_mul, Int.units_sq]
  have kill : ∀ z : Residue D d.lattice k, (2 ^ K : ℕ) • z = 0 := by
    intro z
    rw [show 2 ^ K = 2 ^ (K - k) * 2 ^ k by rw [← pow_add, Nat.sub_add_cancel hk], mul_nsmul,
      residue_pow_smul]
  have sq : ρ τ ^ 2 = 1 := Int.units_sq _
  have ax : ∀ z : Residue D d.lattice k, ρ τ • z = -signMap (!b) z := by
    intro z
    change quadraticCharacter D.L a τ.1 • z = _
    rw [hχτ]
    cases b <;> simp [signMap_apply]
  have ay : ∀ z : Residue D d.lattice k, ρ φ • z = if t then signMap (!b) z else z := by
    intro z
    change quadraticCharacter D.L a φ.1 • z = _
    rw [hχφ]
    cases b <;> cases t <;> simp [signMap_apply]
  obtain ⟨-, -, -, -, uniq⟩ := explicit_local_crossed_homomorphism D.F D.L p (primeAbove D.L p)
    odd over.1 over.2 τ φ hx mx hy K hK π lπ πx πy exp kill ρ lρ sq (signMap (!b))
    (signMap_involutive _) t ax ay u v
  rw [uniq X (fun g h => (hX g h).trans (congrArg (X g + ·) (act g (X h)))) Xτ Xφ,
    uniq Y (fun g h => (hY g h).trans (congrArg (Y g + ·) (act g (Y h)))) Yτ Yφ]

open B0198.RamifiedCharacters in
def EndpointLocalInterpolantLift : Prop :=
  ∀ (D : B0198.Moment.Datum) (d : B0198.Moment.LowDatum D) (j : ℕ), 1 ≤ j →
  ∀ p : PrimeIdeal D.F, (2 : 𝓞 D.F) ∉ p.asIdeal → p ∉ D.S →
    (∀ g : decomposition D.L (.inl p), ∀ y ∈ B0198.Moment.Lat D d.lattice,
      D.ρ g.1 y - y ∈ B0198.Moment.scaled D d.lattice (j + 3)) →
  ∀ τ φ : decomposition D.L (.inl p), τ.1 = B0198.Moment.selTau D.L p →
    (∀ c : 𝓞 D.L, φ.1 • c - c ^ Nat.card (𝓞 D.F ⧸ p.asIdeal) ∈ primeAbove D.L p) →
  ∀ {N ι : Type} [AddCommGroup N], (∀ z : N, (2 ^ (j + 3) : ℕ) • z = 0) →
  ∀ A : decomposition D.L (.inl p) →* AddMonoid.End N, IsLocallyConstant A →
    (∀ g, A g ^ (2 ^ (j + 3)) = 1) →
  ∀ σ : N →+ N, Function.Involutive σ → ∀ t : Bool,
    (∀ z, A τ z = -σ z) → (∀ z, A φ z = if t then σ z else z) →
  ∀ (sel : ι → Bool) (a : ι → SquareClass D.F)
    (s : ι → N →+ B0198.Moment.Residue D d.lattice (j + 3)),
    (∀ ε g x, s ε (A g x) = B0198.Moment.twistedAction D d.lattice (j + 3) (a ε) g.1 (s ε x)) →
    (∀ ε z, s ε (σ z) = if sel ε then s ε z else -s ε z) →
    (∀ ε, quadraticCharacter D.L (a ε) τ.1 = if sel ε then -1 else 1) →
    (∀ ε, quadraticCharacter D.L (a ε) φ.1 = if sel ε || !t then 1 else -1) →
    (∀ ε, sel ε = false → Even (ord p (Quotient.out (a ε)))) →
  ∀ c : ι → decomposition D.L (.inl p) → B0198.Moment.Residue D d.lattice j,
    (∀ ε, c ε ∈ B0198.Moment.localAllowed d j (a ε) (.inl p)) →
  ∀ Tτ Tφ : N, (∀ ε, B0198.Moment.residueMap D d.lattice (j + 3) j (s ε (Tτ + σ Tτ)) = c ε τ ∧
      B0198.Moment.residueMap D d.lattice (j + 3) j (s ε (Tφ - σ Tφ)) = c ε φ) →
  ∃ C : decomposition D.L (.inl p) → N, IsLocallyConstant C ∧
    (∀ g h, C (g * h) = C g + A g (C h)) ∧ C τ = Tτ + σ Tτ ∧ C φ = Tφ - σ Tφ ∧
    (∀ π : decomposition D.L (.inl p) →* InertiaProduct (j + 3), IsLocallyConstant π →
      π τ = inertiaBasis (j + 3) → π φ = frobeniusBasis (j + 3) →
      ∀ g h, π g = π h → C g = C h) ∧
    ∀ ε, (fun g => s ε (C g)) ∈ B0198.Moment.localAllowed d (j + 3) (a ε) (.inl p) ∧
      ∀ g, B0198.Moment.residueMap D d.lattice (j + 3) j (s ε (C g)) = c ε g

theorem endpoint_local_interpolant_lift (hcol : Main.LocalColumnLaws) :
    EndpointLocalInterpolantLift := by
  intro D d j hj p odd hS hρ τ φ hτ hy N ι _ hN A hA hexp σ hσ t hAτ hAφ sel a s heq hsσ
    hχτ hχφ hev c hc Tτ Tφ hT
  classical
  have hT' := lowDatum_stable d
  have over := primeAbove_spec (L := D.L) p
  have hx : τ.1 ∈ (primeAbove D.L p).inertia Gal(D.L/D.F) := by
    rw [hτ]
    exact (selTau_spec p odd).1
  have mx : ∃ c : D.F, ∃ z : D.L, z ^ 2 = algebraMap D.F D.L c ∧ τ.1 z ≠ z := by
    rw [hτ]
    exact (selTau_spec p odd).2
  obtain ⟨π₀, lπ₀, -, πx, πy, πI⟩ := quadratic_inertia_product D.F D.L p (primeAbove D.L p)
    odd over.1 over.2 τ φ hx mx hy (j + 3) (by omega)
  let A' := A.toHomUnits
  let _ : DistribMulAction A'.range N :=
    { smul := fun q z => ((q : (AddMonoid.End N)ˣ) : AddMonoid.End N) z
      one_smul := fun _ => rfl
      mul_smul := fun _ _ _ => rfl
      smul_zero := fun q => map_zero _
      smul_add := fun q _ _ => map_add _ _ _ }
  let ρ : decomposition D.L (.inl p) →* A'.range := A'.rangeRestrict
  have expQ : ∀ q : A'.range, q ^ (2 ^ (j + 3) : ℕ) = 1 := by
    rintro ⟨q, g, rfl⟩
    apply Subtype.ext
    apply Units.ext
    simp only [SubgroupClass.coe_pow, Units.val_pow_eq_pow_val, OneMemClass.coe_one,
      Units.val_one]
    exact hexp g
  have lρ : IsLocallyConstant ρ := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro g
    filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp hA g] with h e
    exact Subtype.ext (Units.ext e)
  have hAτ2 : A τ * A τ = 1 := DFunLike.ext _ _ fun z => by
    rw [end_mul_apply, hAτ, hAτ, map_neg, neg_neg, hσ]
    rfl
  have sqρ : ρ τ ^ 2 = 1 := by
    apply Subtype.ext
    apply Units.ext
    simp only [OneMemClass.coe_one, Units.val_one, pow_two]
    exact hAτ2
  have ax : ∀ z : N, ρ τ • z = -σ z := fun z => hAτ z
  have ay : ∀ z : N, ρ φ • z = if t then σ z else z := fun z => hAφ z
  obtain ⟨C, lC, cC, Cτ, Cφ, -, fibre⟩ := prescribed_crossed_homomorphism D.F D.L p
    (primeAbove D.L p) odd over.1 over.2 τ φ hx mx hy (j + 3) (by omega) expQ hN ρ lρ sqρ σ hσ t
    ax ay Tτ Tφ
  obtain ⟨-, -, -, -, uniq₀⟩ := explicit_local_crossed_homomorphism D.F D.L p (primeAbove D.L p)
    odd over.1 over.2 τ φ hx mx hy (j + 3) (by omega) π₀ lπ₀ πx πy expQ hN ρ lρ sqρ σ hσ t
    ax ay Tτ Tφ
  have key : ∃ C : decomposition D.L (.inl p) → N, IsLocallyConstant C ∧
      (∀ g h, C (g * h) = C g + A g (C h)) ∧ C τ = Tτ + σ Tτ ∧ C φ = Tφ - σ Tφ ∧
      (∀ π : decomposition D.L (.inl p) →* InertiaProduct (j + 3), IsLocallyConstant π →
        π τ = inertiaBasis (j + 3) → π φ = frobeniusBasis (j + 3) →
        ∀ g h, π g = π h → C g = C h) ∧
      ∀ g, C g = cyclicSum t (Tτ + σ Tτ) (Tφ - σ Tφ) (π₀ g) :=
    ⟨C, lC, cC, Cτ, Cφ, fibre, congrFun (uniq₀ C cC Cτ Cφ)⟩
  clear C lC cC Cτ Cφ fibre uniq₀
  obtain ⟨C, lC, cC', Cτ, Cφ, fibre, Cform⟩ := key
  refine ⟨C, lC, cC', Cτ, Cφ, fibre, fun ε => ?_⟩
  have crossedS : ∀ g h, s ε (C (g * h)) =
      s ε (C g) + twistedAction D d.lattice (j + 3) (a ε) g.1 (s ε (C h)) := by
    intro g h
    rw [cC', map_add, heq]
  have Sτ : s ε (Tτ + σ Tτ) = s ε Tτ + signMap (!sel ε) (s ε Tτ) := by
    rw [map_add, hsσ]
    cases sel ε <;> simp [signMap_apply]
  have Sφ : s ε (Tφ - σ Tφ) = s ε Tφ - signMap (!sel ε) (s ε Tφ) := by
    rw [map_sub, hsσ]
    cases sel ε <;> simp [signMap_apply]
  have lift : ∀ g, residueMap D d.lattice (j + 3) j (s ε (C g)) = c ε g := by
    have R0τ : residueMap D d.lattice (j + 3) j (s ε (Tτ + σ Tτ)) =
        residueMap D d.lattice (j + 3) j (s ε Tτ) +
          signMap (!sel ε) (residueMap D d.lattice (j + 3) j (s ε Tτ)) := by
      rw [Sτ, residueMap_add (by omega), residueMap_signMap (by omega)]
    have R0φ : residueMap D d.lattice (j + 3) j (s ε (Tφ - σ Tφ)) =
        residueMap D d.lattice (j + 3) j (s ε Tφ) -
          signMap (!sel ε) (residueMap D d.lattice (j + 3) j (s ε Tφ)) := by
      rw [Sφ, residueMap_sub (by omega), residueMap_signMap (by omega)]
    have e := corner_unique d odd (K := j + 3) (k := j) (by omega) (by omega) hρ τ φ hτ hy
      (a ε) (sel ε) t (hχτ ε) (hχφ ε) _ _
      (X := fun g => residueMap D d.lattice (j + 3) j (s ε (C g))) (Y := c ε)
      (fun g h => by
        rw [crossedS, residueMap_add (by omega), residueMap_twisted hT' (by omega)])
      (localAllowed_crossed d j (a ε) _ (hc ε)).2
      (by rw [Cτ]; exact R0τ) (by rw [Cφ]; exact R0φ)
      (by rw [← (hT ε).1]; exact R0τ) (by rw [← (hT ε).2]; exact R0φ)
    exact fun g => congrFun e g
  refine ⟨?_, lift⟩
  cases hsel : sel ε
  · apply ((hcol D d (j + 3) (by omega) (a ε)).1 p odd hS (hev ε hsel) _).mpr
    refine ⟨lC.comp (s ε), crossedS, fun g hg => ?_⟩
    rw [Cform g]
    have h2 : (π₀ g).2 = 1 := πI g hg
    have e2 : cyclicSum t (Tτ + σ Tτ) (Tφ - σ Tφ) (π₀ g) =
        inertiaMultiplicity (π₀ g) • (Tτ + σ Tτ) := by
      unfold cyclicSum frobeniusMultiplicity
      rw [h2]
      simp
    rw [e2, map_nsmul, map_add, hsσ, hsel]
    simp
  · obtain ⟨w, hw⟩ := QuotientAddGroup.mk_surjective (-s ε Tτ)
    have tw : ∀ (g : decomposition D.L (.inl p)) (x : Residue D d.lattice (j + 3)),
        twistedAction D d.lattice (j + 3) (a ε) g.1 x =
          ((quadraticCharacter D.L (a ε) g.1 : ℤˣ) : ℤ) • x :=
      fun g x => twistedAction_of_trivial hT' le_rfl (hρ g) (a ε) x
    have hw' : toResidue D d.lattice (j + 3) w = -s ε Tτ := hw
    have e := corner_unique d odd (K := j + 3) (k := j + 3) (by omega) le_rfl hρ τ φ hτ hy
      (a ε) true t (by rw [hχτ ε, hsel]) (by rw [hχφ ε, hsel]) (s ε Tτ) (s ε Tφ)
      (X := fun g => s ε (C g))
      (Y := fun g => twistedAction D d.lattice (j + 3) (a ε) g.1
        (toResidue D d.lattice (j + 3) w) - toResidue D d.lattice (j + 3) w)
      crossedS
      (fun g h => by
        simp only [tw]
        rw [Subgroup.coe_mul, map_mul, Units.val_mul, mul_smul, zsmul_sub]
        abel)
      (by rw [Cτ, Sτ, hsel])
      (by rw [Cφ, Sφ, hsel])
      (by
        rw [twistedAction_of_trivial hT' le_rfl (hρ τ), hχτ ε, hsel, hw']
        simp [signMap_apply])
      (by
        rw [twistedAction_of_trivial hT' le_rfl (hρ φ), hχφ ε, hsel, hw']
        simp [signMap_apply])
    rw [show (fun g => s ε (C g)) = _ from e]
    exact coboundary_allowed d (j + 3) (a ε) (.inl p) w

open scoped Pointwise in
theorem frobenius_lift_spec {p : PrimeIdeal D.F} (odd : (2 : 𝓞 D.F) ∉ p.asIdeal)
    {φ : decomposition D.L (.inl p)}
    (hφ : φ.1 = selPhi D.L p ∨ φ.1 = selPhi D.L p * selTau D.L p) :
    ∀ c : 𝓞 D.L, φ.1 • c - c ^ Nat.card (𝓞 D.F ⧸ p.asIdeal) ∈ primeAbove D.L p := by
  intro c
  rcases hφ with h | h
  · rw [h]
    exact (selPhi_spec p).1 c
  · rw [h, mul_smul]
    have hτc : selTau D.L p • c - c ∈ primeAbove D.L p :=
      Ideal.mem_inertia.mp (selTau_spec p odd).1 c
    have hg : selPhi D.L p • primeAbove D.L p = primeAbove D.L p := (selPhi_spec (L := D.L) p).2
    have h1 := Ideal.smul_mem_pointwise_smul (selPhi D.L p) _ (primeAbove D.L p) hτc
    rw [hg, smul_sub] at h1
    have e : selPhi D.L p • (selTau D.L p • c) - c ^ Nat.card (𝓞 D.F ⧸ p.asIdeal) =
        (selPhi D.L p • (selTau D.L p • c) - selPhi D.L p • c) +
          (selPhi D.L p • c - c ^ Nat.card (𝓞 D.F ⧸ p.asIdeal)) := by abel
    rw [e]
    exact Ideal.add_mem _ h1 ((selPhi_spec p).1 c)

theorem endpoint_local_interpolant (hcol : Main.LocalColumnLaws) :
    EndpointLocalInterpolant :=
  fun D d j hj p odd hS hρ τ φ hτ hφ =>
    endpoint_local_interpolant_lift hcol D d j hj p odd hS hρ τ φ hτ
      (frobenius_lift_spec odd (Or.inl hφ))

end B0198.Moment.Local
