module

public import B0198.Moment.Local.UnramifiedEntry
public import B0198.Moment.Local.EndpointInterpolant
public import B0198.RamifiedCharacters.Algebra.CyclicCrossedValues
import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace B0198.Moment.Local

open B0198.Arithmetic B0198.Twists NumberField B0198.Moment B0198.RamifiedCharacters
open Topology Filter

variable {D : Datum} {T : Set (Space D.n)} {k n : ℕ}

noncomputable def ringShift (δ : CubeGroup k) : GroupRing D T k n →+ GroupRing D T k n where
  toFun x e := x (e + δ)
  map_zero' := rfl
  map_add' _ _ := rfl

theorem ringShift_apply (δ : CubeGroup k) (x : GroupRing D T k n) (e : CubeGroup k) :
    ringShift δ x e = x (e + δ) := rfl

theorem ringShift_zero (x : GroupRing D T k n) : ringShift 0 x = x := by
  funext e
  rw [ringShift_apply, add_zero]

theorem ringShift_twice (δ : CubeGroup k) (x : GroupRing D T k n) :
    ringShift δ (ringShift δ x) = x := by
  funext e
  rw [ringShift_apply, ringShift_apply, add_assoc, cube_add_self, add_zero]

noncomputable def lowerPart (ℓ : CubeGroup k → ZMod 2) (x : GroupRing D T k n) :
    GroupRing D T k n :=
  fun e => if ℓ e = 0 then x e else 0

theorem specialization_shift (ε : Corner k) (δ : CubeGroup k) (x : GroupRing D T k n) :
    specialization ε (ringShift δ x) = cornerSign ε δ • specialization ε x := by
  unfold specialization
  rw [Finset.smul_sum]
  conv_rhs => rw [← Equiv.sum_comp (Equiv.addRight δ)]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [Equiv.coe_addRight, smul_smul, ringShift_apply]
  congr 1
  rw [cornerSign_add]
  linear_combination (-(cornerSign ε e)) * cornerSign_mul_self ε δ

theorem specialization_signMap (ε : Corner k) (b : Bool) (x : GroupRing D T k n) :
    specialization ε (signMap b x) = signMap b (specialization ε x) := by
  cases b
  · rfl
  · exact map_neg (specializationHom ε) x

theorem specialization_lowerPart (ℓ : CubeGroup k → ZMod 2) (ε ε' : Corner k)
    (h : ∀ e, cornerSign ε' e = cornerSign ε e * zmodSign (ℓ e)) (x : GroupRing D T k n) :
    specialization ε x + specialization ε' x = (2 : ℤ) • specialization ε (lowerPart ℓ x) := by
  unfold specialization lowerPart
  rw [← Finset.sum_add_distrib, Finset.smul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [h e]
  rcases zmod_two_cases (ℓ e) with he | he
  · rw [he]
    simp only [zmodSign_zero, mul_one, eq_self, ↓reduceIte]
    exact (two_zsmul _).symm
  · rw [he]
    simp [zmodSign_one]

theorem specialization_twice (ε : Corner k) (w : Lat D T) :
    specialization ε (Pi.single 0 (toResidue D T n w) : GroupRing D T k n) +
        specialization ε (Pi.single 0 (toResidue D T n w) : GroupRing D T k n) =
      toResidue D T n (2 • w) := by
  rw [specialization_single, two_nsmul, toResidue_add]

theorem ringAction_locallyConstant {d : LowDatum D} {v : Place D.F} {a₀ : SquareClass D.F}
    {η : Fin k → Gal(D.L/D.F) → ZMod 2} {f : Gal(D.L/D.F) → PrefixRing D d.lattice k}
    {Z₁ Z₂ : Gal(D.L/D.F) → Extension (PrefixRing D d.lattice k)} {a : Corner k → SquareClass D.F}
    {c : Corner k → decomposition D.L v → Residue D d.lattice (k + 1)}
    {C : decomposition D.L v → GroupRing D d.lattice k (k + 4)}
    (hL : IsLocalData d k v a₀ η f Z₁ Z₂ a c C) :
    IsLocallyConstant (ringActionHom (n := k + 4) (lowDatum_stable d) a₀ (localVector η Z₁ Z₂)
      (localVector_mul hL)) := by
  have : Finite (Residue D d.lattice (k + 4)) := residue_finite_level (lowDatum_stable d) (k + 4)
  obtain ⟨hηlc, -, hZ1lc, hZ2lc, -⟩ := hL
  have hwlc : IsLocallyConstant fun g : decomposition D.L v => localVector η Z₁ Z₂ g.1 :=
    (isLocallyConstant_pi _ hηlc).prodMk ((hZ1lc.comp fun z => z.2.2).prodMk
      (hZ2lc.comp fun z => z.2.2))
  rw [IsLocallyConstant.iff_eventually_eq]
  intro g₀
  have e1 := (IsLocallyConstant.iff_eventually_eq _).mp hwlc g₀
  have e2 : ∀ᶠ g in 𝓝 g₀, ∀ (x : GroupRing D d.lattice k (k + 4)) (e : CubeGroup k),
      twistedAction D d.lattice (k + 4) a₀ g.1 (x (e + localVector η Z₁ Z₂ g₀.1)) =
        twistedAction D d.lattice (k + 4) a₀ g₀.1 (x (e + localVector η Z₁ Z₂ g₀.1)) :=
    Filter.eventually_all.mpr fun x => Filter.eventually_all.mpr fun e =>
      (IsLocallyConstant.iff_eventually_eq _).mp
        ((twistedAction_orbit d a₀ (k + 4) _).comp_continuous continuous_subtype_val) g₀
  filter_upwards [e1, e2] with g h1 h2
  refine DFunLike.ext _ _ fun x => ?_
  change groupRingAction a₀ (localVector η Z₁ Z₂ g.1) g.1 x =
    groupRingAction a₀ (localVector η Z₁ Z₂ g₀.1) g₀.1 x
  rw [h1]
  funext e
  exact h2 x e

theorem unit_val_eq_of_sign {z : ℤˣ} {b : Bool} (h : (z : ℤ) = if b then -1 else 1) :
    z = if b then -1 else 1 := by
  apply Units.ext
  rw [h]
  cases b <;> rfl

theorem involution_interpolant (hcol : Main.LocalColumnLaws) {d : LowDatum D} (hk : 7 ≤ k)
    {p : PrimeIdeal D.F} (odd : (2 : 𝓞 D.F) ∉ p.asIdeal) (hS : p ∉ D.S)
    (hρ : ∀ g : decomposition D.L (.inl p), ∀ y ∈ Lat D d.lattice,
      D.ρ g.1 y - y ∈ scaled D d.lattice (k + 4))
    {τ φ : decomposition D.L (.inl p)} (hτ : τ.1 = selTau D.L p)
    (hy : ∀ c : 𝓞 D.L, φ.1 • c - c ^ Nat.card (𝓞 D.F ⧸ p.asIdeal) ∈ primeAbove D.L p)
    {a₀ : SquareClass D.F} {η : Fin k → Gal(D.L/D.F) → ZMod 2}
    {f : Gal(D.L/D.F) → PrefixRing D d.lattice k}
    {Z₁ Z₂ : Gal(D.L/D.F) → Extension (PrefixRing D d.lattice k)} {a : Corner k → SquareClass D.F}
    {c : Corner k → decomposition D.L (.inl p) → Residue D d.lattice (k + 1)}
    {C : decomposition D.L (.inl p) → GroupRing D d.lattice k (k + 4)}
    (hL : IsLocalData d k (.inl p) a₀ η f Z₁ Z₂ a c C)
    (δ : CubeGroup k) (pos : Corner k → Bool)
    (hpos : ∀ ε, cornerSign ε δ = if pos ε then -1 else 1)
    (ℓ : CubeGroup k → ZMod 2) (flip : Corner k → Corner k) (hflip : ∀ ε, pos (flip ε) = !pos ε)
    (hflips : ∀ ε e, cornerSign (flip ε) e = cornerSign ε e * zmodSign (ℓ e))
    (lam t : Bool) (hwτ : localVector η Z₁ Z₂ τ.1 = δ)
    (hwφ : localVector η Z₁ Z₂ φ.1 = if t then δ else 0)
    (hχτ : quadraticCharacter D.L a₀ τ.1 = if lam then 1 else -1)
    (hχφ : quadraticCharacter D.L a₀ φ.1 = if lam && t then -1 else 1)
    (hev : ∀ ε, pos ε ≠ lam → Even (ord p (Quotient.out (a ε))))
    (w : Lat D d.lattice)
    (hcτ : ∀ ε, pos ε = lam → c ε τ = toResidue D d.lattice (k + 1) (2 • w))
    (hcφ : ∀ ε, pos ε = lam → c ε φ = 0)
    (π : decomposition D.L (.inl p) →* InertiaProduct (k + 4)) (hπ : IsLocallyConstant π)
    (πτ : π τ = inertiaBasis (k + 4)) (πφ : π φ = frobeniusBasis (k + 4)) :
    ∃ Cl, IsLocalInterpolant d k (.inl p) a₀ (localVector η Z₁ Z₂) a c Cl ∧
      ∀ g, Cl g = cyclicSum t
        ((Pi.single 0 (toResidue D d.lattice (k + 4) w) : GroupRing D d.lattice k (k + 4)) +
          signMap lam (ringShift δ (Pi.single 0 (toResidue D d.lattice (k + 4) w))))
        (lowerPart ℓ (C φ) - signMap lam (ringShift δ (lowerPart ℓ (C φ)))) (π g) := by
  classical
  have hT := lowDatum_stable d
  have hL' := hL
  obtain ⟨-, -, -, -, -, -, -, -, hcal, hchar, -, hCc, -⟩ := hL'
  have hτI : τ.1 ∈ (primeAbove D.L p).inertia Gal(D.L/D.F) := by
    rw [hτ]
    exact (selTau_spec p odd).1
  let A := ringActionHom (n := k + 4) hT a₀ (localVector η Z₁ Z₂) (localVector_mul hL)
  have hA : IsLocallyConstant A := ringAction_locallyConstant hL
  have hAapp : ∀ g x, A g x = ((quadraticCharacter D.L a₀ g.1 : ℤˣ) : ℤ) •
      ringShift (localVector η Z₁ Z₂ g.1) x := by
    intro g x
    funext e
    change twistedAction D d.lattice (k + 4) a₀ g.1 (x (e + localVector η Z₁ Z₂ g.1)) = _
    rw [twistedAction_of_trivial hT le_rfl (hρ g)]
    rfl
  have hsq : ∀ g, A g * A g = 1 := by
    intro g
    refine DFunLike.ext _ _ fun x => ?_
    change A g (A g x) = x
    rw [hAapp g (A g x), hAapp g x, map_zsmul, smul_smul, ← Units.val_mul, Int.units_mul_self,
      Units.val_one, one_smul, ringShift_twice]
  have hexp : ∀ g, A g ^ (2 ^ (k + 1 + 3)) = 1 := by
    intro g
    rw [show 2 ^ (k + 1 + 3) = 2 * 2 ^ (k + 3) by ring, pow_mul, sq, hsq, one_pow]
  let σ : GroupRing D d.lattice k (k + 4) →+ GroupRing D d.lattice k (k + 4) :=
    (signMap lam).comp (ringShift δ)
  have hσapp : ∀ z, σ z = signMap lam (ringShift δ z) := fun z => rfl
  have hσ : Function.Involutive σ := by
    intro z
    rw [hσapp, hσapp]
    cases lam
    · exact ringShift_twice δ z
    · change -ringShift δ (-ringShift δ z) = z
      rw [map_neg, neg_neg, ringShift_twice]
  have hAτ : ∀ z, A τ z = -σ z := by
    intro z
    rw [hAapp, hwτ, hχτ, hσapp]
    cases lam <;> simp [signMap_apply]
  have hAφ : ∀ z, A φ z = if t then σ z else z := by
    intro z
    rw [hAapp, hwφ, hχφ, hσapp]
    cases lam <;> cases t <;> simp [signMap_apply, ringShift_zero]
  let sel : Corner k → Bool := fun ε => decide (pos ε = lam)
  have heq : ∀ ε g x, specializationHom (D := D) (T := d.lattice) ε (A g x) =
      twistedAction D d.lattice (k + 1 + 3) (a ε) g.1 (specializationHom ε x) :=
    fun ε g x => specialization_corner hT ε a₀ (a ε) _ g.1 (hchar ε g) x
  have hsσ : ∀ ε z, specializationHom (D := D) (T := d.lattice) (n := k + 4) ε (σ z) =
      if sel ε then specializationHom ε z else -specializationHom ε z := by
    intro ε z
    change specialization ε (signMap lam (ringShift δ z)) = _
    rw [specialization_signMap, specialization_shift, hpos]
    change _ = if decide (pos ε = lam) then specialization ε z else -specialization ε z
    cases lam <;> cases pos ε <;> simp [signMap_apply]
  have hχτ' : ∀ ε, quadraticCharacter D.L (a ε) τ.1 = if sel ε then -1 else 1 := by
    intro ε
    apply unit_val_eq_of_sign
    have h := hchar ε τ
    rw [show differenceVector η (fun g => (Z₁ g).2.2) (fun g => (Z₂ g).2.2) τ.1 = δ from hwτ,
      hpos, hχτ] at h
    rw [h]
    change _ = if decide (pos ε = lam) then -1 else 1
    cases lam <;> cases pos ε <;> decide
  have hχφ' : ∀ ε, quadraticCharacter D.L (a ε) φ.1 = if sel ε || !t then 1 else -1 := by
    intro ε
    have h := hchar ε φ
    rw [show differenceVector η (fun g => (Z₁ g).2.2) (fun g => (Z₂ g).2.2) φ.1 =
      if t then δ else 0 from hwφ, hχφ] at h
    apply Units.ext
    rw [h]
    change _ = ((if decide (pos ε = lam) || !t then 1 else -1 : ℤˣ) : ℤ)
    cases t
    · rw [show (if false = true then δ else 0) = 0 from rfl, cornerSign_zero]
      cases lam <;> cases pos ε <;> decide
    · rw [show (if true = true then δ else 0) = δ from rfl, hpos]
      cases lam <;> cases pos ε <;> decide
  have hev' : ∀ ε, sel ε = false → Even (ord p (Quotient.out (a ε))) := fun ε h =>
    hev ε (of_decide_eq_false (p := pos ε = lam) h)
  have cI : ∀ ε, pos ε ≠ lam → c ε τ = 0 := fun ε h =>
    ((hcol D d (k + 1) (by omega) (a ε)).1 p odd hS (hev ε h) (c ε) |>.mp (hcal ε)).2.2 τ hτI
  let Tτ : GroupRing D d.lattice k (k + 4) := Pi.single 0 (toResidue D d.lattice (k + 4) w)
  let Tφ : GroupRing D d.lattice k (k + 4) := lowerPart ℓ (C φ)
  have hTT : ∀ ε, residueMap D d.lattice (k + 1 + 3) (k + 1)
        (specializationHom ε (Tτ + σ Tτ)) = c ε τ ∧
      residueMap D d.lattice (k + 1 + 3) (k + 1) (specializationHom ε (Tφ - σ Tφ)) = c ε φ := by
    intro ε
    rw [map_add, map_sub, hsσ, hsσ]
    by_cases hs : pos ε = lam
    · have h1 : sel ε = true := decide_eq_true hs
      rw [h1]
      simp only [eq_self, ↓reduceIte]
      rw [sub_self, residueMap_zero (by omega), hcφ ε hs, hcτ ε hs]
      refine ⟨?_, rfl⟩
      change residueMap D d.lattice (k + 4) (k + 1)
        (specialization ε (Pi.single 0 (toResidue D d.lattice (k + 4) w) :
          GroupRing D d.lattice k (k + 4)) +
        specialization ε (Pi.single 0 (toResidue D d.lattice (k + 4) w) :
          GroupRing D d.lattice k (k + 4))) = _
      rw [specialization_twice, residueMap_mk (by omega)]
    · have h1 : sel ε = false := decide_eq_false hs
      rw [h1]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [add_neg_cancel, residueMap_zero (by omega), cI ε hs, sub_neg_eq_add]
      refine ⟨rfl, ?_⟩
      have hf : pos (flip ε) = lam := by
        rw [hflip]
        revert hs
        cases pos ε <;> cases lam <;> decide
      change residueMap D d.lattice (k + 4) (k + 1)
        (specialization ε (lowerPart ℓ (C φ)) + specialization ε (lowerPart ℓ (C φ))) = _
      rw [← two_zsmul, ← specialization_lowerPart ℓ ε (flip ε) (hflips ε) (C φ),
        residueMap_add (by omega), hCc, hCc, hcφ _ hf, add_zero]
  have kill : ∀ z : GroupRing D d.lattice k (k + 4), (2 ^ (k + 1 + 3) : ℕ) • z = 0 := by
    intro z
    funext e
    exact residue_pow_smul (k + 4) (z e)
  obtain ⟨Cl, lC, cC, Clτ, Clφ, fibre, hcor⟩ := endpoint_local_interpolant_lift hcol D d (k + 1)
    (by omega) p odd hS hρ τ φ hτ hy kill A hA hexp σ hσ t hAτ hAφ sel a
    (fun ε => specializationHom ε) heq hsσ hχτ' hχφ' hev' c hcal Tτ Tφ hTT
  have hCl1 : Cl 1 = 0 := by
    have e := cC 1 1
    rw [mul_one, map_one] at e
    exact eq_zero_of_self_add e
  have hxy : A τ (Cl φ) = Cl φ := by
    rw [Clφ, hAτ, map_sub, neg_sub, hσ]
  have hyy : A φ (Cl φ) = sign t (Cl φ) := by
    rw [Clφ, hAφ]
    cases t
    · rfl
    · change σ (Tφ - σ Tφ) = -(Tφ - σ Tφ)
      rw [map_sub, hσ, neg_sub]
  have form := cyclic_crossed_values π τ φ πτ πφ (fun g => A g) Cl t cC hCl1
    (fun g h hgh => fibre π hπ πτ πφ g h hgh) hxy hyy
  exact ⟨Cl, ⟨lC, cC, hcor⟩, fun g =>
    (form g).trans (congrArg₂ (fun u v => cyclicSum t u v (π g)) Clτ Clφ)⟩

end B0198.Moment.Local
