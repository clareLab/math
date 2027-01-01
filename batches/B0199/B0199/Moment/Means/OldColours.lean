module

public import B0199.Moment.Means.LocalVanishing
public import B0199.Moment.Means.LocalCount

@[expose] public section

noncomputable section

namespace B0199.Moment.Means

open B0198.Arithmetic B0198.Twists B0199.Cyclic B0199.Moment B0199.Moment.Cube B0198.Sums
open NumberField Finset

variable {D : Datum} (d : LowDatum D) (t : ℕ)

def residueRingAct (g : Gal(D.L/D.F)) (y : PrefixRingP D d.lattice t) :
    PrefixRingP D d.lattice t :=
  fun J => residueAct D d.lattice 1 g (y J)

def localPrefixRho (v : Place D.F) :
    decomposition D.L v →* AddMonoid.End (PrefixRingP D d.lattice t) where
  toFun g :=
    { toFun := residueRingAct d t g.1
      map_zero' := funext fun J => map_zero (residueAct D d.lattice 1 g.1)
      map_add' := fun x y => funext fun J => map_add (residueAct D d.lattice 1 g.1) (x J) (y J) }
  map_one' := by
    ext y J
    exact (residueAct_distrib D d.lattice 1).1 (y J)
  map_mul' g h := by
    ext y J
    exact (residueAct_distrib D d.lattice 1).2.1 g.1 h.1 (y J)

variable {d t}

theorem prefixAction_of_zero {η : Fin t → Gal(D.L/D.F) → ZMod D.p} {g : Gal(D.L/D.F)}
    (hη : ∀ i, η i g = 0) (y : PrefixRingP D d.lattice t) :
    prefixActionP D d.lattice η g y = residueRingAct d t g y := by
  have : Fact (1 < D.p) := ⟨D.prime.out.one_lt⟩
  funext J
  unfold prefixActionP residueRingAct
  rw [Finset.sum_eq_single ∅]
  · rw [Finset.prod_empty, ZMod.val_one, one_smul, sdiff_empty]
  · intro I _ hI
    obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hI
    rw [Finset.prod_eq_zero hi (hη i), ZMod.val_zero, zero_smul]
  · intro h
    exact absurd (Finset.empty_mem_powerset J) h

theorem xiAct_congr {η η' : Fin t → Gal(D.L/D.F) → ZMod D.p}
    {f f' : Gal(D.L/D.F) → PrefixRingP D d.lattice t} {g : Gal(D.L/D.F)}
    (hη : ∀ i, η i g = η' i g) (hf : f g = f' g) (X : Xi D d.lattice t) :
    xiAct η f g X = xiAct η' f' g X := by
  have e : prefixActionP D d.lattice η g = prefixActionP D d.lattice η' g := by
    funext y J
    unfold prefixActionP
    simp only [hη]
  simp only [xiAct, e, hf]

def IsPrefixData (η : Fin t → Gal(D.L/D.F) → ZMod D.p)
    (f : Gal(D.L/D.F) → PrefixRingP D d.lattice t) : Prop :=
  (∀ i g h, η i (g * h) = η i g + η i h) ∧
    (∀ g h, f (g * h) = f g + prefixActionP D d.lattice η g (f h)) ∧
    IsLocallyConstant f ∧ ∀ i, IsLocallyConstant (η i)

variable (d t) in
def oldRestrictions (v : Place D.F) : Set (decomposition D.L v → Xi D d.lattice t) :=
  {z | ∃ (η : Fin t → Gal(D.L/D.F) → ZMod D.p) (f : Gal(D.L/D.F) → PrefixRingP D d.lattice t),
    IsPrefixData η f ∧ (∀ i, ∀ g ∈ decomposition D.L v, η i g = 0) ∧ IsLocallyConstant z ∧
    ∀ g h : decomposition D.L v, z (g * h) = z g + xiAct η f g.1 (z h)}

theorem isLocallyConstant_pi_finite {X J : Type} [Finite J] [TopologicalSpace X] {Y : Type}
    (f : X → J → Y) (hf : ∀ j, IsLocallyConstant fun x => f x j) : IsLocallyConstant f := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x₀
  have h : ∀ᶠ x in nhds x₀, ∀ j, f x j = f x₀ j :=
    Filter.eventually_all.mpr fun j => (IsLocallyConstant.iff_eventually_eq _).mp (hf j) x₀
  filter_upwards [h] with x hx
  exact funext hx

variable (hLF : Arith.LocalCocycleFiniteness) (hlat : Main.LowLatticesSpec)
include hLF hlat

theorem prefixRestrictions_finite (v : Place D.F) :
    {φ : decomposition D.L v → PrefixRingP D d.lattice t | IsLocallyConstant φ ∧
      ∀ g h, φ (g * h) = φ g + residueRingAct d t g.1 (φ h)}.Finite := by
  have hst := (hlat D).1 _ d.1.1.2
  have : Finite (Residue D d.lattice 1) := residue_finite D d.lattice hst
  have hcard : ∃ k : ℕ, Nat.card (PrefixRingP D d.lattice t) = D.p ^ k :=
    IsAddPGroup.iff_card.mp fun x => ⟨1, by rw [pow_one]; exact prefixRing_torsion x⟩
  have hlc : ∀ x : PrefixRingP D d.lattice t,
      IsLocallyConstant fun g => localPrefixRho d t v g x := fun x =>
    isLocallyConstant_pi_finite _ fun J =>
      (residueAct_locallyConstant_of D d.lattice hst 1 (x J)).comp_continuous
        continuous_subtype_val
  obtain ⟨N, hN⟩ := hLF D v (PrefixRingP D d.lattice t) (localPrefixRho d t v) 1 hcard hlc
    (fun g => by rw [one_mul, mul_one]) (one_pow _)
  refine Set.finite_of_encard_le_coe (le_trans (Set.encard_le_encard ?_)
    (hN 1 (IsLocallyConstant.const 1)))
  rintro φ ⟨h1, h2⟩
  refine ⟨h1, fun g h => ?_⟩
  rw [h2 g h, MonoidHom.one_apply, toAdd_one, ZMod.val_zero, pow_zero, one_mul]
  rfl

variable (hfs : Main.FormScaleSpec) (hls : Main.LevelSignSpec) (hζ : Main.ZetaSpec)
  (hcomm : ∀ X Y : PrefixRingP D d.lattice t,
    prefixForm D d.lattice t Y X = prefixForm D d.lattice t X Y)
include hfs hls hζ hcomm

theorem xiCocycles_finite (v : Place D.F) {η : Fin t → Gal(D.L/D.F) → ZMod D.p}
    {f : Gal(D.L/D.F) → PrefixRingP D d.lattice t} (hd : IsPrefixData η f) :
    {z : decomposition D.L v → Xi D d.lattice t | IsLocallyConstant z ∧
      ∀ g h : decomposition D.L v, z (g * h) = z g + xiAct η f g.1 (z h)}.Finite := by
  have hst := (hlat D).1 _ d.1.1.2
  have : Finite (Residue D d.lattice 1) := residue_finite D d.lattice hst
  have hact := xiAct_distrib hfs hlat hls d.1.1.2 hd.1 hd.2.1 hcomm
  let ρ : decomposition D.L v →* AddMonoid.End (Xi D d.lattice t) :=
    { toFun := fun g =>
        { toFun := xiAct η f g.1
          map_zero' := act_zero hact g.1
          map_add' := hact.2.2 g.1 }
      map_one' := AddMonoidHom.ext fun X => hact.1 X
      map_mul' := fun g h => AddMonoidHom.ext fun X => hact.2.1 g.1 h.1 X }
  have hcard : ∃ k : ℕ, Nat.card (Xi D d.lattice t) = D.p ^ k :=
    IsAddPGroup.iff_card.mp fun x => ⟨1, by rw [pow_one]; exact xi_torsion x⟩
  have hlc : ∀ X : Xi D d.lattice t, IsLocallyConstant fun g => ρ g X := by
    intro X
    have hg : IsLocallyConstant fun g : Gal(D.L/D.F) => xiAct η f g X :=
      isLocallyConstant_of_subgroup _ (prefixField_fixingSubgroup_isOpen hlat hζ hd.1 hd.2.1
        hd.2.2.2 hd.2.2.1) fun g k hk => by
          rw [hact.2.1, xiAct_prefixField_trivial hfs hlat hls hζ hd.1 hd.2.1 hd.2.2.2 hd.2.2.1
            hk X]
    exact hg.comp_continuous continuous_subtype_val
  obtain ⟨N, hN⟩ := hLF D v (Xi D d.lattice t) ρ 1 hcard hlc
    (fun g => by rw [one_mul, mul_one]) (one_pow _)
  refine Set.finite_of_encard_le_coe (le_trans (Set.encard_le_encard ?_)
    (hN 1 (IsLocallyConstant.const 1)))
  rintro z ⟨h1, h2⟩
  refine ⟨h1, fun g h => ?_⟩
  rw [h2 g h, MonoidHom.one_apply, toAdd_one, ZMod.val_zero, pow_zero, one_mul]
  rfl

theorem oldRestrictions_finite (v : Place D.F) : (oldRestrictions d t v).Finite := by
  classical
  let Φ := {φ : decomposition D.L v → PrefixRingP D d.lattice t | IsLocallyConstant φ ∧
    ∀ g h, φ (g * h) = φ g + residueRingAct d t g.1 (φ h)}
  have hΦ : Φ.Finite := prefixRestrictions_finite hLF hlat v
  let W : (decomposition D.L v → PrefixRingP D d.lattice t) → Prop := fun φ =>
    ∃ (η : Fin t → Gal(D.L/D.F) → ZMod D.p) (f : Gal(D.L/D.F) → PrefixRingP D d.lattice t),
      IsPrefixData η f ∧ (∀ i, ∀ g ∈ decomposition D.L v, η i g = 0) ∧
      ∀ g : decomposition D.L v, f g.1 = φ g
  let Z : (decomposition D.L v → PrefixRingP D d.lattice t) →
      Set (decomposition D.L v → Xi D d.lattice t) := fun φ =>
    if hw : W φ then {z | IsLocallyConstant z ∧ ∀ g h : decomposition D.L v,
      z (g * h) = z g + xiAct hw.choose hw.choose_spec.choose g.1 (z h)} else ∅
  refine (hΦ.biUnion (t := Z) fun φ _ => ?_).subset ?_
  · by_cases hW : W φ
    · simp only [Z, dite_eq_left hW]
      exact xiCocycles_finite hLF hlat hfs hls hζ hcomm v hW.choose_spec.choose_spec.1
    · simp only [Z, dite_eq_right hW]
      exact Set.finite_empty
  · rintro z ⟨η, f, hd, hη0, hz1, hz2⟩
    let φ : decomposition D.L v → PrefixRingP D d.lattice t := fun g => f g.1
    have hW : W φ := ⟨η, f, hd, hη0, fun g => rfl⟩
    refine Set.mem_biUnion (x := φ) ⟨hd.2.2.1.comp_continuous continuous_subtype_val,
      fun g h => ?_⟩ ?_
    · show f (g.1 * h.1) = f g.1 + residueRingAct d t g.1 (f h.1)
      rw [hd.2.1, prefixAction_of_zero (fun i => hη0 i g.1 g.2)]
    · simp only [Z, dite_eq_left hW]
      obtain ⟨hd', hη0', hf'⟩ := hW.choose_spec.choose_spec
      refine ⟨hz1, fun g h => ?_⟩
      rw [hz2 g h]
      congr 1
      refine xiAct_congr (fun i => ?_) ?_ (z h)
      · rw [hη0 i g.1 g.2, hη0' i g.1 g.2]
      · rw [hf' g]

end B0199.Moment.Means
