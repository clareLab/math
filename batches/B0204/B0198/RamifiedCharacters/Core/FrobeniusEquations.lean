module

public import B0198.RamifiedCharacters.Core.SectionDecomposition

@[expose] public section

noncomputable section

namespace B0198.Moment

open B0198.Arithmetic B0198.Twists NumberField B0198.RamifiedCharacters

variable {D : Datum}

def frobeniusOffset (d : LowDatum D) (p : PrimeIdeal D.F) (s : Residue D d.lattice 1) :
    Residue D d.lattice 1 :=
  Function.invFun (scaleResidue D d.lattice 1 1)
    (twistedAction D d.lattice 2 (referenceClass d) (selPhi D.L p)
        (toResidue D d.lattice 2 (Classical.choose (exists_toResidue 1 s))) -
      toResidue D d.lattice 2 (Classical.choose (exists_toResidue 1 s)) -
      referenceCocycle d (selPhi D.L p))

def FrobeniusCondition (d : LowDatum D) (p : PrimeIdeal D.F) (s : Residue D d.lattice 1)
    (x : Residue D d.lattice 1 × ZMod 2) : Prop :=
  ∃ t, x.1 + x.2 • s - frobeniusOffset d p s = residueAction D d.lattice 1 (selPhi D.L p) t - t

theorem scaleResidue_sub_two {T : Set (Space D.n)} (x y : Residue D T 1) :
    (scaleResidue D T 1 1 (x - y) : Residue D T 2) =
      scaleResidue D T 1 1 x - scaleResidue D T 1 1 y := by
  rw [eq_sub_iff_add_eq, ← scaleResidue_add, sub_add_cancel]

theorem eq_of_sub_eq_combination {G : Type} [AddCommGroup G] {A B P Q R S : G} (h₁ : P = Q)
    (h₂ : R = S) (h : A - B = (P - Q) + (R - S)) : A = B := by
  rw [h₁, h₂, sub_self, sub_self, add_zero, sub_eq_zero] at h
  exact h

theorem lattice_label {d : LowDatum D} {w u : Space D.n} {y : Lat D d.lattice}
    (hu : u ∈ Lat D d.lattice)
    (h : -w - w - ((2 ^ 1 • y : Lat D d.lattice) : Space D.n) = (2 : ℚ_[2]) ^ 2 • u) :
    ∃ hw : w ∈ Lat D d.lattice, toResidue D d.lattice 1 ⟨w, hw⟩ = toResidue D d.lattice 1 y := by
  rw [coe_two_pow_nsmul] at h
  have h2 : (2 : ℚ_[2]) • (w + ((y : Space D.n) + (2 : ℚ_[2]) • u)) = 0 := by
    have e : (2 : ℚ_[2]) • (w + ((y : Space D.n) + (2 : ℚ_[2]) • u)) =
        -(-w - w - (2 : ℚ_[2]) ^ 1 • (y : Space D.n) - (2 : ℚ_[2]) ^ 2 • u) := by
      simp only [smul_add, pow_one, sq, mul_smul, two_smul]
      abel
    rw [e, h, sub_self, neg_zero]
  have h3 := (smul_eq_zero.mp h2).resolve_left two_ne_zero
  have hw : w = -((y : Space D.n) + (2 : ℚ_[2]) • u) := eq_neg_of_add_eq_zero_left h3
  have hu2 : (2 : ℚ_[2]) • u ∈ Lat D d.lattice := by
    rw [two_smul]
    exact add_mem hu hu
  have hwL : w ∈ Lat D d.lattice := by
    rw [hw]
    exact neg_mem (add_mem y.2 hu2)
  refine ⟨hwL, ?_⟩
  rw [toResidue_eq_iff, mem_scaled_iff]
  refine ⟨(y : Space D.n) + u, add_mem y.2 hu, ?_⟩
  change (y : Space D.n) - w = _
  rw [hw, pow_one, smul_add, two_smul ℚ_[2] (y : Space D.n)]
  abel

theorem frobenius_equations (hS : IsEnlargedSet D (enlargedSet D)) {d : LowDatum D}
    (hd : HasReferencePair d) {a : SquareClass D.F} {θ : Gal(D.L/D.F) → Residue D d.lattice 2}
    (hθ : θ ∈ representatives d 2 a)
    (hcol : ∀ g, residueMap D d.lattice 2 1 (θ g) = d.column g) {p : PrimeIdeal D.F}
    (hp : p ∉ enlargedSet D) (hodd : ¬ Even (ord p (Quotient.out a))) :
    d.column (selPhi D.L p) =
        residueAction D d.lattice 1 (selPhi D.L p) (extendedCocycle d a θ (selTau D.L p)).1 -
          (extendedCocycle d a θ (selTau D.L p)).1 ∧
      FrobeniusCondition d p (extendedCocycle d a θ (selTau D.L p)).1
        (extendedCocycle d a θ (selPhi D.L p)) := by
  have hT := lattice_stable d
  have hpS : p ∉ D.S := fun h => hp (hS.1 h)
  have odd : (2 : 𝓞 D.F) ∉ p.asIdeal := fun h => hpS (D.dyadic p h)
  have e₀ := referenceClass_even hS d hp
  have hc := (referenceCocycle_spec hd).1
  have hτ : selTau D.L p ∈ (primeAbove D.L p).inertia Gal(D.L/D.F) :=
    selTau_mem_inertia a hpS odd hodd
  have hφ : selPhi D.L p ∈ decomposition D.L (.inl p) := (selPhi_spec p).2
  obtain ⟨w, -, hw, hx⟩ := (allowed_ramified d 2 a p odd hpS hodd _).1 (hθ.2.2 (.inl p))
  have hθτ := hx ⟨selTau D.L p, Ideal.inertia_le_stabilizer _ hτ⟩
  change θ (selTau D.L p) = _ at hθτ
  have hsτ : (scaleResidue D d.lattice 1 1 (extendedCocycle d a θ (selTau D.L p)).1 :
      Residue D d.lattice 2) = θ (selTau D.L p) := by
    rw [extendedCocycle_fst hd hcol]
    unfold referenceDifference
    rw [representative_inertia hc hpS e₀ hτ, smul_zero, sub_zero]
  have htw : B0198.Twists.twist D.ρ (quadraticCharacter D.L a) (selTau D.L p) w = -w := by
    rw [twist_inertia_apply a hpS hτ, quadraticCharacter_selTau a hpS hodd]
    simp
  obtain ⟨y, hy⟩ := exists_toResidue 1 (extendedCocycle d a θ (selTau D.L p)).1
  have hyτ := hsτ
  rw [hy, scaleResidue_toResidue_two, hθτ, toResidue_eq_iff, mem_scaled_iff] at hyτ
  obtain ⟨u, hu, hue⟩ := hyτ
  have hue' : -w - w - ((2 ^ 1 • y : Lat D d.lattice) : Space D.n) = (2 : ℚ_[2]) ^ 2 • u := by
    rw [← hue]
    change -w - w - _ = B0198.Twists.twist D.ρ (quadraticCharacter D.L a) (selTau D.L p) w -
      w - _
    rw [htw]
  obtain ⟨hwL, hwy⟩ := lattice_label hu hue'
  obtain ⟨W, hWdef⟩ : ∃ W, toResidue D d.lattice 2 ⟨w, hwL⟩ = W := ⟨_, rfl⟩
  have hWs : residueMap D d.lattice 2 1 W = (extendedCocycle d a θ (selTau D.L p)).1 := by
    rw [← hWdef, residueMap_toResidue (by norm_num), hwy, hy]
  have hcob : ∀ g ∈ decomposition D.L (.inl p),
      θ g = twistedAction D d.lattice 2 a g W - W := by
    intro g hg
    have e := hx ⟨g, hg⟩
    change θ g = _ at e
    rw [e, eq_sub_iff_add_eq, ← hWdef, twistedAction_toResidue hT, ← toResidue_add]
    congr 1
    apply Subtype.ext
    simp
  have hfirst : d.column (selPhi D.L p) =
      residueAction D d.lattice 1 (selPhi D.L p) (extendedCocycle d a θ (selTau D.L p)).1 -
        (extendedCocycle d a θ (selTau D.L p)).1 := by
    rw [← hcol, hcob _ hφ, residueMap_sub (by norm_num),
      residueMap_twistedAction hT (by norm_num), hWs, twistedAction_level_one]
  refine ⟨hfirst, ?_⟩
  have hy₀ := Classical.choose_spec (exists_toResidue 1 (extendedCocycle d a θ (selTau D.L p)).1)
  obtain ⟨Y, hYdef⟩ : ∃ Y, toResidue D d.lattice 2
      (Classical.choose (exists_toResidue 1 (extendedCocycle d a θ (selTau D.L p)).1)) = Y :=
    ⟨_, rfl⟩
  have hYs : residueMap D d.lattice 2 1 Y = (extendedCocycle d a θ (selTau D.L p)).1 := by
    rw [← hYdef, residueMap_toResidue (by norm_num), ← hy₀]
  obtain ⟨t, ht⟩ := mem_range_scaleResidue 1 1 (x := W - Y)
    (by rw [residueMap_sub (by norm_num), hWs, hYs, sub_self])
  have hcol' : d.column (selPhi D.L p) = residueMap D d.lattice 2 1
      (twistedAction D d.lattice 2 (referenceClass d) (selPhi D.L p) Y - Y) := by
    rw [residueMap_sub (by norm_num), residueMap_twistedAction hT (by norm_num), hYs,
      twistedAction_level_one, hfirst]
  obtain ⟨κ, hκ'⟩ := mem_range_scaleResidue 1 1
    (x := twistedAction D d.lattice 2 (referenceClass d) (selPhi D.L p) Y - Y -
      referenceCocycle d (selPhi D.L p))
    (by rw [residueMap_sub (by norm_num), ← hcol', (referenceCocycle_spec hd).2, sub_self])
  have hκ : (scaleResidue D d.lattice 1 1 (frobeniusOffset d p
      (extendedCocycle d a θ (selTau D.L p)).1) : Residue D d.lattice 2) =
      twistedAction D d.lattice 2 (referenceClass d) (selPhi D.L p) Y - Y -
        referenceCocycle d (selPhi D.L p) := by
    unfold frobeniusOffset
    rw [hYdef]
    exact Function.invFun_eq ⟨κ, hκ'⟩
  have hc2 : referenceCocycle d (selPhi D.L p) + referenceCocycle d (selPhi D.L p) =
      (twistedAction D d.lattice 2 (referenceClass d) (selPhi D.L p) Y - Y) +
        (twistedAction D d.lattice 2 (referenceClass d) (selPhi D.L p) Y - Y) := by
    rw [← scale_residueMap d.lattice (referenceCocycle d (selPhi D.L p)),
      ← scale_residueMap d.lattice
        (twistedAction D d.lattice 2 (referenceClass d) (selPhi D.L p) Y - Y),
      (referenceCocycle_spec hd).2, hcol']
  have hW2 : W + W = Y + Y := by
    have e : (scaleResidue D d.lattice 1 1 t : Residue D d.lattice 2) +
        scaleResidue D d.lattice 1 1 t = 0 := by
      rw [← scaleResidue_add]
      have : t + t = 0 := by
        nth_rewrite 2 [← residue_neg t]
        exact add_neg_cancel t
      rw [this, scaleResidue_zero]
    rw [ht] at e
    rw [← sub_eq_zero, ← e]
    abel
  have hL : (scaleResidue D d.lattice 1 1 ((extendedCocycle d a θ (selPhi D.L p)).1 +
      (extendedCocycle d a θ (selPhi D.L p)).2 • (extendedCocycle d a θ (selTau D.L p)).1 -
      frobeniusOffset d p (extendedCocycle d a θ (selTau D.L p)).1) : Residue D d.lattice 2) =
      (twistedAction D d.lattice 2 a (selPhi D.L p) W - W -
        ((quadraticCharacter D.L a (selPhi D.L p) *
          quadraticCharacter D.L (referenceClass d) (selPhi D.L p) : ℤˣ) : ℤ) •
          referenceCocycle d (selPhi D.L p)) +
      (if quadraticCharacter D.L a (selPhi D.L p) =
          quadraticCharacter D.L (referenceClass d) (selPhi D.L p) then 0 else W + W) -
      (twistedAction D d.lattice 2 (referenceClass d) (selPhi D.L p) Y - Y -
        referenceCocycle d (selPhi D.L p)) := by
    rw [scaleResidue_sub_two, scaleResidue_add, hκ, extendedCocycle_fst hd hcol]
    unfold referenceDifference
    rw [hcob _ hφ]
    congr 2
    show (scaleResidue D d.lattice 1 1 (referenceSign d a (selPhi D.L p) •
      (extendedCocycle d a θ (selTau D.L p)).1) : Residue D d.lattice 2) = _
    unfold referenceSign
    split_ifs
    · rw [show (0 : ZMod 2) • (extendedCocycle d a θ (selTau D.L p)).1 = 0 from
        zero_smul (ZMod 2) (extendedCocycle d a θ (selTau D.L p)).1, scaleResidue_zero]
    · rw [show (1 : ZMod 2) • (extendedCocycle d a θ (selTau D.L p)).1 =
        (extendedCocycle d a θ (selTau D.L p)).1 from one_smul (ZMod 2)
          (extendedCocycle d a θ (selTau D.L p)).1,
        ← hWs, scale_residueMap]
  have hR : (scaleResidue D d.lattice 1 1 (residueAction D d.lattice 1 (selPhi D.L p) t - t) :
      Residue D d.lattice 2) =
      twistedAction D d.lattice 2 a (selPhi D.L p) W -
        twistedAction D d.lattice 2 a (selPhi D.L p) Y - (W - Y) := by
    rw [scaleResidue_sub_two, ← twistedAction_level_one _ a, scaleResidue_twistedAction_two hT,
      ht, twistedAction_sub hT]
  refine ⟨t, scaleResidue_injective 1 1 ?_⟩
  rw [hL, hR]
  unfold twistedAction at hc2 ⊢
  rcases Int.units_eq_one_or (quadraticCharacter D.L a (selPhi D.L p)) with hu | hu <;>
    rcases Int.units_eq_one_or (quadraticCharacter D.L (referenceClass d) (selPhi D.L p))
      with hu₀ | hu₀ <;>
    simp only [hu, hu₀, units_one_ne_neg_one, units_neg_one_ne_one, ↓reduceIte, Units.val_one,
      Units.val_neg, mul_one, mul_neg, neg_neg, one_zsmul, neg_zsmul] at hc2 ⊢
  · abel
  · exact eq_of_sub_eq_combination hW2 hc2 (by abel)
  · exact eq_of_sub_eq_combination hW2 hc2 (by abel)
  · abel

end B0198.Moment
