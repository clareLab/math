module

public import B0198.Moment.Cube.LevelTwoTransfer

@[expose] public section

noncomputable section

namespace B0198.Moment.Cube

open B0198.Arithmetic B0198.Twists B0198.Moment NumberField

variable {D : Datum}

theorem units_smul_doubling {T : Set (Space D.n)} (u : ℤˣ) (x : Residue D T 1) :
    (u : ℤ) • doubling 1 x = doubling 1 x := by
  rw [← map_zsmul, units_smul_one]

namespace CubeFrame

variable {fr : CubeFrame D}

section Facts

variable (hS : IsEnlargedSet D (enlargedSet D)) (hsec : IsSectionData fr.d (sectionData fr.d))
  {t t' : ActiveTuple fr.k D.F} (ht : fr.IsAdmissible t) (ht' : fr.IsAdmissible t')
  {θ : Gal(D.L/D.F) → Residue D fr.d.lattice 2}
  (hθ : θ ∈ representatives fr.d 2 (fr.twistAt t))
  (hcol : ∀ g, residueMap D fr.d.lattice 2 1 (θ g) = fr.d.column g)
  (htab : ∀ P Q, fr.fixedPlaceTable (fr.primeAt t P) (fr.primeAt t Q) =
      fr.fixedPlaceTable (fr.primeAt t' P) (fr.primeAt t' Q))
  (hsplit : ∀ r, IsSplitIn (levelField fr.d (fr.k + 1)) (fr.primeAt t (.inr r)))
  (hsplit' : ∀ r, IsSplitIn (levelField fr.d (fr.k + 1)) (fr.primeAt t' (.inr r)))

include hS hsec ht ht' hθ hcol htab hsplit' in
theorem transferTwo_crossed : IsLocallyConstant (fr.transferTwo t t' θ) ∧
    (∀ g h, fr.transferTwo t t' θ (g * h) = fr.transferTwo t t' θ g +
      twistedAction D fr.d.lattice 2 (fr.twistAt t') g (fr.transferTwo t t' θ h)) ∧
    ∀ g, reduction 1 (fr.transferTwo t t' θ g) = fr.d.column g := by
  obtain ⟨hr, hrc⟩ := reference_spec hθ hcol
  have hr1 : ∀ g, reduction 1 (referenceCocycle fr.d g) = fr.d.column g := fun g => by
    rw [reduction_eq_residueMap, hrc]
  obtain ⟨hlcY, hcY⟩ := transferExtended_spec hS hsec ht ht' hθ hcol hsplit'
  refine ⟨isLocallyConstant_levelTwoOf hlcY hr.1,
    levelTwoOf_crossed _ hr.2.1 hr1 (transferExtended_snd hS hsec ht ht' htab) hcY,
    fun g => ?_⟩
  show reduction 1 (referenceCocycle fr.d g + doubling 1 _) = _
  rw [map_add, reduction_doubling, add_zero, hr1]

include hS hsec ht ht' hθ hcol htab hsplit' in
theorem transferTwo_decomposition (P : Position fr)
    (hPs : IsSplitIn (levelField fr.d (fr.k + 1)) (fr.primeAt t P))
    (hPs' : IsSplitIn (levelField fr.d (fr.k + 1)) (fr.primeAt t' P))
    (g : decomposition D.L (.inl (fr.primeAt t' P))) :
    fr.transferTwo t t' θ g.1 = if quadraticCharacter D.L (fr.twistAt t') g.1 = 1 then 0
      else θ (selTau D.L (fr.primeAt t P)) := by
  obtain ⟨hlc, hc, hred⟩ := transferTwo_crossed hS hsec ht ht' hθ hcol htab hsplit'
  have hq := fr.primeAt_not_mem ht P
  have hq' := fr.primeAt_not_mem ht' P
  have hodd' := odd_of_not_mem_enlargedSet hS hq'
  have hin := (selTau_spec (L := D.L) _ (odd_of_not_mem_enlargedSet hS hq)).1
  obtain ⟨hτi', -⟩ := selTau_spec (L := D.L) _ hodd'
  have hwred : reduction 1 (θ (selTau D.L (fr.primeAt t P))) = 0 := by
    rw [reduction_eq_residueMap, hcol, column_inertia hS fr.d hq hin]
  let c : decomposition D.L (.inl (fr.primeAt t' P)) → Residue D fr.d.lattice 2 := fun g =>
    if quadraticCharacter D.L (fr.twistAt t') g.1 = 1 then 0
      else θ (selTau D.L (fr.primeAt t P))
  have hcred : ∀ g, reduction 1 (c g) = 0 := by
    intro g
    simp only [c]
    split_ifs
    · exact map_zero _
    · exact hwred
  have hxred : ∀ g : decomposition D.L (.inl (fr.primeAt t' P)),
      reduction 1 (fr.transferTwo t t' θ g.1) = 0 := fun g => by
    rw [hred, column_of_split fr.d hPs' g.2]
  have hact : ∀ (g : decomposition D.L (.inl (fr.primeAt t' P))) (y : Residue D fr.d.lattice 2),
      twistedAction D fr.d.lattice 2 (fr.twistAt t') g.1 y =
        ((quadraticCharacter D.L (fr.twistAt t') g.1 : ℤˣ) : ℤ) • y := fun g y => by
    unfold twistedAction
    rw [residueAction_two_of_split hPs' g.2]
  have hccross : ∀ g h, c (g * h) =
      c g + ((quadraticCharacter D.L (fr.twistAt t') g.1 : ℤˣ) : ℤ) • c h := by
    intro g h
    simp only [c, Subgroup.coe_mul, map_mul]
    rcases Int.units_eq_one_or (quadraticCharacter D.L (fr.twistAt t') g.1) with h1 | h1 <;>
      rcases Int.units_eq_one_or (quadraticCharacter D.L (fr.twistAt t') h.1) with h2 | h2 <;>
      simp [h1, h2]
  let d' : decomposition D.L (.inl (fr.primeAt t' P)) → Residue D fr.d.lattice 2 :=
    fun g => fr.transferTwo t t' θ g.1 - c g
  have hdred : ∀ g, reduction 1 (d' g) = 0 := fun g => by
    simp only [d', map_sub, hxred, hcred, sub_zero]
  have hdd : ∀ g, doubling 1 (halving (d' g)) = d' g := fun g => doubling_halving (hdred g)
  have hdadd : ∀ g h, d' (g * h) = d' g + d' h := by
    intro g h
    have e1 : d' (g * h) = d' g +
        ((quadraticCharacter D.L (fr.twistAt t') g.1 : ℤˣ) : ℤ) • d' h := by
      simp only [d']
      rw [Subgroup.coe_mul, hc, hact, hccross, zsmul_sub]
      abel
    rw [e1, ← hdd h, units_smul_doubling]
  have headd : ∀ g h, halving (d' (g * h)) = halving (d' g) + halving (d' h) := by
    intro g h
    apply doubling_injective 1
    rw [hdd, map_add, hdd, hdd, hdadd]
  have hclc : IsLocallyConstant c :=
    ((isLocallyConstant_quadraticCharacter (L := D.L) (fr.twistAt t')).comp_continuous
      continuous_subtype_val).comp fun u =>
        if u = 1 then (0 : Residue D fr.d.lattice 2) else θ (selTau D.L (fr.primeAt t P))
  have helc : IsLocallyConstant fun g => halving (d' g) :=
    ((hlc.comp_continuous continuous_subtype_val).sub hclc).comp halving
  have hτ' : quadraticCharacter D.L (fr.twistAt t') (selTau D.L (fr.primeAt t' P)) ≠ 1 := by
    intro h
    have hb := fr.quadraticBit_twistAt_primeAt hS hsec ht' P
    rw [(quadraticBit_eq_zero_iff _ _).mpr h] at hb
    exact zero_ne_one hb
  have heτ : ∀ h : selTau D.L (fr.primeAt t' P) ∈ decomposition D.L (.inl (fr.primeAt t' P)),
      halving (d' ⟨_, h⟩) = 0 := fun h => by
    simp only [d', c, hτ', ↓reduceIte, transferTwo_tau hS hsec ht ht' hθ hcol hsplit' P,
      sub_self, halving_zero]
  have hτχ : quadraticCharacter D.L (fr.twistAt t) (selTau D.L (fr.primeAt t P)) = -1 := by
    rcases Int.units_eq_one_or (quadraticCharacter D.L (fr.twistAt t)
      (selTau D.L (fr.primeAt t P))) with h | h
    · have hb := fr.quadraticBit_twistAt_primeAt hS hsec ht P
      rw [(quadraticBit_eq_zero_iff _ _).mpr h] at hb
      exact absurd hb zero_ne_one
    · exact h
  have hθφ := representative_decomposition fr.d 2 _ hθ (fr.primeAt t P) (fun h => hq (hS.1 h))
    hin hτχ (selPhi_spec (L := D.L) (fr.primeAt t P)).2
    (fun y hy => scaled_antitone (by omega)
      (levelKernel_of_split hPs (selPhi_spec (L := D.L) (fr.primeAt t P)).2 y hy))
  have hχφ : quadraticCharacter D.L (fr.twistAt t) (selPhi D.L (fr.primeAt t P)) =
      quadraticCharacter D.L (fr.twistAt t') (selPhi D.L (fr.primeAt t' P)) := by
    have hb := quadraticBit_phi_eq hS hsec ht ht' htab P
    rcases Int.units_eq_one_or (quadraticCharacter D.L (fr.twistAt t)
      (selPhi D.L (fr.primeAt t P))) with h1 | h1 <;>
      rcases Int.units_eq_one_or (quadraticCharacter D.L (fr.twistAt t')
        (selPhi D.L (fr.primeAt t' P))) with h2 | h2
    · rw [h1, h2]
    · rw [(quadraticBit_eq_zero_iff _ _).mpr h1, quadraticBit_of_neg h2] at hb
      exact absurd hb zero_ne_one
    · rw [quadraticBit_of_neg h1, (quadraticBit_eq_zero_iff _ _).mpr h2] at hb
      exact absurd hb one_ne_zero
    · rw [h1, h2]
  have heφ : ∀ h : selPhi D.L (fr.primeAt t' P) ∈ decomposition D.L (.inl (fr.primeAt t' P)),
      halving (d' ⟨_, h⟩) = 0 := fun h => by
    simp only [d', c]
    rw [transferTwo_phi hS hsec ht hθ hcol htab P hPs hPs', hθφ, hχφ, sub_self, halving_zero]
  have he := eq_zero_on_decomposition (M := Residue D fr.d.lattice 1) _ hodd' residue_add_self
    (fun g => halving (d' g)) helc
    headd heτ heφ g
  have hd0 : d' g = 0 := by rw [← hdd g, he, map_zero]
  exact sub_eq_zero.mp hd0

include hS hsec ht ht' hθ hcol htab hsplit hsplit' in
theorem transferTwo_mem :
    fr.transferTwo t t' θ ∈ representatives fr.d 2 (fr.twistAt t') ∧
      (∀ g, residueMap D fr.d.lattice 2 1 (fr.transferTwo t t' θ g) = fr.d.column g) ∧
      (IsFull fr.d 2 fr.X (fr.twistAt t) θ ↔
        IsFull fr.d 2 fr.X (fr.twistAt t') (fr.transferTwo t t' θ)) := by
  obtain ⟨hlc, hc, hred⟩ := transferTwo_crossed hS hsec ht ht' hθ hcol htab hsplit'
  obtain ⟨hr, hrc⟩ := reference_spec hθ hcol
  have hr1 : ∀ g, reduction 1 (referenceCocycle fr.d g) = fr.d.column g := fun g => by
    rw [reduction_eq_residueMap, hrc]
  have hθ1 : ∀ g, reduction 1 (θ g) = fr.d.column g := fun g => by
    rw [reduction_eq_residueMap, hcol]
  have hθL := levelTwoOf_extendedCocycle (fr.twistAt t) hθ1 hr1
  refine ⟨⟨hlc, hc, fun v => ?_⟩, fun g => by rw [← reduction_eq_residueMap, hred],
    isFull_iff_of_values hS hsec ht ht' fun P =>
      (transferTwo_tau hS hsec ht ht' hθ hcol hsplit' P).symm⟩
  by_cases hold : IsOld (enlargedSet D) v ∨ ∃ p ∈ fr.inactive, v = .inl p
  · have heq : (fun g : decomposition D.L v => fr.transferTwo t t' θ g.1) = fun g => θ g.1 := by
      funext g
      calc fr.transferTwo t t' θ g.1 =
            levelTwoOf fr.d (extendedCocycle fr.d (fr.twistAt t) θ) g.1 := by
            simp only [CubeFrame.transferTwo, levelTwoOf, transferExtended_local htab hold g]
        _ = θ g.1 := congrFun hθL g.1
    rw [heq, ← fr.localAllowed_eq_of_fixedTable hS hsec ht ht' htab 2 v hold]
    exact hθ.2.2 v
  · rcases v with q | w
    swap
    · exact (hold (Or.inl trivial)).elim
    have hq : q ∉ enlargedSet D := fun h => hold (Or.inl h)
    have hqi : q ∉ fr.inactive := fun h => hold (Or.inr ⟨q, h, rfl⟩)
    have hqS : q ∉ D.S := fun h => hq (hS.1 h)
    by_cases hex : ∃ r, fr.primeAt t' (.inr r) = q
    · obtain ⟨r, rfl⟩ := hex
      refine split_mem_localAllowed fr.d 2 _ _ hqS
        (fun g hg y hy => scaled_antitone (by omega) (levelKernel_of_split (hsplit' r) hg y hy))
        (θ (selTau D.L (fr.primeAt t (.inr r)))) _ fun g => ?_
      exact transferTwo_decomposition hS hsec ht ht' hθ hcol htab hsplit' (.inr r) (hsplit r)
        (hsplit' r) g
    · simp only [not_exists] at hex
      have hex' : ∀ Q, fr.primeAt t' Q ≠ q := by
        rintro (p | r)
        · exact fun h => hqi (by rw [← h]; exact p.2)
        · exact hex r
      refine unramified_mem_localAllowed fr.d 2 _ q hqS (fun g hg =>
        fr.quadraticCharacter_twistAt_inertia hS hsec t' ht' q hq hqi
          (fun i h => hex' (.inr (.inl i)) h.symm) (fun h => hex' (.inr (.inr false)) h.symm)
          (fun h => hex' (.inr (.inr true)) h.symm) hg) _
        (hlc.comp_continuous continuous_subtype_val)
        (fun g h => by simp only [Subgroup.coe_mul]; rw [hc]) (fun g hg => ?_)
      show fr.transferTwo t t' θ g.1 = 0
      have hY := transferExtended_inertia hS hsec ht ht' hθ hcol hsplit' hq hex' hg
      have hrg : referenceCocycle fr.d g.1 = 0 :=
        representative_inertia_eq_zero fr.d 2 _ hr q hqS hg (reference_inertia hS fr.d hq hg)
      simp only [CubeFrame.transferTwo, levelTwoOf, hY, hrg, Prod.fst_zero, Prod.snd_zero,
        zero_smul_residue, sub_zero, map_zero, add_zero]

include hS hsec ht ht' hθ hcol htab hsplit' in
theorem transferTwo_transferTwo : fr.transferTwo t' t (fr.transferTwo t t' θ) = θ := by
  obtain ⟨hr, hrc⟩ := reference_spec hθ hcol
  have hr1 : ∀ g, reduction 1 (referenceCocycle fr.d g) = fr.d.column g := fun g => by
    rw [reduction_eq_residueMap, hrc]
  have hθ1 : ∀ g, reduction 1 (θ g) = fr.d.column g := fun g => by
    rw [reduction_eq_residueMap, hcol]
  have hE : extendedCocycle fr.d (fr.twistAt t') (fr.transferTwo t t' θ) =
      fr.transferExtended t t' θ :=
    extendedCocycle_levelTwoOf _ (transferExtended_snd hS hsec ht ht' htab)
  have hT : fr.transferExtended t' t (fr.transferTwo t t' θ) =
      extendedCocycle fr.d (fr.twistAt t) θ := by
    funext g
    show extendedCocycle fr.d (fr.twistAt t') (fr.transferTwo t t' θ) g -
        ∑ Q, sectionExtended fr.d (fr.primeAt t' Q) (extendedCocycle fr.d (fr.twistAt t')
          (fr.transferTwo t t' θ) (selTau D.L (fr.primeAt t' Q))) g +
        ∑ Q, sectionExtended fr.d (fr.primeAt t Q) (extendedCocycle fr.d (fr.twistAt t')
          (fr.transferTwo t t' θ) (selTau D.L (fr.primeAt t' Q))) g =
      extendedCocycle fr.d (fr.twistAt t) θ g
    rw [hE]
    simp only [transferExtended_tau hS hsec ht ht' hθ hcol hsplit']
    simp only [CubeFrame.transferExtended, CubeFrame.oldPartTwo]
    abel
  show levelTwoOf fr.d (fr.transferExtended t' t (fr.transferTwo t t' θ)) = θ
  rw [hT]
  exact levelTwoOf_extendedCocycle _ hθ1 hr1

end Facts

theorem fullCount_eq_of_fixedTable (hS : IsEnlargedSet D (enlargedSet D))
    (hsec : IsSectionData fr.d (sectionData fr.d)) {t t' : ActiveTuple fr.k D.F}
    (ht : fr.IsAdmissible t) (ht' : fr.IsAdmissible t')
    (htab : ∀ P Q, fr.fixedPlaceTable (fr.primeAt t P) (fr.primeAt t Q) =
      fr.fixedPlaceTable (fr.primeAt t' P) (fr.primeAt t' Q))
    (hsplit : ∀ r, IsSplitIn (levelField fr.d (fr.k + 1)) (fr.primeAt t (.inr r)))
    (hsplit' : ∀ r, IsSplitIn (levelField fr.d (fr.k + 1)) (fr.primeAt t' (.inr r))) :
    fullCount fr.d fr.X (fr.twistAt t) = fullCount fr.d fr.X (fr.twistAt t') := by
  unfold fullCount
  have htab' : ∀ P Q, fr.fixedPlaceTable (fr.primeAt t' P) (fr.primeAt t' Q) =
      fr.fixedPlaceTable (fr.primeAt t P) (fr.primeAt t Q) := fun P Q => (htab P Q).symm
  refine Set.ncard_congr (fun θ _ => fr.transferTwo t t' θ) (fun θ hθ => ?_)
    (fun θ₁ θ₂ h₁ h₂ e => ?_) (fun θ' hθ' => ?_)
  · obtain ⟨hm, hc, hf⟩ := transferTwo_mem hS hsec ht ht' hθ.1 hθ.2.1 htab hsplit hsplit'
    exact ⟨hm, hc, hf.mp hθ.2.2⟩
  · rw [← transferTwo_transferTwo hS hsec ht ht' h₁.1 h₁.2.1 htab hsplit', e,
      transferTwo_transferTwo hS hsec ht ht' h₂.1 h₂.2.1 htab hsplit']
  · obtain ⟨hm, hc, hf⟩ := transferTwo_mem hS hsec ht' ht hθ'.1 hθ'.2.1 htab' hsplit' hsplit
    exact ⟨fr.transferTwo t' t θ', ⟨hm, hc, hf.mp hθ'.2.2⟩,
      transferTwo_transferTwo hS hsec ht' ht hθ'.1 hθ'.2.1 htab' hsplit⟩

end CubeFrame

theorem tableDecidesCountsSplit_of (hS : ∀ D : Datum, IsEnlargedSet D (enlargedSet D))
    (hsec : ∀ (D : Datum) (d : LowDatum D), IsSectionData d (sectionData d)) :
    TableDecidesCountsSplit := by
  intro D fr hi hA hB t t' ht ht' htab
  have hsp := CubeFrame.split_of_records ⟨hi, hA, hB⟩ ht
  have hsp' := CubeFrame.split_of_records ⟨hi, hA, hB⟩ ht'
  obtain ⟨hloc, hfull⟩ := tableDecidesLocalDataFixed_of hS hsec D fr t t' ht ht' htab
  exact ⟨CubeFrame.fullCount_eq_of_fixedTable (hS D) (hsec D fr.d) ht ht' htab hsp hsp',
    CubeFrame.allowedCount_eq_of_fixedTable (hS D) (hsec D fr.d) ht ht' htab hsp hsp', hloc,
    hfull⟩

end B0198.Moment.Cube
