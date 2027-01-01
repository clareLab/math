module

public import B0198.Moment.Local.SectionFamilies

@[expose] public section

noncomputable section

namespace B0198.Moment.Local

open B0198.Arithmetic B0198.Twists NumberField B0198.Moment

variable {D : Datum}

theorem exists_sectionFamily (hS : IsEnlargedSet D (enlargedSet D)) (d : LowDatum D)
    {U : Type} [AddCommGroup U] [Module (ZMod 2) U] (act : Gal(D.L/D.F) → U →+ U)
    (one : ∀ x, act 1 x = x) (mul : ∀ g h x, act (g * h) x = act g (act h x))
    (triv : ∀ g ∈ (residualField D d.lattice).fixingSubgroup, ∀ x, act g x = x) :
    ∃ R : PrimeIdeal D.F → U →+ (Gal(D.L/D.F) → U), ∀ p : PrimeIdeal D.F,
      (2 : 𝓞 D.F) ∉ p.asIdeal → p ∉ enlargedSet D → ∀ t, act (selPhi D.L p) t = t →
        (t, R p t) ∈ sectionPairs d act p := by
  classical
  have key : ∀ p : PrimeIdeal D.F, ∃ Rp : U →+ (Gal(D.L/D.F) → U),
      (2 : 𝓞 D.F) ∉ p.asIdeal → p ∉ enlargedSet D → ∀ t, act (selPhi D.L p) t = t →
        (t, Rp t) ∈ sectionPairs d act p := by
    intro p
    by_cases hp : (2 : 𝓞 D.F) ∉ p.asIdeal ∧ p ∉ enlargedSet D
    · let A : AddSubgroup U :=
        { carrier := {t | act (selPhi D.L p) t = t}
          add_mem' := fun {a b} ha hb => by
            change act _ (a + b) = a + b
            rw [map_add, ha, hb]
          zero_mem' := map_zero _
          neg_mem' := fun {a} ha => by
            change act _ (-a) = -a
            rw [map_neg, ha] }
      obtain ⟨Rp, hRp⟩ := exists_additive_selection A (sectionPairs d act p)
        fun t ht => exists_section_value hS d act one mul triv p hp.1 hp.2 t ht
      exact ⟨Rp, fun _ _ t ht => hRp t ht⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ hp⟩
  choose R hR using key
  exact ⟨R, hR⟩

theorem isSectionFamily_of_mem (d : LowDatum D) {U : Type} [AddCommGroup U]
    (act : Gal(D.L/D.F) → U →+ U) (R : PrimeIdeal D.F → U →+ (Gal(D.L/D.F) → U))
    (h : ∀ p : PrimeIdeal D.F, (2 : 𝓞 D.F) ∉ p.asIdeal → p ∉ enlargedSet D →
      ∀ t, act (selPhi D.L p) t = t → (t, R p t) ∈ sectionPairs d act p) :
    IsSectionFamily D (fun g => ⇑(act g)) R := fun p h1 h2 t ht =>
  have m := (mem_sectionPairs d act p _).mp (h p h1 h2 t ht)
  ⟨m.1, m.2.1, m.2.2.1, m.2.2.2.1⟩

variable {T : Set (Space D.n)}

theorem residueHom_triv (hT : IsStableLattice D.ρ T) {g : Gal(D.L/D.F)}
    (hg : g ∈ (residualField D T).fixingSubgroup) (x : Residue D T 1) :
    residueHom hT.2 1 g x = x := by
  rw [← residueAction_eq hT.2 1]
  exact residueAction_eq_self_of_mem hT hg x

theorem zmod_zero_smul (x : Residue D T 1) : (0 : ZMod 2) • x = 0 := zero_nsmul x

theorem zmod_one_smul (x : Residue D T 1) : (1 : ZMod 2) • x = x := one_nsmul x

def dualHom (hT : IsStableLattice D.ρ T) (g : Gal(D.L/D.F)) :
    (Residue D T 1 →+ ZMod 2) →+ (Residue D T 1 →+ ZMod 2) where
  toFun l := l.comp (residueHom hT.2 1 g⁻¹)
  map_zero' := AddMonoidHom.zero_comp _
  map_add' _ _ := AddMonoidHom.add_comp _ _ _

theorem dualAction_eq (hT : IsStableLattice D.ρ T) :
    dualAction D T = fun g => ⇑(dualHom hT g) := by
  funext g l
  apply AddMonoidHom.ext
  intro x
  have hspec := Classical.epsilon_spec (p := fun l' : Residue D T 1 →+ ZMod 2 =>
      ∀ x, l' x = l (residueAction D T 1 g⁻¹ x))
    ⟨l.comp (residueHom hT.2 1 g⁻¹), fun x => by rw [residueAction_eq hT.2 1]; rfl⟩
  refine (hspec x).trans ?_
  rw [residueAction_eq hT.2 1]
  rfl

theorem dualHom_one (hT : IsStableLattice D.ρ T) (l : Residue D T 1 →+ ZMod 2) :
    dualHom hT 1 l = l := by
  apply AddMonoidHom.ext
  intro x
  change l (residueHom hT.2 1 1⁻¹ x) = l x
  rw [inv_one, residueHom_one]

theorem dualHom_mul (hT : IsStableLattice D.ρ T) (g h : Gal(D.L/D.F))
    (l : Residue D T 1 →+ ZMod 2) : dualHom hT (g * h) l = dualHom hT g (dualHom hT h l) := by
  apply AddMonoidHom.ext
  intro x
  change l (residueHom hT.2 1 (g * h)⁻¹ x) = l (residueHom hT.2 1 h⁻¹ (residueHom hT.2 1 g⁻¹ x))
  rw [mul_inv_rev, residueHom_mul]

theorem dualHom_triv (hT : IsStableLattice D.ρ T) {g : Gal(D.L/D.F)}
    (hg : g ∈ (residualField D T).fixingSubgroup) (l : Residue D T 1 →+ ZMod 2) :
    dualHom hT g l = l := by
  apply AddMonoidHom.ext
  intro x
  change l (residueHom hT.2 1 g⁻¹ x) = l x
  rw [residueHom_triv hT (inv_mem hg)]

def extendedHom (d : LowDatum D) (g : Gal(D.L/D.F)) :
    Residue D d.lattice 1 × ZMod 2 →+ Residue D d.lattice 1 × ZMod 2 where
  toFun m := (residueHom (lowDatum_stable d).2 1 g m.1 + m.2 • d.column g, m.2)
  map_zero' := by simp
  map_add' m m' := by
    refine Prod.ext ?_ rfl
    simp only [Prod.fst_add, Prod.snd_add, map_add, add_smul]
    abel

theorem extendedHom_apply (d : LowDatum D) (g : Gal(D.L/D.F))
    (m : Residue D d.lattice 1 × ZMod 2) :
    extendedHom d g m = (residueHom (lowDatum_stable d).2 1 g m.1 + m.2 • d.column g, m.2) :=
  rfl

theorem extendedAction_eq (d : LowDatum D) :
    extendedAction d = fun g => ⇑(extendedHom d g) := by
  funext g m
  change (residueAction D d.lattice 1 g m.1 + m.2 • d.column g, m.2) = _
  rw [residueAction_eq (lowDatum_stable d).2 1]
  rfl

theorem extendedHom_one (d : LowDatum D) (m : Residue D d.lattice 1 × ZMod 2) :
    extendedHom d 1 m = m := by
  rw [extendedHom_apply, residueHom_one, column_one, smul_zero, add_zero]

theorem extendedHom_mul (d : LowDatum D) (g h : Gal(D.L/D.F))
    (m : Residue D d.lattice 1 × ZMod 2) :
    extendedHom d (g * h) m = extendedHom d g (extendedHom d h m) := by
  have hc := (column_isLowColumn d).2.1 g h
  rw [residueAction_eq (lowDatum_stable d).2 1] at hc
  have hs : ∀ x : Residue D d.lattice 1,
      residueHom (lowDatum_stable d).2 1 g (m.2 • x) =
        m.2 • residueHom (lowDatum_stable d).2 1 g x :=
    fun x => ((residueHom (lowDatum_stable d).2 1 g).toZModLinearMap 2).map_smul m.2 x
  rw [extendedHom_apply, extendedHom_apply, extendedHom_apply]
  refine Prod.ext ?_ rfl
  simp only [hc, residueHom_mul, map_add, hs, smul_add]
  abel

theorem extendedHom_triv (d : LowDatum D) {g : Gal(D.L/D.F)}
    (hg : g ∈ (residualField D d.lattice).fixingSubgroup) (m : Residue D d.lattice 1 × ZMod 2) :
    extendedHom d g m = m := by
  rw [extendedHom_apply, residueHom_triv (lowDatum_stable d) hg, column_eq_zero_of_mem d hg,
    smul_zero, add_zero]

def extendedDualHom (d : LowDatum D) (g : Gal(D.L/D.F)) :
    (Residue D d.lattice 1 × ZMod 2 →+ ZMod 2) →+ (Residue D d.lattice 1 × ZMod 2 →+ ZMod 2) where
  toFun l := l.comp (extendedHom d g⁻¹)
  map_zero' := AddMonoidHom.zero_comp _
  map_add' _ _ := AddMonoidHom.add_comp _ _ _

theorem extendedDualAction_eq (d : LowDatum D) :
    extendedDualAction d = fun g => ⇑(extendedDualHom d g) := by
  funext g l
  apply AddMonoidHom.ext
  intro m
  have e := extendedAction_eq d
  have hspec := Classical.epsilon_spec
    (p := fun l' : Residue D d.lattice 1 × ZMod 2 →+ ZMod 2 =>
      ∀ m, l' m = l (extendedAction d g⁻¹ m))
    ⟨l.comp (extendedHom d g⁻¹), fun m => by rw [e]; rfl⟩
  refine (hspec m).trans ?_
  rw [e]
  rfl

theorem extendedDualHom_one (d : LowDatum D) (l : Residue D d.lattice 1 × ZMod 2 →+ ZMod 2) :
    extendedDualHom d 1 l = l := by
  apply AddMonoidHom.ext
  intro m
  change l (extendedHom d 1⁻¹ m) = l m
  rw [inv_one, extendedHom_one]

theorem extendedDualHom_mul (d : LowDatum D) (g h : Gal(D.L/D.F))
    (l : Residue D d.lattice 1 × ZMod 2 →+ ZMod 2) :
    extendedDualHom d (g * h) l = extendedDualHom d g (extendedDualHom d h l) := by
  apply AddMonoidHom.ext
  intro m
  change l (extendedHom d (g * h)⁻¹ m) = l (extendedHom d h⁻¹ (extendedHom d g⁻¹ m))
  rw [mul_inv_rev, extendedHom_mul]

theorem extendedDualHom_triv (d : LowDatum D) {g : Gal(D.L/D.F)}
    (hg : g ∈ (residualField D d.lattice).fixingSubgroup)
    (l : Residue D d.lattice 1 × ZMod 2 →+ ZMod 2) : extendedDualHom d g l = l := by
  apply AddMonoidHom.ext
  intro m
  change l (extendedHom d g⁻¹ m) = l m
  rw [extendedHom_triv d (inv_mem hg)]

def embedHom (d : LowDatum D) :
    (Gal(D.L/D.F) → Residue D d.lattice 1) →+ (Gal(D.L/D.F) → Residue D d.lattice 1 × ZMod 2) :=
  AddMonoidHom.mk' (fun c g => (c g, 0)) fun c c' => by
    funext g
    simp

theorem embed_mem (d : LowDatum D) (p : PrimeIdeal D.F) (s : Residue D d.lattice 1)
    (c : Gal(D.L/D.F) → Residue D d.lattice 1)
    (h : (s, c) ∈ sectionPairs d (residueHom (lowDatum_stable d).2 1) p) :
    ((s, 0), embedHom d c) ∈ sectionPairs d (extendedHom d) p := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := (mem_sectionPairs _ _ _ _).mp h
  refine (mem_sectionPairs _ _ _ _).mpr
    ⟨?_, fun g k => ?_, ?_, fun q hq ne g hg => ?_, fun hs v hv => ?_⟩
  · exact h1.comp (fun x => (x, (0 : ZMod 2)))
  · change (c (g * k), (0 : ZMod 2)) = (c g, 0) + extendedHom d g (c k, 0)
    rw [extendedHom_apply]
    dsimp only
    rw [zmod_zero_smul, add_zero]
    exact Prod.ext (h2 g k) (zero_add 0).symm
  · change (c (selTau D.L p), (0 : ZMod 2)) = (s, 0)
    rw [show c (selTau D.L p) = s from h3]
  · change (c g, (0 : ZMod 2)) = (0, 0)
    rw [show c g = 0 from h4 q hq ne g hg]
  · obtain ⟨b, hb⟩ := h5 hs v hv
    refine ⟨(b, 0), fun g hg => ?_⟩
    change (c g, (0 : ZMod 2)) = extendedHom d g (b, 0) - (b, 0)
    rw [extendedHom_apply]
    dsimp only
    rw [zmod_zero_smul, add_zero]
    exact Prod.ext (hb g hg) (sub_zero 0).symm

theorem exists_extendedFamily (hS : IsEnlargedSet D (enlargedSet D)) (d : LowDatum D)
    (RV : PrimeIdeal D.F → Residue D d.lattice 1 →+ (Gal(D.L/D.F) → Residue D d.lattice 1))
    (hV : ∀ p : PrimeIdeal D.F, (2 : 𝓞 D.F) ∉ p.asIdeal → p ∉ enlargedSet D →
      ∀ t, residueHom (lowDatum_stable d).2 1 (selPhi D.L p) t = t →
        (t, RV p t) ∈ sectionPairs d (residueHom (lowDatum_stable d).2 1) p) :
    ∃ RM : PrimeIdeal D.F → (Residue D d.lattice 1 × ZMod 2) →+
        (Gal(D.L/D.F) → Residue D d.lattice 1 × ZMod 2),
      IsSectionFamily D (extendedAction d) RM ∧ ∀ p s g, RM p (s, 0) g = (RV p s g, 0) := by
  classical
  have hT := lowDatum_stable d
  have key : ∀ p : PrimeIdeal D.F, ∃ RMp : (Residue D d.lattice 1 × ZMod 2) →+
      (Gal(D.L/D.F) → Residue D d.lattice 1 × ZMod 2),
      (∀ s g, RMp (s, 0) g = (RV p s g, 0)) ∧ ((2 : 𝓞 D.F) ∉ p.asIdeal →
        p ∉ enlargedSet D → ∀ t, extendedHom d (selPhi D.L p) t = t →
          (t, RMp t) ∈ sectionPairs d (extendedHom d) p) := by
    intro p
    by_cases hp : (2 : 𝓞 D.F) ∉ p.asIdeal ∧ p ∉ enlargedSet D
    swap
    · refine ⟨(embedHom d).comp ((RV p).comp (AddMonoidHom.fst _ _)), fun s g => rfl,
        fun h1 h2 => absurd ⟨h1, h2⟩ hp⟩
    obtain ⟨s₁, Y, hY⟩ : ∃ s₁ : Residue D d.lattice 1,
        ∃ Y : Gal(D.L/D.F) → Residue D d.lattice 1 × ZMod 2,
        ∀ s, extendedHom d (selPhi D.L p) (s, 1) = (s, 1) →
          extendedHom d (selPhi D.L p) (s₁, 1) = (s₁, 1) ∧
            ((s₁, 1), Y) ∈ sectionPairs d (extendedHom d) p := by
      by_cases hex : ∃ s, extendedHom d (selPhi D.L p) (s, 1) = (s, 1)
      · obtain ⟨s₁, hs₁⟩ := hex
        obtain ⟨Y, hY⟩ := exists_section_value hS d (extendedHom d) (extendedHom_one d)
          (extendedHom_mul d) (fun g hg m => extendedHom_triv d hg m) p hp.1 hp.2 (s₁, 1) hs₁
        exact ⟨s₁, Y, fun _ _ => ⟨hs₁, hY⟩⟩
      · exact ⟨0, 0, fun s hs => absurd ⟨s, hs⟩ hex⟩
    let lin : Residue D d.lattice 1 × ZMod 2 →+ Residue D d.lattice 1 :=
      AddMonoidHom.mk' (fun m => m.1 - m.2 • s₁) fun m m' => by
        simp only [Prod.fst_add, Prod.snd_add, add_smul]
        abel
    let ysm : Residue D d.lattice 1 × ZMod 2 →+ (Gal(D.L/D.F) → Residue D d.lattice 1 × ZMod 2) :=
      AddMonoidHom.mk' (fun m g => (m.2 • (Y g).1, m.2 * (Y g).2)) fun m m' => by
        funext g
        refine Prod.ext ?_ ?_
        · simp only [Prod.snd_add, add_smul, Pi.add_apply, Prod.fst_add]
        · simp only [Prod.snd_add, add_mul, Pi.add_apply]
    have hval (m : Residue D d.lattice 1 × ZMod 2) (g : Gal(D.L/D.F)) :
        ((embedHom d).comp ((RV p).comp lin) + ysm) m g =
          (RV p (m.1 - m.2 • s₁) g + m.2 • (Y g).1, m.2 * (Y g).2) := by
      change (RV p (m.1 - m.2 • s₁) g, 0) + (m.2 • (Y g).1, m.2 * (Y g).2) = _
      exact Prod.ext rfl (zero_add _)
    refine ⟨(embedHom d).comp ((RV p).comp lin) + ysm, fun s g => ?_, fun _ _ t ht => ?_⟩
    · rw [hval]
      simp only [zmod_zero_smul, sub_zero, add_zero, zero_mul]
    obtain ⟨s, e⟩ := t
    have hfixV (s' : Residue D d.lattice 1)
        (h : residueHom hT.2 1 (selPhi D.L p) s' = s') :
        ((s', 0), embedHom d (RV p s')) ∈ sectionPairs d (extendedHom d) p :=
      embed_mem d p s' _ (hV p hp.1 hp.2 s' h)
    rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) e with rfl | rfl
    · have h0 : residueHom hT.2 1 (selPhi D.L p) s = s := by
        have := congrArg Prod.fst ht
        rw [extendedHom_apply] at this
        simpa only [zmod_zero_smul, add_zero] using this
      have hF : ((embedHom d).comp ((RV p).comp lin) + ysm) (s, 0) = embedHom d (RV p s) := by
        funext g
        rw [hval]
        simp only [zmod_zero_smul, sub_zero, add_zero, zero_mul]
        rfl
      rw [hF]
      exact hfixV s h0
    · have h1 : residueHom hT.2 1 (selPhi D.L p) s + d.column (selPhi D.L p) = s := by
        have := congrArg Prod.fst ht
        rw [extendedHom_apply] at this
        simpa only [zmod_one_smul] using this
      obtain ⟨hs₁, hYm⟩ := hY s ht
      have h1' : residueHom hT.2 1 (selPhi D.L p) s₁ + d.column (selPhi D.L p) = s₁ := by
        have := congrArg Prod.fst hs₁
        rw [extendedHom_apply] at this
        simpa only [zmod_one_smul] using this
      have hdiff : residueHom hT.2 1 (selPhi D.L p) (s - s₁) = s - s₁ := by
        rw [map_sub]
        calc residueHom hT.2 1 (selPhi D.L p) s - residueHom hT.2 1 (selPhi D.L p) s₁
            = (residueHom hT.2 1 (selPhi D.L p) s + d.column (selPhi D.L p)) -
                (residueHom hT.2 1 (selPhi D.L p) s₁ + d.column (selPhi D.L p)) := by abel
          _ = s - s₁ := by rw [h1, h1']
      have hF : ((embedHom d).comp ((RV p).comp lin) + ysm) (s, 1) =
          embedHom d (RV p (s - s₁)) + Y := by
        funext g
        rw [hval]
        refine Prod.ext ?_ ?_
        · simp only [zmod_one_smul]
          rfl
        · simp only [one_mul]
          exact (zero_add _).symm
      have e : ((s, (1 : ZMod 2)), embedHom d (RV p (s - s₁)) + Y) =
          ((s - s₁, 0), embedHom d (RV p (s - s₁))) + ((s₁, 1), Y) :=
        Prod.ext (Prod.ext (sub_add_cancel s s₁).symm (zero_add 1).symm) rfl
      rw [hF, e]
      exact (sectionPairs d (extendedHom d) p).add_mem (hfixV _ hdiff) hYm
  choose RM hRM using key
  refine ⟨RM, fun p h1 h2 t ht => ?_, fun p => (hRM p).1⟩
  rw [extendedAction_eq] at ht ⊢
  have m := (mem_sectionPairs _ _ _ _).mp ((hRM p).2 h1 h2 t ht)
  exact ⟨m.1, m.2.1, m.2.2.1, m.2.2.2.1⟩

theorem section_data (hS : IsEnlargedSet D (enlargedSet D)) (d : LowDatum D) :
    ∃ R, IsSectionData d R := by
  classical
  have hT := lowDatum_stable d
  obtain ⟨RV, hV⟩ := exists_sectionFamily hS d (residueHom hT.2 1) (residueHom_one hT.2 1)
    (residueHom_mul hT.2 1) (fun g hg x => residueHom_triv hT hg x)
  obtain ⟨RD, hD⟩ := exists_sectionFamily hS d (dualHom hT) (dualHom_one hT) (dualHom_mul hT)
    (fun g hg l => dualHom_triv hT hg l)
  obtain ⟨RM, hM, hM0⟩ := exists_extendedFamily hS d RV hV
  obtain ⟨RMD, hMD⟩ := exists_sectionFamily hS d (extendedDualHom d) (extendedDualHom_one d)
    (extendedDualHom_mul d) (fun g hg l => extendedDualHom_triv d hg l)
  obtain ⟨RS, hRS⟩ := exists_sectionFamily hS d (fun _ => AddMonoidHom.id (ZMod 2))
    (fun _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
  have eV : residueAction D d.lattice 1 = fun g => ⇑(residueHom hT.2 1 g) :=
    funext (residueAction_eq hT.2 1)
  refine ⟨(RV, RD, RM, RMD, RS), ?_⟩
  unfold IsSectionData
  refine ⟨?_, ?_, hM, ?_, ?_, ?_, hM0⟩
  · rw [eV]
    exact isSectionFamily_of_mem d _ RV hV
  · rw [dualAction_eq hT]
    exact isSectionFamily_of_mem d _ RD hD
  · rw [extendedDualAction_eq d]
    exact isSectionFamily_of_mem d _ RMD hMD
  · exact isSectionFamily_of_mem d (fun _ => AddMonoidHom.id (ZMod 2)) RS hRS
  · intro p h1 h2 hs s v hv
    rw [eV]
    have hfix : residueHom hT.2 1 (selPhi D.L p) s = s :=
      residueHom_triv hT (mem_residual_of_split d hs (selPhi_spec (L := D.L) p).2) s
    exact ((mem_sectionPairs _ _ _ _).mp (hV p h1 h2 s hfix)).2.2.2.2 hs v hv

end B0198.Moment.Local
