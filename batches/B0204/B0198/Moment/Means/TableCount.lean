module

public import B0198.Moment.Means.TableColours

@[expose] public section

noncomputable section

namespace B0198.Moment.Means

open B0198.Arithmetic B0198.Twists B0198.Moment B0198.Moment.Cube NumberField Filter Topology

variable {D : Datum}

section Sections

variable (hsec : Local.SectionFamilies) (hbig : Arith.IsEnlargedAll) {d : LowDatum D}
  {p : PrimeIdeal D.F}
include hsec hbig

theorem sectionV_facts (hp : IsActivePrime d p) (s : Residue D d.lattice 1) :
    IsLocallyConstant (sectionV d p s) ∧
      (∀ g h, sectionV d p s (g * h) = sectionV d p s g + residueHom d g (sectionV d p s h)) ∧
      sectionV d p s (selTau D.L p) = s ∧
      ∀ q : PrimeIdeal D.F, q ∉ enlargedSet D → q ≠ p →
        ∀ g ∈ (primeAbove D.L q).inertia Gal(D.L/D.F), sectionV d p s g = 0 :=
  (sectionData_isSectionData hsec d).1 p (fun h => hp.1 ((hbig D).1 (D.dyadic p h))) hp.1 s
    (residueAction_fix hp.2 s)

theorem sectionDual_facts (hp : IsActivePrime d p) (l : Residue D d.lattice 1 →+ ZMod 2) :
    IsLocallyConstant (sectionDual d p l) ∧
      (∀ g h, sectionDual d p l (g * h) = sectionDual d p l g + dualHom d g (sectionDual d p l h)) ∧
      sectionDual d p l (selTau D.L p) = l ∧
      ∀ q : PrimeIdeal D.F, q ∉ enlargedSet D → q ≠ p →
        ∀ g ∈ (primeAbove D.L q).inertia Gal(D.L/D.F), sectionDual d p l g = 0 :=
  (sectionData_isSectionData hsec d).2.1 p (fun h => hp.1 ((hbig D).1 (D.dyadic p h))) hp.1 l
    (dualAction_fix hp.2 l)

theorem sectionExtended_facts (hp : IsActivePrime d p) (m : Residue D d.lattice 1 × ZMod 2) :
    IsLocallyConstant (sectionExtended d p m) ∧
      (∀ g h, sectionExtended d p m (g * h) =
        sectionExtended d p m g + extendedHom d g (sectionExtended d p m h)) ∧
      sectionExtended d p m (selTau D.L p) = m ∧
      ∀ q : PrimeIdeal D.F, q ∉ enlargedSet D → q ≠ p →
        ∀ g ∈ (primeAbove D.L q).inertia Gal(D.L/D.F), sectionExtended d p m g = 0 :=
  (sectionData_isSectionData hsec d).2.2.1 p (fun h => hp.1 ((hbig D).1 (D.dyadic p h))) hp.1 m
    (extendedAction_fix hp.2 m)

theorem sectionExtendedDual_facts (hp : IsActivePrime d p)
    (l : Residue D d.lattice 1 × ZMod 2 →+ ZMod 2) :
    IsLocallyConstant (sectionExtendedDual d p l) ∧
      (∀ g h, sectionExtendedDual d p l (g * h) =
        sectionExtendedDual d p l g + extendedDualHom d g (sectionExtendedDual d p l h)) ∧
      sectionExtendedDual d p l (selTau D.L p) = l ∧
      ∀ q : PrimeIdeal D.F, q ∉ enlargedSet D → q ≠ p →
        ∀ g ∈ (primeAbove D.L q).inertia Gal(D.L/D.F), sectionExtendedDual d p l g = 0 :=
  (sectionData_isSectionData hsec d).2.2.2.1 p (fun h => hp.1 ((hbig D).1 (D.dyadic p h))) hp.1
    l (extendedDualAction_fix hp.2 l)

theorem sectionScalar_facts (hp : IsActivePrime d p) :
    IsLocallyConstant (sectionScalar d p 1) ∧
      (∀ g h, sectionScalar d p 1 (g * h) =
        sectionScalar d p 1 g + trivialHom g (sectionScalar d p 1 h)) ∧
      sectionScalar d p 1 (selTau D.L p) = 1 ∧
      ∀ q : PrimeIdeal D.F, q ∉ enlargedSet D → q ≠ p →
        ∀ g ∈ (primeAbove D.L q).inertia Gal(D.L/D.F), sectionScalar d p 1 g = 0 :=
  (sectionData_isSectionData hsec d).2.2.2.2.1 p (fun h => hp.1 ((hbig D).1 (D.dyadic p h))) hp.1
    1 rfl

theorem oldScalar_unramified (htame : Local.TameGeneratorVanishing) (hp : IsActivePrime d p)
    (m : Residue D d.lattice 1 × ZMod 2) :
    IsUnramifiedCharacter (fun g => (sectionExtended d p m g).2 - m.2 * sectionScalar d p 1 g) := by
  have hodd : (2 : 𝓞 D.F) ∉ p.asIdeal := fun h => hp.1 ((hbig D).1 (D.dyadic p h))
  obtain ⟨e1, e2, e3, e4⟩ := sectionExtended_facts hsec hbig hp m
  obtain ⟨s1, s2, s3, s4⟩ := sectionScalar_facts hsec hbig hp
  have hlc : IsLocallyConstant
      (fun g => (sectionExtended d p m g).2 - m.2 * sectionScalar d p 1 g) :=
    (e1.comp Prod.snd).comp₂ s1 (fun u w => u - m.2 * w)
  have hadd : ∀ g h, (sectionExtended d p m (g * h)).2 - m.2 * sectionScalar d p 1 (g * h) =
      ((sectionExtended d p m g).2 - m.2 * sectionScalar d p 1 g) +
        ((sectionExtended d p m h).2 - m.2 * sectionScalar d p 1 h) := by
    intro g h
    rw [e2 g h, s2 g h]
    change (sectionExtended d p m g).2 + (sectionExtended d p m h).2 -
      m.2 * (sectionScalar d p 1 g + sectionScalar d p 1 h) = _
    ring
  refine ⟨hlc, hadd, fun q hq g hg => ?_⟩
  by_cases hqp : q = p
  · subst hqp
    have h0 : (sectionExtended d q m (selTau D.L q)).2 - m.2 * sectionScalar d q 1 (selTau D.L q) =
        0 := by
      rw [e3, s3, mul_one, sub_self]
    exact homomorphism_inertia_eq_zero htame D.F D.L q hodd (selTau_spec q hodd).1
      (selTau_spec q hodd).2 _ hlc hadd h0 g hg
  · show (sectionExtended d p m g).2 - m.2 * sectionScalar d p 1 g = 0
    rw [e4 q hq hqp g hg, s4 q hq hqp g hg]
    simp

end Sections

section Entries

theorem localCond_iff {Z : Finset (PrimeIdeal D.F)} {q q' : PrimeIdeal D.F}
    (hq : q = q' ∨ (q ∉ Z ∧ q' ∉ Z)) (v : Place D.F) :
    (IsOld (enlargedSet D) v ∨ (v = .inl q ∧ q ∈ Z)) ↔
      (IsOld (enlargedSet D) v ∨ (v = .inl q' ∧ q' ∈ Z)) := by
  rcases hq with rfl | ⟨h, h'⟩
  · rfl
  constructor
  · rintro (hv | ⟨-, hm⟩)
    · exact Or.inl hv
    · exact absurd hm h
  · rintro (hv | ⟨-, hm⟩)
    · exact Or.inl hv
    · exact absurd hm h'

theorem localValue_eq {d : LowDatum D} {U Ξ : Type} [AddCommGroup Ξ]
    (act : Gal(D.L/D.F) → Ξ →+ Ξ) (hone : ∀ x, act 1 x = x)
    (R : PrimeIdeal D.F → U → Gal(D.L/D.F) → Ξ)
    (hR : ∀ r, IsActivePrime d r → ∀ t, IsLocallyConstant (R r t) ∧
      (∀ g h, R r t (g * h) = R r t g + act g (R r t h)) ∧
      ∀ q : PrimeIdeal D.F, q ∉ enlargedSet D → q ≠ r →
        ∀ g ∈ (primeAbove D.L q).inertia Gal(D.L/D.F), R r t g = 0)
    {Z : Finset (PrimeIdeal D.F)} {p p' q q' : PrimeIdeal D.F}
    (hq : q = q' ∨ (q ∉ Z ∧ q' ∉ Z))
    (hp : p = p' ∨ (IsActivePrime d p ∧ IsActivePrime d p' ∧
      (q ∈ Z → q ∉ enlargedSet D ∧ q ≠ p ∧ q ≠ p')))
    (hcol : IsActivePrime d p → IsActivePrime d p' → ∀ v, IsOld (enlargedSet D) v → ∀ t,
      restrictionColour act v (R p t) = restrictionColour act v (R p' t))
    (hphi : q = q' → ∀ t, R p t (selPhi D.L q) = R p' t (selPhi D.L q))
    (v : Place D.F) (t : U) (g : decomposition D.L v)
    (hc : IsOld (enlargedSet D) v ∨ (v = .inl q ∧ q ∈ Z)) : R p t g.1 = R p' t g.1 := by
  rcases hp with rfl | ⟨ha, ha', hin⟩
  · rfl
  obtain ⟨h1, h2, h3⟩ := hR p ha t
  obtain ⟨h1', h2', h3'⟩ := hR p' ha' t
  rcases hc with hv | ⟨rfl, hqZ⟩
  · exact eq_of_restrictionColour h1 h2 h1' h2' (hcol ha ha' v hv t) g.1 g.2
  · have hqq : q = q' := hq.resolve_right fun h => h.1 hqZ
    obtain ⟨hqS, hqp, hqp'⟩ := hin hqZ
    exact cocycle_eq_on_decomposition act hone q (R p t) (R p' t) h1 h1' h2 h2'
      (h3 q hqS hqp) (h3' q hqS hqp') (hphi hqq t) g.1 g.2

theorem tableEntry_ext {fr : CubeFrame D} {e e' : TableEntry fr} (h1 : e.vector = e'.vector)
    (h2 : e.dual = e'.dual) (h3 : e.extended = e'.extended)
    (h4 : e.extendedDual = e'.extendedDual) (h5 : e.scalar = e'.scalar)
    (h6 : e.reference = e'.reference) (h7 : e.base = e'.base) (h8 : e.old = e'.old)
    (h9 : e.localVector = e'.localVector) (h10 : e.localDual = e'.localDual)
    (h11 : e.localExtended = e'.localExtended) (h12 : e.localExtendedDual = e'.localExtendedDual)
    (h13 : e.localScalar = e'.localScalar) (h14 : e.oldScalar = e'.oldScalar)
    (h15 : e.separatingVector = e'.separatingVector)
    (h16 : e.separatingScalar = e'.separatingScalar) : e = e' := by
  cases e
  cases e'
  dsimp only at *
  subst_vars
  rfl

theorem fixedPlaceTable_eq_of_colour (hsec : Local.SectionFamilies) (hbig : Arith.IsEnlargedAll)
    (htame : Local.TameGeneratorVanishing) (fr : CubeFrame D) {p p' q q' : PrimeIdeal D.F}
    (hcol : entryColour fr p q = entryColour fr p' q')
    (hq : q = q' ∨ (q ∉ fr.inactive ∧ q' ∉ fr.inactive))
    (hp : p = p' ∨ (IsActivePrime fr.d p ∧ IsActivePrime fr.d p' ∧
      (q ∈ fr.inactive → q ∉ enlargedSet D ∧ q ≠ p ∧ q ≠ p'))) :
    fr.fixedPlaceTable p q = fr.fixedPlaceTable p' q' := by
  simp only [entryColour, Prod.mk.injEq] at hcol
  obtain ⟨⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10⟩, c11, c12⟩ := hcol
  refine tableEntry_ext c1 c2 c3 c4 c5 c6 c7 ?_ ?_ ?_ ?_ ?_ ?_ ?_ c11 c12
  · funext z
    dsimp only [CubeFrame.fixedPlaceTable]
    exact ite_zero_eq Iff.rfl fun hz => congrFun c8 ⟨z, hz⟩
  · funext v s g
    dsimp only [CubeFrame.fixedPlaceTable]
    refine ite_zero_eq (localCond_iff hq v) fun hc => ?_
    exact localValue_eq (residueHom fr.d) (fun x => residueAction_fix (one_mem _) x)
      (fun r s => sectionV fr.d r s) (fun r hr s => ⟨(sectionV_facts hsec hbig hr s).1,
        (sectionV_facts hsec hbig hr s).2.1, (sectionV_facts hsec hbig hr s).2.2.2⟩) hq hp
      (fun _ _ v hv s => congrFun (congrArg Prod.fst (congrFun c9 ⟨v, hv⟩)) s)
      (fun hqq s => by subst hqq; exact congrArg Prod.fst (congrFun c1 s)) v s g hc
  · funext v l g
    dsimp only [CubeFrame.fixedPlaceTable]
    refine ite_zero_eq (localCond_iff hq v) fun hc => ?_
    exact localValue_eq (dualHom fr.d) (fun x => dualAction_fix (one_mem _) x)
      (fun r l => sectionDual fr.d r l) (fun r hr l => ⟨(sectionDual_facts hsec hbig hr l).1,
        (sectionDual_facts hsec hbig hr l).2.1, (sectionDual_facts hsec hbig hr l).2.2.2⟩) hq hp
      (fun _ _ v hv l => congrFun (congrArg (fun c => c.2.1) (congrFun c9 ⟨v, hv⟩)) l)
      (fun hqq l => by subst hqq; exact congrArg Prod.fst (congrFun c2 l)) v l g hc
  · funext v m g
    dsimp only [CubeFrame.fixedPlaceTable]
    refine ite_zero_eq (localCond_iff hq v) fun hc => ?_
    exact localValue_eq (extendedHom fr.d) (fun x => extendedAction_fix (one_mem _) x)
      (fun r m => sectionExtended fr.d r m) (fun r hr m =>
        ⟨(sectionExtended_facts hsec hbig hr m).1, (sectionExtended_facts hsec hbig hr m).2.1,
          (sectionExtended_facts hsec hbig hr m).2.2.2⟩) hq hp
      (fun _ _ v hv m => congrFun (congrArg (fun c => c.2.2.1) (congrFun c9 ⟨v, hv⟩)) m)
      (fun hqq m => by subst hqq; exact congrArg Prod.fst (congrFun c3 m)) v m g hc
  · funext v l g
    dsimp only [CubeFrame.fixedPlaceTable]
    refine ite_zero_eq (localCond_iff hq v) fun hc => ?_
    exact localValue_eq (extendedDualHom fr.d) (fun x => extendedDualAction_fix (one_mem _) x)
      (fun r l => sectionExtendedDual fr.d r l) (fun r hr l =>
        ⟨(sectionExtendedDual_facts hsec hbig hr l).1,
          (sectionExtendedDual_facts hsec hbig hr l).2.1,
          (sectionExtendedDual_facts hsec hbig hr l).2.2.2⟩) hq hp
      (fun _ _ v hv l => congrFun (congrArg (fun c => c.2.2.2.1) (congrFun c9 ⟨v, hv⟩)) l)
      (fun hqq l => by subst hqq; exact congrArg Prod.fst (congrFun c4 l)) v l g hc
  · funext v g
    dsimp only [CubeFrame.fixedPlaceTable]
    refine ite_zero_eq (localCond_iff hq v) fun hc => ?_
    exact localValue_eq (U := Unit) (D := D) trivialHom (fun _ => rfl)
      (fun r _ => sectionScalar fr.d r 1) (fun r hr _ =>
        ⟨(sectionScalar_facts hsec hbig hr).1, (sectionScalar_facts hsec hbig hr).2.1,
          (sectionScalar_facts hsec hbig hr).2.2.2⟩) hq hp
      (fun _ _ v hv _ => congrArg (fun c => c.2.2.2.2) (congrFun c9 ⟨v, hv⟩))
      (fun hqq _ => by subst hqq; exact congrArg Prod.fst c5) v () g hc
  · funext m
    rcases hp with rfl | ⟨ha, ha', -⟩
    · rfl
    exact eq_of_characterColour (oldScalar_unramified hsec hbig htame ha m)
      (oldScalar_unramified hsec hbig htame ha' m) (congrFun c10 m)

end Entries

section Counting

theorem ncard_image_le_of_colour {α β γ : Type} [Finite γ] (s : Set α) (f : α → β) (φ : α → γ)
    (h : ∀ a ∈ s, ∀ a' ∈ s, φ a = φ a' → f a = f a') : (f '' s).ncard ≤ Nat.card γ := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | ⟨a₀, -⟩
  · simp
  let g : β → γ := fun b => if hb : ∃ a ∈ s, f a = b then φ hb.choose else φ a₀
  calc (f '' s).ncard ≤ (Set.univ : Set γ).ncard := by
        refine Set.ncard_le_ncard_of_injOn g (fun _ _ => Set.mem_univ _) ?_ Set.finite_univ
        rintro _ ⟨a, ha, rfl⟩ _ ⟨a', ha', rfl⟩ e
        have hb : ∃ a'' ∈ s, f a'' = f a := ⟨a, ha, rfl⟩
        have hb' : ∃ a'' ∈ s, f a'' = f a' := ⟨a', ha', rfl⟩
        dsimp only [g] at e
        rw [dite_eq_left hb, dite_eq_left hb'] at e
        rw [← hb.choose_spec.2, ← hb'.choose_spec.2]
        exact h _ hb.choose_spec.1 _ hb'.choose_spec.1 e
    _ = Nat.card γ := Set.ncard_univ γ

theorem activePrime_of_candidate {fr : CubeFrame D} {e : GridRecord D fr.k} {p : PrimeIdeal D.F}
    (hs : fr.RecordSplits e) (hp : p ∈ candidates D fr.k fr.X e) : IsActivePrime fr.d p := by
  obtain ⟨m, hm, he⟩ := hs
  obtain ⟨hpS, -, -, hsplit⟩ := hp
  refine ⟨hpS, ?_⟩
  have h := (hsplit m).mpr he
  rw [hm] at h
  exact mem_fixingSubgroup_of_le (residualField_le_levelField fr.d (fr.k + 1))
    (h _ (selPhi_spec p).2)

theorem primeAt_not_mem_inactive {fr : CubeFrame D} {t : ActiveTuple fr.k D.F}
    (ht : fr.IsAdmissible t) (P : Fin fr.k ⊕ Bool) : fr.primeAt t (.inr P) ∉ fr.inactive := by
  intro h
  have e := ht.2.2.2.1 (show fr.primeAt t (.inl ⟨_, h⟩) = fr.primeAt t (.inr P) from rfl)
  cases e

theorem not_mem_enlargedSet_of_inactive {fr : CubeFrame D} {t : ActiveTuple fr.k D.F}
    (ht : fr.IsAdmissible t) {q : PrimeIdeal D.F} (hq : q ∈ fr.inactive) : q ∉ enlargedSet D := by
  have h : q ∈ oddSupport (enlargedSet D) fr.base := by
    rw [ht.2.2.2.2]
    exact hq
  exact h.1

theorem activePrime_of_admissible {fr : CubeFrame D} {t : ActiveTuple fr.k D.F}
    (had : fr.IsAdmissible t) (hpre : ∀ i, fr.RecordSplits (fr.prefixRecords i))
    (hA : fr.RecordSplits fr.recordA) (hB : fr.RecordSplits fr.recordB) (P : Fin fr.k ⊕ Bool) :
    IsActivePrime fr.d (fr.primeAt t (.inr P)) := by
  rcases P with i | (_ | _)
  · exact activePrime_of_candidate (hpre i) (had.1 i)
  · exact activePrime_of_candidate hA had.2.1
  · exact activePrime_of_candidate hB had.2.2.1

variable {d : LowDatum D} {k X : ℕ}

theorem admissible_of_goodTuple {x : FrameData D k} {t : ActiveTuple k D.F}
    (ht : t ∈ goodTuples d k X x) : (mkFrame d k X x).IsAdmissible t := by
  obtain ⟨p, -, hch⟩ := ht
  exact (chosenData_isChosen hch).1

theorem activePrime_of_goodTuple {x : FrameData D k} {t : ActiveTuple k D.F}
    (ht : t ∈ goodTuples d k X x) (P : Fin k ⊕ Bool) :
    IsActivePrime d ((mkFrame d k X x).primeAt t (.inr P)) := by
  obtain ⟨p, -, hch⟩ := ht
  have hc := chosenData_isChosen hch
  obtain ⟨hpre, hA, hB⟩ := records_split hc
  exact activePrime_of_admissible hc.1 hpre hA hB P

theorem card_tableSet_le (hsec : Local.SectionFamilies) (hbig : Arith.IsEnlargedAll)
    (htame : Local.TameGeneratorVanishing)
    (hfin : B0198.Arithmetic.Statements.FiniteDiscriminantSublevels.{0}) (R : ℕ)
    (x : FrameData D k) :
    (tableSet_finite d k X hfin R x).toFinset.card ≤
      ((Nat.card (CoreColour d) * Nat.card (SeparatingColour (mkFrame d k X x))) ^
        Nat.card (Position (mkFrame d k X x))) ^ Nat.card (Position (mkFrame d k X x)) := by
  have := finite_coreColour hbig htame d
  have : Finite (Residue D d.lattice 1) := residue_finite (lowLattice_isStable d)
  rw [← Set.ncard_eq_toFinset_card _ (tableSet_finite d k X hfin R x)]
  unfold tableSet
  calc _ ≤ Nat.card (Position (mkFrame d k X x) → Position (mkFrame d k X x) →
        CoreColour d × SeparatingColour (mkFrame d k X x)) := by
        refine ncard_image_le_of_colour _ _ (fun t P Q => entryColour (mkFrame d k X x)
          ((mkFrame d k X x).primeAt t P) ((mkFrame d k X x).primeAt t Q)) ?_
        intro t ht t' ht' e
        have hadm := admissible_of_goodTuple ht.1
        have hadm' := admissible_of_goodTuple ht'.1
        funext P Q
        refine fixedPlaceTable_eq_of_colour hsec hbig htame _ (congrFun (congrFun e P) Q) ?_ ?_
        · rcases Q with r | Q
          · exact Or.inl rfl
          · exact Or.inr ⟨primeAt_not_mem_inactive hadm Q, primeAt_not_mem_inactive hadm' Q⟩
        · rcases P with r | P
          · exact Or.inl rfl
          · refine Or.inr ⟨activePrime_of_goodTuple ht.1 P, activePrime_of_goodTuple ht'.1 P,
              fun hQ => ⟨not_mem_enlargedSet_of_inactive hadm hQ, fun h => ?_, fun h => ?_⟩⟩
            · exact primeAt_not_mem_inactive hadm P (by rw [← h]; exact hQ)
            · exact primeAt_not_mem_inactive hadm' P (by rw [← h]; exact hQ)
    _ = _ := by rw [Nat.card_fun, Nat.card_fun, Nat.card_prod]

theorem table_arith {T N₀ V σ z k H : ℕ} {c₀ b : ℝ} (hb : 0 ≤ b)
    (hT : T ≤ ((N₀ * ((V ^ σ) ^ V * 2 ^ σ)) ^ (z + (k + 2))) ^ (z + (k + 2)))
    (hσ : σ ≤ (V + 1) * z + H) (hz : (z : ℝ) ≤ c₀ * (1 + b)) :
    (T : ℝ) ≤ Real.exp (Real.log (((N₀ + 1) * ((V + 1) ^ V * 2) : ℕ) : ℝ) *
      ((1 + H : ℝ) + (V + 1) * c₀) * (c₀ + k + 2) ^ 2 * (1 + b) ^ 3) := by
  set B : ℕ := (N₀ + 1) * ((V + 1) ^ V * 2) with hB
  set n := z + (k + 2) with hn
  have hW1 : 1 ≤ (V + 1) ^ V * 2 := by
    have := Nat.one_le_pow V (V + 1) (Nat.succ_pos V)
    omega
  have hB1 : 1 ≤ B := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hM : N₀ * ((V ^ σ) ^ V * 2 ^ σ) ≤ B ^ (1 + σ) := by
    have e1 : (V ^ σ) ^ V * 2 ^ σ ≤ ((V + 1) ^ V * 2) ^ σ := by
      rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm σ V]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_succ V) _)
    calc N₀ * ((V ^ σ) ^ V * 2 ^ σ) ≤ (N₀ + 1) * ((V + 1) ^ V * 2) ^ σ :=
          Nat.mul_le_mul (Nat.le_succ N₀) e1
      _ ≤ B * B ^ σ := Nat.mul_le_mul (Nat.le_mul_of_pos_right _ (by omega))
          (Nat.pow_le_pow_left (Nat.le_mul_of_pos_left _ (Nat.succ_pos N₀)) σ)
      _ = B ^ (1 + σ) := by rw [pow_add, pow_one]
  have hnat : T ≤ B ^ ((1 + σ) * n * n) := by
    calc T ≤ _ := hT
      _ ≤ ((B ^ (1 + σ)) ^ n) ^ n := Nat.pow_le_pow_left (Nat.pow_le_pow_left hM n) n
      _ = B ^ ((1 + σ) * n * n) := by rw [← pow_mul, ← pow_mul, mul_assoc]
  have hBpos : (0 : ℝ) < B := Nat.cast_pos.mpr (by omega)
  have hlogB : 0 ≤ Real.log B := Real.log_nonneg (by exact_mod_cast hB1)
  have hu : 1 ≤ 1 + b := by linarith
  have h1σ : 1 + (σ : ℝ) ≤ ((1 + H : ℝ) + (V + 1) * c₀) * (1 + b) := by
    have hσR : (σ : ℝ) ≤ ((V : ℝ) + 1) * z + H := by exact_mod_cast hσ
    have e1 : ((V : ℝ) + 1) * z ≤ ((V : ℝ) + 1) * (c₀ * (1 + b)) :=
      mul_le_mul_of_nonneg_left hz (by positivity)
    have e2 : 1 + (H : ℝ) ≤ (1 + H) * (1 + b) := le_mul_of_one_le_right (by positivity) hu
    nlinarith
  have hnle : (n : ℝ) ≤ (c₀ + k + 2) * (1 + b) := by
    rw [hn]
    push_cast
    have e3 : (k : ℝ) + 2 ≤ (k + 2) * (1 + b) := le_mul_of_one_le_right (by positivity) hu
    nlinarith
  have hprod : (1 + (σ : ℝ)) * n * n ≤ (((1 + H : ℝ) + (V + 1) * c₀) * (1 + b)) *
      ((c₀ + k + 2) * (1 + b)) * ((c₀ + k + 2) * (1 + b)) := by
    have h0n : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    have h0s : (0 : ℝ) ≤ 1 + (σ : ℝ) := by positivity
    have hA1 := le_trans h0s h1σ
    have hA2 := le_trans h0n hnle
    exact mul_le_mul (mul_le_mul h1σ hnle h0n hA1) hnle h0n (mul_nonneg hA1 hA2)
  calc (T : ℝ) ≤ ((B ^ ((1 + σ) * n * n) : ℕ) : ℝ) := by exact_mod_cast hnat
    _ = Real.exp ((((1 + σ) * n * n : ℕ) : ℝ) * Real.log B) := by
        rw [Real.exp_nat_mul, Real.exp_log hBpos, Nat.cast_pow]
    _ ≤ _ := by
        refine Real.exp_le_exp.mpr ?_
        have := mul_le_mul_of_nonneg_left hprod hlogB
        push_cast
        calc (1 + (σ : ℝ)) * n * n * Real.log B = Real.log B * ((1 + σ) * n * n) := by ring
          _ ≤ _ := this
          _ = _ := by ring

theorem card_tableSet_bound (hfin : B0198.Arithmetic.Statements.FiniteDiscriminantSublevels.{0})
    (hbig : Arith.IsEnlargedAll) (hsec : Local.SectionFamilies)
    (htame : Local.TameGeneratorVanishing) (hsup : Arith.SupportMoments) (d : LowDatum D)
    (R k : ℕ) (hk : 7 ≤ k) :
    ∃ C : ℝ, ∀ᶠ X : ℕ in atTop, ∀ x ∈ frameSet d k X,
      ((tableSet_finite d k X hfin R x).toFinset.card : ℝ) ≤ Real.exp (C * (1 + bOf X) ^ 3) := by
  obtain ⟨hC₀, -⟩ := regConstK'_pos (D := D) hsup hbig (k := k) (by omega)
  refine ⟨Real.log (((Nat.card (CoreColour d) + 1) * ((Nat.card (Residue D d.lattice 1) + 1) ^
      Nat.card (Residue D d.lattice 1) * 2) : ℕ) : ℝ) *
    ((1 + (Nat.card (tameCocycles d ∅) *
      Nat.card (B0198.RamifiedCharacters.powerClasses D.F 2 (enlargedSet D)) : ℕ) : ℝ) +
      (Nat.card (Residue D d.lattice 1) + 1 : ℝ) * (regConstK' D k).1) *
    ((regConstK' D k).1 + k + 2) ^ 2, ?_⟩
  filter_upwards [tendsto_loglog_atTop.eventually_ge_atTop 0] with X hb0 x hx
  have hb : 0 ≤ bOf X := hb0
  have hina : ((mkFrame d k X x).inactive.card : ℝ) ≤ (regConstK' D k).1 * (1 + bOf X) := by
    obtain ⟨a, ha, hsub⟩ := inactive_card_le hbig hsec hx
    have h1 : ((oddSupport (enlargedSet D) a).ncard : ℝ) ≤ (regConstK' D k).1 * bOf X :=
      ha.2.1.1
    have h2 : ((mkFrame d k X x).inactive.card : ℝ) ≤ (oddSupport (enlargedSet D) a).ncard := by
      rw [← Set.ncard_coe_finset]
      exact_mod_cast Set.ncard_le_ncard hsub (B0198.Moment.Cube.oddSupport_finite _ a)
    nlinarith
  have : Finite (Residue D d.lattice 1) := residue_finite (lowLattice_isStable d)
  have hsize : Nat.card ↥(separatingSet d ((mkFrame d k X x).inactive : Set (PrimeIdeal D.F))) =
      (separatingSet d ((mkFrame d k X x).inactive : Set (PrimeIdeal D.F))).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]
  have hsep : Nat.card (SeparatingColour (mkFrame d k X x)) =
      (Nat.card (Residue D d.lattice 1) ^
        (separatingSet d ((mkFrame d k X x).inactive : Set (PrimeIdeal D.F))).card) ^
          Nat.card (Residue D d.lattice 1) *
        2 ^ (separatingSet d ((mkFrame d k X x).inactive : Set (PrimeIdeal D.F))).card := by
    rw [Nat.card_prod, Nat.card_fun, Nat.card_fun, Nat.card_fun, Nat.card_zmod, hsize]
  have hpos : Nat.card (Position (mkFrame d k X x)) =
      (mkFrame d k X x).inactive.card + (k + 2) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_sum, Fintype.card_coe,
      Fintype.card_fin, Fintype.card_bool]
  have hT := card_tableSet_le (d := d) (X := X) hsec hbig htame hfin R x
  rw [hsep, hpos] at hT
  exact table_arith hb hT (card_separatingSet_le hbig htame d _) hina

end Counting

end B0198.Moment.Means
