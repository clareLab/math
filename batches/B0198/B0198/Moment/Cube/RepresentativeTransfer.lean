module

public import B0198.Moment.Cube.SplitLocal
public import B0198.Moment.Cube.FixedPlaceTable
public import B0198.RamifiedCharacters.Arithmetic.DecompositionImage

@[expose] public section

noncomputable section

namespace B0198.Moment.Cube

open B0198.Arithmetic B0198.Twists B0198.Moment NumberField

theorem nsmul_eq_ite {M : Type} [AddCommGroup M] (h2 : ∀ x : M, x + x = 0) (x : M) (n : ℕ) :
    n • x = if n • (1 : ZMod 2) = 0 then 0 else x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [succ_nsmul, succ_nsmul, ih]
    rcases (by decide : ∀ c : ZMod 2, c = 0 ∨ c = 1) (n • (1 : ZMod 2)) with h | h <;> rw [h]
    · simp
    · rw [show (1 : ZMod 2) + 1 = 0 from rfl]
      simp [h2]

variable {D : Datum}

theorem levelKernel_of_split {d : LowDatum D} {j : ℕ} {p : PrimeIdeal D.F}
    (h : IsSplitIn (levelField d j) p) {g : Gal(D.L/D.F)} (hg : g ∈ decomposition D.L (.inl p)) :
    ∀ y ∈ Lat D d.lattice, D.ρ g y - y ∈ scaled D d.lattice (j + 5) := by
  have hK : g ∈ levelKernel (lowLattice_stable d) (j + 5) := by
    refine fixingSubgroup_fixedField_le (isClosed_levelKernel (lowLattice_isStable d) _) ?_
      (h g hg)
    intro g' hg'
    exact hg'.2.1
  exact hK

theorem residueAction_eq_of_split {d : LowDatum D} {j : ℕ} {p : PrimeIdeal D.F}
    (h : IsSplitIn (levelField d j) p) {g : Gal(D.L/D.F)} (hg : g ∈ decomposition D.L (.inl p))
    (x : Residue D d.lattice 1) : residueAction D d.lattice 1 g x = x :=
  (mem_residueKernel_iff (lowLattice_stable d) g).mp
    (fun y hy => scaled_antitone (by omega) (levelKernel_of_split h hg y hy)) x

theorem crossed_fixed_residue (hS : IsEnlargedSet D (enlargedSet D)) (d : LowDatum D)
    {q : PrimeIdeal D.F} (hq : q ∉ enlargedSet D) (z : Gal(D.L/D.F) → Residue D d.lattice 1)
    (hz : IsLocallyConstant z)
    (hc : ∀ g h, z (g * h) = z g + residueAction D d.lattice 1 g (z h)) :
    residueAction D d.lattice 1 (selPhi D.L q) (z (selTau D.L q)) = z (selTau D.L q) := by
  have hT := lowLattice_isStable d
  have : Finite (Residue D d.lattice 1) := residue_finite hT
  have hqS : q ∉ D.S := fun h => hq (hS.1 h)
  refine crossed_fixed (M := Residue D d.lattice 1) q (odd_of_not_mem_enlargedSet hS hq)
    residue_add_self
    (residueAction D d.lattice 1) (residueAction_one hT.2 1) (residueAction_mul hT.2 1)
    (fun g => map_zero (residueHom hT.2 1 g)) (fun g hg x => ?_) z hz hc
  obtain ⟨hP, hl⟩ := B0198.RamifiedCharacters.primeAbove_spec (L := D.L) q
  refine (mem_residueKernel_iff hT.2 g).mp (fun y _ => ?_) x
  rw [D.unram q hqS _ hP hl g hg, one_apply_eq_self, sub_self]
  exact zero_mem _

theorem sectionV_spec (hS : IsEnlargedSet D (enlargedSet D)) (d : LowDatum D)
    (hsec : IsSectionData d (sectionData d)) {p : PrimeIdeal D.F} (hp : p ∉ enlargedSet D)
    {s : Residue D d.lattice 1} (hs : residueAction D d.lattice 1 (selPhi D.L p) s = s) :
    IsLocallyConstant (sectionV d p s) ∧
      (∀ g h, sectionV d p s (g * h) = sectionV d p s g +
        residueAction D d.lattice 1 g (sectionV d p s h)) ∧
      sectionV d p s (selTau D.L p) = s ∧
      ∀ q : PrimeIdeal D.F, q ∉ enlargedSet D → q ≠ p →
        ∀ g ∈ (primeAbove D.L q).inertia Gal(D.L/D.F), sectionV d p s g = 0 :=
  hsec.1 p (odd_of_not_mem_enlargedSet hS hp) hp s hs

theorem crossed_of_representative {d : LowDatum D} {a : SquareClass D.F}
    {z : Gal(D.L/D.F) → Residue D d.lattice 1} (hz : z ∈ representatives d 1 a) :
    ∀ g h, z (g * h) = z g + residueAction D d.lattice 1 g (z h) := fun g h => by
  rw [hz.2.1, twistedAction_one]

namespace CubeFrame

variable (fr : CubeFrame D)

def oldPart (t : ActiveTuple fr.k D.F) (z : Gal(D.L/D.F) → Residue D fr.d.lattice 1) :
    Gal(D.L/D.F) → Residue D fr.d.lattice 1 :=
  fun g => z g - ∑ Q, sectionV fr.d (fr.primeAt t Q) (z (selTau D.L (fr.primeAt t Q))) g

def transferOne (t t' : ActiveTuple fr.k D.F) (z : Gal(D.L/D.F) → Residue D fr.d.lattice 1) :
    Gal(D.L/D.F) → Residue D fr.d.lattice 1 :=
  fun g => fr.oldPart t z g +
    ∑ Q, sectionV fr.d (fr.primeAt t' Q) (z (selTau D.L (fr.primeAt t Q))) g

variable {fr}

theorem split_of_records (hrec : (∀ i, fr.RecordSplits (fr.prefixRecords i)) ∧
      fr.RecordSplits fr.recordA ∧ fr.RecordSplits fr.recordB)
    {t : ActiveTuple fr.k D.F} (ht : fr.IsAdmissible t) :
    ∀ r : Fin fr.k ⊕ Bool, IsSplitIn (levelField fr.d (fr.k + 1)) (fr.primeAt t (.inr r))
  | .inl i => (fr.recordSplits_iff (ht.1 i)).mp (hrec.1 i)
  | .inr false => (fr.recordSplits_iff ht.2.1).mp hrec.2.1
  | .inr true => (fr.recordSplits_iff ht.2.2.1).mp hrec.2.2

theorem sectionV_eq_of_fixedTable {t t' : ActiveTuple fr.k D.F}
    (htab : ∀ P Q, fr.fixedPlaceTable (fr.primeAt t P) (fr.primeAt t Q) =
      fr.fixedPlaceTable (fr.primeAt t' P) (fr.primeAt t' Q))
    (P : Position fr) {v : Place D.F}
    (hv : IsOld (enlargedSet D) v ∨ ∃ p ∈ fr.inactive, v = .inl p)
    (s : Residue D fr.d.lattice 1) (g : decomposition D.L v) :
    sectionV fr.d (fr.primeAt t P) s g.1 = sectionV fr.d (fr.primeAt t' P) s g.1 := by
  rcases hv with ho | ⟨p, hp, rfl⟩
  · have h := congrFun (congrFun (congrFun
      (congrArg TableEntry.localVector (htab P (.inr (.inr false)))) v) s) g
    simp only [CubeFrame.fixedPlaceTable, ho, true_or, ↓reduceIte] at h
    exact h
  · have hv : IsOld (enlargedSet D) (.inl p) ∨ ((.inl p : Place D.F) =
        .inl (fr.primeAt t (.inl ⟨p, hp⟩)) ∧ fr.primeAt t (.inl ⟨p, hp⟩) ∈ fr.inactive) :=
      Or.inr ⟨rfl, hp⟩
    have hv' : IsOld (enlargedSet D) (.inl p) ∨ ((.inl p : Place D.F) =
        .inl (fr.primeAt t' (.inl ⟨p, hp⟩)) ∧ fr.primeAt t' (.inl ⟨p, hp⟩) ∈ fr.inactive) :=
      Or.inr ⟨rfl, hp⟩
    have h := congrFun (congrFun (congrFun
      (congrArg TableEntry.localVector (htab P (.inl ⟨p, hp⟩))) (.inl p)) s) g
    simp only [CubeFrame.fixedPlaceTable, hv, hv', ↓reduceIte] at h
    exact h

theorem positionValue_fixed (hS : IsEnlargedSet D (enlargedSet D)) {t : ActiveTuple fr.k D.F}
    (ht : fr.IsAdmissible t) {z : Gal(D.L/D.F) → Residue D fr.d.lattice 1}
    (hz : z ∈ representatives fr.d 1 (fr.twistAt t)) (Q : Position fr) :
    residueAction D fr.d.lattice 1 (selPhi D.L (fr.primeAt t Q))
      (z (selTau D.L (fr.primeAt t Q))) = z (selTau D.L (fr.primeAt t Q)) :=
  crossed_fixed_residue hS fr.d (fr.primeAt_not_mem ht Q) z hz.1 (crossed_of_representative hz)

theorem positionValue_fixed' (hS : IsEnlargedSet D (enlargedSet D))
    {t t' : ActiveTuple fr.k D.F} (ht : fr.IsAdmissible t)
    (hsplit' : ∀ r, IsSplitIn (levelField fr.d (fr.k + 1)) (fr.primeAt t' (.inr r)))
    {z : Gal(D.L/D.F) → Residue D fr.d.lattice 1}
    (hz : z ∈ representatives fr.d 1 (fr.twistAt t)) (Q : Position fr) :
    residueAction D fr.d.lattice 1 (selPhi D.L (fr.primeAt t' Q))
      (z (selTau D.L (fr.primeAt t Q))) = z (selTau D.L (fr.primeAt t Q)) := by
  rcases Q with p | r
  · exact fr.positionValue_fixed hS ht hz (.inl p)
  · exact residueAction_eq_of_split (hsplit' r) (selPhi_spec (L := D.L) _).2 _

theorem oldPart_spec (hS : IsEnlargedSet D (enlargedSet D))
    (hsec : IsSectionData fr.d (sectionData fr.d)) {t : ActiveTuple fr.k D.F}
    (ht : fr.IsAdmissible t) {z : Gal(D.L/D.F) → Residue D fr.d.lattice 1}
    (hz : z ∈ representatives fr.d 1 (fr.twistAt t)) :
    IsLocallyConstant (fr.oldPart t z) ∧ ∀ g h, fr.oldPart t z (g * h) =
      fr.oldPart t z g + residueAction D fr.d.lattice 1 g (fr.oldPart t z h) := by
  have hT := lowLattice_stable fr.d
  have spec := fun Q => sectionV_spec hS fr.d hsec (fr.primeAt_not_mem ht Q)
    (fr.positionValue_fixed hS ht hz Q)
  refine ⟨hz.1.sub (isLocallyConstant_finset_sum _ _ fun Q _ => (spec Q).1), fun g h => ?_⟩
  have e : ∀ x, residueAction D fr.d.lattice 1 g x = residueHom hT 1 g x := fun x => rfl
  simp only [CubeFrame.oldPart]
  rw [crossed_of_representative hz g h, Finset.sum_congr rfl fun Q _ => (spec Q).2.1 g h,
    Finset.sum_add_distrib]
  simp only [e, map_sub, map_sum]
  abel

theorem oldPart_inertia (hS : IsEnlargedSet D (enlargedSet D))
    (hsec : IsSectionData fr.d (sectionData fr.d)) {t : ActiveTuple fr.k D.F}
    (ht : fr.IsAdmissible t) {z : Gal(D.L/D.F) → Residue D fr.d.lattice 1}
    (hz : z ∈ representatives fr.d 1 (fr.twistAt t)) {q : PrimeIdeal D.F}
    (hq : q ∉ enlargedSet D) {g : Gal(D.L/D.F)}
    (hg : g ∈ (primeAbove D.L q).inertia Gal(D.L/D.F)) : fr.oldPart t z g = 0 := by
  have hT := lowLattice_isStable fr.d
  have spec := fun Q => sectionV_spec hS fr.d hsec (fr.primeAt_not_mem ht Q)
    (fr.positionValue_fixed hS ht hz Q)
  have hqS : q ∉ D.S := fun h => hq (hS.1 h)
  have hodd := odd_of_not_mem_enlargedSet hS hq
  by_cases hex : ∃ P, fr.primeAt t P = q
  · obtain ⟨P, rfl⟩ := hex
    have : Finite (Residue D fr.d.lattice 1) := residue_finite hT
    obtain ⟨hP, hl⟩ := B0198.RamifiedCharacters.primeAbove_spec (L := D.L) (fr.primeAt t P)
    have htriv : ∀ g ∈ (primeAbove D.L (fr.primeAt t P)).inertia Gal(D.L/D.F),
        ∀ x, residueAction D fr.d.lattice 1 g x = x := fun g hg x =>
      (mem_residueKernel_iff hT.2 g).mp (fun y _ => by
        rw [D.unram _ hqS _ hP hl g hg, one_apply_eq_self, sub_self]
        exact zero_mem _) x
    have hin := (selTau_spec (L := D.L) _ hodd).1
    refine eq_zero_on_inertia (M := Residue D fr.d.lattice 1) _ hodd residue_add_self _
      (fr.oldPart_spec hS hsec ht hz).1
      (fun g h hg _ => by rw [(fr.oldPart_spec hS hsec ht hz).2, htriv g hg]) ?_ hg
    simp only [CubeFrame.oldPart]
    rw [Finset.sum_eq_single P (fun Q _ hQ => (spec Q).2.2.2 _ hq
      (fun e => hQ (ht.2.2.2.1 e).symm) _ hin) (fun h => absurd (Finset.mem_univ P) h),
      (spec P).2.2.1, sub_self]
  · simp only [not_exists] at hex
    have hχ : quadraticCharacter D.L (fr.twistAt t) g = 1 :=
      fr.quadraticCharacter_twistAt_inertia hS hsec t ht q hq (fun h => hex (.inl ⟨q, h⟩) rfl)
        (fun i h => hex (.inr (.inl i)) h.symm) (fun h => hex (.inr (.inr false)) h.symm)
        (fun h => hex (.inr (.inr true)) h.symm) hg
    simp only [CubeFrame.oldPart]
    rw [representative_inertia_eq_zero fr.d 1 _ hz q hqS hg hχ,
      Finset.sum_eq_zero fun Q _ => (spec Q).2.2.2 q hq (fun h => hex Q h.symm) g hg, sub_self]

theorem isOldCocycle_oldPart (hS : IsEnlargedSet D (enlargedSet D))
    (hsec : IsSectionData fr.d (sectionData fr.d)) {t : ActiveTuple fr.k D.F}
    (ht : fr.IsAdmissible t) {z : Gal(D.L/D.F) → Residue D fr.d.lattice 1}
    (hz : z ∈ representatives fr.d 1 (fr.twistAt t)) :
    IsOldCocycle fr.d (fun g => (fr.oldPart t z g, (0 : ZMod 2))) := by
  obtain ⟨hlc, hc⟩ := fr.oldPart_spec hS hsec ht hz
  refine ⟨hlc.comp fun x => (x, (0 : ZMod 2)), fun g h => ?_, fun q hq g hg => ?_⟩
  · refine Prod.ext ?_ ?_ <;> simp [extendedAction, hc g h]
  · show (fr.oldPart t z g, (0 : ZMod 2)) = 0
    rw [fr.oldPart_inertia hS hsec ht hz hq hg]
    rfl

theorem transferOne_tau (hS : IsEnlargedSet D (enlargedSet D))
    (hsec : IsSectionData fr.d (sectionData fr.d)) {t t' : ActiveTuple fr.k D.F}
    (ht : fr.IsAdmissible t) (ht' : fr.IsAdmissible t')
    (hsplit' : ∀ r, IsSplitIn (levelField fr.d (fr.k + 1)) (fr.primeAt t' (.inr r)))
    {z : Gal(D.L/D.F) → Residue D fr.d.lattice 1}
    (hz : z ∈ representatives fr.d 1 (fr.twistAt t)) (P : Position fr) :
    fr.transferOne t t' z (selTau D.L (fr.primeAt t' P)) = z (selTau D.L (fr.primeAt t P)) := by
  have hq := fr.primeAt_not_mem ht' P
  have hin := (selTau_spec (L := D.L) _ (odd_of_not_mem_enlargedSet hS hq)).1
  have spec' := fun Q => sectionV_spec hS fr.d hsec (fr.primeAt_not_mem ht' Q)
    (fr.positionValue_fixed' hS ht hsplit' hz Q)
  simp only [CubeFrame.transferOne]
  rw [fr.oldPart_inertia hS hsec ht hz hq hin, zero_add, Finset.sum_eq_single P
    (fun Q _ hQ => (spec' Q).2.2.2 _ hq (fun e => hQ (ht'.2.2.2.1 e).symm) _ hin)
    (fun h => absurd (Finset.mem_univ P) h), (spec' P).2.2.1]

theorem transferOne_phi (hS : IsEnlargedSet D (enlargedSet D))
    (hsec : IsSectionData fr.d (sectionData fr.d)) {t t' : ActiveTuple fr.k D.F}
    (ht : fr.IsAdmissible t)
    (htab : ∀ P Q, fr.fixedPlaceTable (fr.primeAt t P) (fr.primeAt t Q) =
      fr.fixedPlaceTable (fr.primeAt t' P) (fr.primeAt t' Q))
    {z : Gal(D.L/D.F) → Residue D fr.d.lattice 1}
    (hz : z ∈ representatives fr.d 1 (fr.twistAt t)) (P : Position fr) :
    fr.transferOne t t' z (selPhi D.L (fr.primeAt t' P)) = z (selPhi D.L (fr.primeAt t P)) := by
  have hold := congrFun (congrArg TableEntry.old (htab P P))
    (fun g => (fr.oldPart t z g, (0 : ZMod 2)))
  simp only [CubeFrame.fixedPlaceTable, fr.isOldCocycle_oldPart hS hsec ht hz,
    ↓reduceIte] at hold
  have h1 : fr.oldPart t z (selPhi D.L (fr.primeAt t' P)) =
      fr.oldPart t z (selPhi D.L (fr.primeAt t P)) := (congrArg Prod.fst hold).symm
  have hvec : ∀ Q s, sectionV fr.d (fr.primeAt t' Q) s (selPhi D.L (fr.primeAt t' P)) =
      sectionV fr.d (fr.primeAt t Q) s (selPhi D.L (fr.primeAt t P)) := fun Q s => by
    have h := congrArg Prod.fst (congrFun (congrArg TableEntry.vector (htab Q P)) s)
    simp only [CubeFrame.fixedPlaceTable] at h
    exact h.symm
  simp only [CubeFrame.transferOne]
  rw [h1, Finset.sum_congr rfl fun Q _ => hvec Q _]
  simp only [CubeFrame.oldPart, sub_add_cancel]

theorem transferOne_transferOne (hS : IsEnlargedSet D (enlargedSet D))
    (hsec : IsSectionData fr.d (sectionData fr.d)) {t t' : ActiveTuple fr.k D.F}
    (ht : fr.IsAdmissible t) (ht' : fr.IsAdmissible t')
    (hsplit' : ∀ r, IsSplitIn (levelField fr.d (fr.k + 1)) (fr.primeAt t' (.inr r)))
    {z : Gal(D.L/D.F) → Residue D fr.d.lattice 1}
    (hz : z ∈ representatives fr.d 1 (fr.twistAt t)) :
    fr.transferOne t' t (fr.transferOne t t' z) = z := by
  funext g
  have hv := fun Q => fr.transferOne_tau hS hsec ht ht' hsplit' hz Q
  have e1 : fr.transferOne t' t (fr.transferOne t t' z) g = fr.transferOne t t' z g -
      ∑ Q, sectionV fr.d (fr.primeAt t' Q) (z (selTau D.L (fr.primeAt t Q))) g +
      ∑ Q, sectionV fr.d (fr.primeAt t Q) (z (selTau D.L (fr.primeAt t Q))) g := by
    show fr.transferOne t t' z g - ∑ Q, sectionV fr.d (fr.primeAt t' Q)
        (fr.transferOne t t' z (selTau D.L (fr.primeAt t' Q))) g +
      ∑ Q, sectionV fr.d (fr.primeAt t Q)
        (fr.transferOne t t' z (selTau D.L (fr.primeAt t' Q))) g = _
    simp only [hv]
  rw [e1]
  simp only [CubeFrame.transferOne, CubeFrame.oldPart]
  abel

theorem quadraticBit_phi_eq (hS : IsEnlargedSet D (enlargedSet D))
    (hsec : IsSectionData fr.d (sectionData fr.d)) {t t' : ActiveTuple fr.k D.F}
    (ht : fr.IsAdmissible t) (ht' : fr.IsAdmissible t')
    (htab : ∀ P Q, fr.fixedPlaceTable (fr.primeAt t P) (fr.primeAt t Q) =
      fr.fixedPlaceTable (fr.primeAt t' P) (fr.primeAt t' Q)) (P : Position fr) :
    quadraticBit D.L (fr.twistAt t) (selPhi D.L (fr.primeAt t P)) =
      quadraticBit D.L (fr.twistAt t') (selPhi D.L (fr.primeAt t' P)) := by
  have hb := congrArg Prod.fst (congrArg TableEntry.base (htab P P))
  have hs : ∀ Q, sectionScalar fr.d (fr.primeAt t Q) 1 (selPhi D.L (fr.primeAt t P)) =
      sectionScalar fr.d (fr.primeAt t' Q) 1 (selPhi D.L (fr.primeAt t' P)) := fun Q => by
    have h := congrArg Prod.fst (congrArg TableEntry.scalar (htab Q P))
    simp only [CubeFrame.fixedPlaceTable] at h
    exact h
  simp only [CubeFrame.fixedPlaceTable] at hb
  have hi : ∀ i, sectionScalar fr.d (t.1 i) 1 (selPhi D.L (fr.primeAt t P)) =
      sectionScalar fr.d (t'.1 i) 1 (selPhi D.L (fr.primeAt t' P)) := fun i => hs (.inr (.inl i))
  have hA : sectionScalar fr.d t.2.1 1 (selPhi D.L (fr.primeAt t P)) =
      sectionScalar fr.d t'.2.1 1 (selPhi D.L (fr.primeAt t' P)) := hs (.inr (.inr false))
  have hB : sectionScalar fr.d t.2.2 1 (selPhi D.L (fr.primeAt t P)) =
      sectionScalar fr.d t'.2.2 1 (selPhi D.L (fr.primeAt t' P)) := hs (.inr (.inr true))
  rw [fr.twistAt_spec hS hsec t ht, fr.twistAt_spec hS hsec t' ht', hb,
    Finset.sum_congr rfl fun i _ => hi i, hA, hB]

theorem transferOne_decomposition (hS : IsEnlargedSet D (enlargedSet D))
    (hsec : IsSectionData fr.d (sectionData fr.d)) {t t' : ActiveTuple fr.k D.F}
    (ht : fr.IsAdmissible t) (ht' : fr.IsAdmissible t')
    (htab : ∀ P Q, fr.fixedPlaceTable (fr.primeAt t P) (fr.primeAt t Q) =
      fr.fixedPlaceTable (fr.primeAt t' P) (fr.primeAt t' Q))
    (hsplit' : ∀ r, IsSplitIn (levelField fr.d (fr.k + 1)) (fr.primeAt t' (.inr r)))
    {z : Gal(D.L/D.F) → Residue D fr.d.lattice 1}
    (hz : z ∈ representatives fr.d 1 (fr.twistAt t)) (P : Position fr)
    (hPs : IsSplitIn (levelField fr.d (fr.k + 1)) (fr.primeAt t P))
    (hPs' : IsSplitIn (levelField fr.d (fr.k + 1)) (fr.primeAt t' P))
    (g : decomposition D.L (.inl (fr.primeAt t' P))) :
    fr.transferOne t t' z g.1 = if quadraticCharacter D.L (fr.twistAt t') g.1 = 1 then 0
      else z (selTau D.L (fr.primeAt t P)) := by
  have hT := lowLattice_isStable fr.d
  have hq := fr.primeAt_not_mem ht' P
  have hodd := odd_of_not_mem_enlargedSet hS hq
  obtain ⟨hP, hl⟩ := B0198.RamifiedCharacters.primeAbove_spec (L := D.L) (fr.primeAt t' P)
  obtain ⟨hτi, hτm⟩ := selTau_spec (L := D.L) _ hodd
  obtain ⟨hφF, hφd⟩ := selPhi_spec (L := D.L) (fr.primeAt t' P)
  have hτd : selTau D.L (fr.primeAt t' P) ∈ decomposition D.L (.inl (fr.primeAt t' P)) :=
    Ideal.inertia_le_stabilizer _ hτi
  obtain ⟨hlc0, hc0⟩ := fr.oldPart_spec hS hsec ht hz
  have spec' := fun Q => sectionV_spec hS fr.d hsec (fr.primeAt_not_mem ht' Q)
    (fr.positionValue_fixed' hS ht hsplit' hz Q)
  have hlc : IsLocallyConstant (fr.transferOne t t' z) :=
    hlc0.add (isLocallyConstant_finset_sum _ _ fun Q _ => (spec' Q).1)
  have hc : ∀ g h, fr.transferOne t t' z (g * h) =
      fr.transferOne t t' z g + residueAction D fr.d.lattice 1 g (fr.transferOne t t' z h) := by
    intro g h
    have e : ∀ x, residueAction D fr.d.lattice 1 g x = residueHom hT.2 1 g x := fun x => rfl
    simp only [CubeFrame.transferOne]
    rw [hc0 g h, Finset.sum_congr rfl fun Q _ => (spec' Q).2.1 g h, Finset.sum_add_distrib]
    simp only [e, map_add, map_sum]
    abel
  have hadd : ∀ x y : decomposition D.L (.inl (fr.primeAt t' P)),
      fr.transferOne t t' z (x.1 * y.1) =
        fr.transferOne t t' z x.1 + fr.transferOne t t' z y.1 := fun x y => by
    rw [hc, residueAction_eq_of_split hPs' x.2]
  have h1 : fr.transferOne t t' z 1 = 0 := by
    have e := hadd 1 1
    simp only [OneMemClass.coe_one, one_mul] at e
    exact add_eq_left.mp e.symm
  let ψ : decomposition D.L (.inl (fr.primeAt t' P)) →*
      Multiplicative (Residue D fr.d.lattice 1 × ZMod 2) :=
    { toFun := fun x => Multiplicative.ofAdd
        (fr.transferOne t t' z x.1, quadraticBit D.L (fr.twistAt t') x.1)
      map_one' := by
        show Multiplicative.ofAdd
          (fr.transferOne t t' z 1, quadraticBit D.L (fr.twistAt t') 1) = 1
        rw [h1, show quadraticBit D.L (fr.twistAt t') 1 = 0 by
          rw [quadraticBit_eq_zero_iff, map_one]]
        rfl
      map_mul' := fun x y => by
        show Multiplicative.ofAdd (fr.transferOne t t' z (x.1 * y.1),
          quadraticBit D.L (fr.twistAt t') (x.1 * y.1)) = _
        rw [hadd, quadraticBit_mul]
        rfl }
  have hψlc : IsLocallyConstant ψ :=
    (hlc.comp₂ (isLocallyConstant_quadraticBit (L := D.L) (fr.twistAt t'))
      fun a b => Multiplicative.ofAdd (a, b)).comp_continuous continuous_subtype_val
  have h2 : ∀ w : Multiplicative (Residue D fr.d.lattice 1 × ZMod 2), w ^ (2 ^ 1 : ℕ) = 1 := by
    intro w
    rw [pow_one, pow_two]
    show Multiplicative.ofAdd (Multiplicative.toAdd w + Multiplicative.toAdd w) = 1
    have e : Multiplicative.toAdd w + Multiplicative.toAdd w = 0 :=
      Prod.ext (by rw [Prod.fst_add, Prod.fst_zero]; exact residue_add_self _)
        (by rw [Prod.snd_add, Prod.snd_zero]; exact (by decide : ∀ c : ZMod 2, c + c = 0) _)
    rw [e]
    rfl
  obtain ⟨i, j, hij⟩ := (B0198.RamifiedCharacters.decomposition_image D.F D.L _
    (primeAbove D.L _) hodd hP hl ⟨_, hτd⟩ ⟨_, hφd⟩ hτi hτm hφF 1 h2 ψ hψlc).2 g
  have e := congrArg Multiplicative.toAdd hij
  simp only [toAdd_mul, toAdd_pow] at e
  have e1 : fr.transferOne t t' z g.1 =
      i • fr.transferOne t t' z (selTau D.L (fr.primeAt t' P)) +
        j • fr.transferOne t t' z (selPhi D.L (fr.primeAt t' P)) := congrArg Prod.fst e
  have e2 : quadraticBit D.L (fr.twistAt t') g.1 =
      i • quadraticBit D.L (fr.twistAt t') (selTau D.L (fr.primeAt t' P)) +
        j • quadraticBit D.L (fr.twistAt t') (selPhi D.L (fr.primeAt t' P)) :=
    congrArg Prod.snd e
  have hτv := fr.transferOne_tau hS hsec ht ht' hsplit' hz P
  have hτb := fr.quadraticBit_twistAt_primeAt hS hsec ht' P
  have hφv := fr.transferOne_phi hS hsec ht htab hz P
  have hφb := fr.quadraticBit_phi_eq hS hsec ht ht' htab P
  have hqt := fr.primeAt_not_mem ht P
  have hτχ : quadraticCharacter D.L (fr.twistAt t) (selTau D.L (fr.primeAt t P)) = -1 := by
    have hb := fr.quadraticBit_twistAt_primeAt hS hsec ht P
    rcases Int.units_eq_one_or (quadraticCharacter D.L (fr.twistAt t)
      (selTau D.L (fr.primeAt t P))) with h | h
    · rw [← quadraticBit_eq_zero_iff, hb] at h
      exact absurd h one_ne_zero
    · exact h
  have hzφ := representative_decomposition fr.d 1 _ hz (fr.primeAt t P)
    (fun h => hqt (hS.1 h)) (selTau_spec (L := D.L) _ (odd_of_not_mem_enlargedSet hS hqt)).1 hτχ
    (selPhi_spec (L := D.L) (fr.primeAt t P)).2
    (fun y hy => scaled_antitone (by omega)
      (levelKernel_of_split hPs (selPhi_spec (L := D.L) (fr.primeAt t P)).2 y hy))
  have key : fr.transferOne t t' z g.1 =
      if quadraticBit D.L (fr.twistAt t') g.1 = 0 then 0
        else z (selTau D.L (fr.primeAt t P)) := by
    rw [e1, e2, hτv, hτb, hφv, hzφ, ← hφb]
    rcases zmod_two_cases (quadraticBit D.L (fr.twistAt t) (selPhi D.L (fr.primeAt t P)))
      with h0 | h0
    · have hc1 : quadraticCharacter D.L (fr.twistAt t) (selPhi D.L (fr.primeAt t P)) = 1 :=
        (quadraticBit_eq_zero_iff _ _).mp h0
      simp only [hc1, ↓reduceIte, h0, smul_zero, add_zero]
      exact nsmul_eq_ite (M := Residue D fr.d.lattice 1) residue_add_self _ i
    · have hc1 : quadraticCharacter D.L (fr.twistAt t) (selPhi D.L (fr.primeAt t P)) ≠ 1 :=
        fun h => by rw [← quadraticBit_eq_zero_iff, h0] at h; exact one_ne_zero h
      simp only [hc1, ↓reduceIte, h0, ← add_nsmul]
      exact nsmul_eq_ite (M := Residue D fr.d.lattice 1) residue_add_self _ (i + j)
  rw [key]
  simp only [quadraticBit_eq_zero_iff]

theorem transferOne_mem (hS : IsEnlargedSet D (enlargedSet D))
    (hsec : IsSectionData fr.d (sectionData fr.d)) {t t' : ActiveTuple fr.k D.F}
    (ht : fr.IsAdmissible t) (ht' : fr.IsAdmissible t')
    (htab : ∀ P Q, fr.fixedPlaceTable (fr.primeAt t P) (fr.primeAt t Q) =
      fr.fixedPlaceTable (fr.primeAt t' P) (fr.primeAt t' Q))
    (hsplit : ∀ r, IsSplitIn (levelField fr.d (fr.k + 1)) (fr.primeAt t (.inr r)))
    (hsplit' : ∀ r, IsSplitIn (levelField fr.d (fr.k + 1)) (fr.primeAt t' (.inr r)))
    {z : Gal(D.L/D.F) → Residue D fr.d.lattice 1}
    (hz : z ∈ representatives fr.d 1 (fr.twistAt t)) :
    fr.transferOne t t' z ∈ representatives fr.d 1 (fr.twistAt t') := by
  have hT := lowLattice_isStable fr.d
  obtain ⟨hlc0, hc0⟩ := fr.oldPart_spec hS hsec ht hz
  have spec' := fun Q => sectionV_spec hS fr.d hsec (fr.primeAt_not_mem ht' Q)
    (fr.positionValue_fixed' hS ht hsplit' hz Q)
  have hlc : IsLocallyConstant (fr.transferOne t t' z) :=
    hlc0.add (isLocallyConstant_finset_sum _ _ fun Q _ => (spec' Q).1)
  have hc : ∀ g h, fr.transferOne t t' z (g * h) =
      fr.transferOne t t' z g + residueAction D fr.d.lattice 1 g (fr.transferOne t t' z h) := by
    intro g h
    have e : ∀ x, residueAction D fr.d.lattice 1 g x = residueHom hT.2 1 g x := fun x => rfl
    simp only [CubeFrame.transferOne]
    rw [hc0 g h, Finset.sum_congr rfl fun Q _ => (spec' Q).2.1 g h, Finset.sum_add_distrib]
    simp only [e, map_add, map_sum]
    abel
  refine ⟨hlc, fun g h => by rw [hc g h, twistedAction_one], fun v => ?_⟩
  by_cases hold : IsOld (enlargedSet D) v ∨ ∃ p ∈ fr.inactive, v = .inl p
  · have heq : (fun g : decomposition D.L v => fr.transferOne t t' z g.1) =
        fun g => z g.1 := by
      funext g
      simp only [CubeFrame.transferOne, CubeFrame.oldPart]
      rw [Finset.sum_congr rfl fun Q _ => fr.sectionV_eq_of_fixedTable htab Q hold _ g]
      abel
    rw [heq, ← fr.localAllowed_eq_of_fixedTable hS hsec ht ht' htab 1 v hold]
    exact hz.2.2 v
  · rcases v with q | w
    swap
    · exact (hold (Or.inl trivial)).elim
    have hq : q ∉ enlargedSet D := fun h => hold (Or.inl h)
    have hqi : q ∉ fr.inactive := fun h => hold (Or.inr ⟨q, h, rfl⟩)
    have hqS : q ∉ D.S := fun h => hq (hS.1 h)
    by_cases hex : ∃ r, fr.primeAt t' (.inr r) = q
    · obtain ⟨r, rfl⟩ := hex
      refine split_mem_localAllowed fr.d 1 _ _ hqS
        (fun g hg y hy => scaled_antitone (by omega) (levelKernel_of_split (hsplit' r) hg y hy))
        (z (selTau D.L (fr.primeAt t (.inr r)))) _ fun g => ?_
      exact fr.transferOne_decomposition hS hsec ht ht' htab hsplit' hz (.inr r) (hsplit r)
        (hsplit' r) g
    · simp only [not_exists] at hex
      have hex' : ∀ Q, fr.primeAt t' Q ≠ q := by
        rintro (p | r)
        · exact fun h => hqi (by rw [← h]; exact p.2)
        · exact hex r
      refine unramified_mem_localAllowed fr.d 1 _ q hqS (fun g hg =>
        fr.quadraticCharacter_twistAt_inertia hS hsec t' ht' q hq hqi
          (fun i h => hex' (.inr (.inl i)) h.symm) (fun h => hex' (.inr (.inr false)) h.symm)
          (fun h => hex' (.inr (.inr true)) h.symm) hg) _
        (hlc.comp_continuous continuous_subtype_val)
        (fun g h => by simp only [Subgroup.coe_mul]; rw [hc, twistedAction_one])
        (fun g hg => ?_)
      show fr.transferOne t t' z g.1 = 0
      simp only [CubeFrame.transferOne]
      rw [fr.oldPart_inertia hS hsec ht hz hq hg, zero_add]
      exact Finset.sum_eq_zero fun Q _ => (spec' Q).2.2.2 q hq (fun h => hex' Q h.symm) _ hg

theorem allowedCount_eq_of_fixedTable (hS : IsEnlargedSet D (enlargedSet D))
    (hsec : IsSectionData fr.d (sectionData fr.d)) {t t' : ActiveTuple fr.k D.F}
    (ht : fr.IsAdmissible t) (ht' : fr.IsAdmissible t')
    (htab : ∀ P Q, fr.fixedPlaceTable (fr.primeAt t P) (fr.primeAt t Q) =
      fr.fixedPlaceTable (fr.primeAt t' P) (fr.primeAt t' Q))
    (hsplit : ∀ r, IsSplitIn (levelField fr.d (fr.k + 1)) (fr.primeAt t (.inr r)))
    (hsplit' : ∀ r, IsSplitIn (levelField fr.d (fr.k + 1)) (fr.primeAt t' (.inr r))) :
    allowedCount fr.d (fr.twistAt t) = allowedCount fr.d (fr.twistAt t') := by
  unfold allowedCount
  have htab' : ∀ P Q, fr.fixedPlaceTable (fr.primeAt t' P) (fr.primeAt t' Q) =
      fr.fixedPlaceTable (fr.primeAt t P) (fr.primeAt t Q) := fun P Q => (htab P Q).symm
  refine Set.ncard_congr (fun z _ => fr.transferOne t t' z)
    (fun z hz => fr.transferOne_mem hS hsec ht ht' htab hsplit hsplit' hz)
    (fun z₁ z₂ h₁ h₂ e => ?_) (fun z' hz' => ⟨fr.transferOne t' t z',
      fr.transferOne_mem hS hsec ht' ht htab' hsplit' hsplit hz',
      fr.transferOne_transferOne hS hsec ht' ht hsplit hz'⟩)
  rw [← fr.transferOne_transferOne hS hsec ht ht' hsplit' h₁, e,
    fr.transferOne_transferOne hS hsec ht ht' hsplit' h₂]

end CubeFrame

end B0198.Moment.Cube
