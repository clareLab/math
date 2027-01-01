module

public import B0198.Moment.Means.RegularityConstants
public import B0198.Moment.Means.FrameConditions
public import B0198.Moment.Means.Positions
public import B0198.Moment.Arith.Conditions

@[expose] public section

noncomputable section

namespace B0198.Moment.Means

open B0198.Arithmetic B0198.Twists B0198.Moment Filter

variable {D : Datum}

theorem forall₂_map_right {α β γ : Type*} {R : α → β → Prop} {R' : α → γ → Prop} (f : β → γ)
    (hR : ∀ a b, R a b → R' a (f b)) :
    ∀ {l : List α} {m : List β}, List.Forall₂ R l m → List.Forall₂ R' l (m.map f)
  | _, _, .nil => .nil
  | _, _, .cons h t => .cons (hR _ _ h) (forall₂_map_right f hR t)

theorem forall₂_map_same {α β γ : Type*} {R : β → γ → Prop} (g : α → β) (h : α → γ) :
    ∀ l : List α, (∀ x ∈ l, R (g x) (h x)) → List.Forall₂ R (l.map g) (l.map h)
  | [], _ => List.Forall₂.nil
  | x :: l, H => List.Forall₂.cons (H x (by simp))
      (forall₂_map_same g h l fun y hy => H y (List.mem_cons_of_mem _ hy))

open scoped Classical in
def smallSet (X : ℕ) (a : SquareClass D.F) : Finset (PrimeIdeal D.F) :=
  (B0198.Moment.Cube.oddSupport_finite (enlargedSet D) a).toFinset.filter
    fun p => primeNorm p ≤ Real.exp (bOf X ^ 8)

open scoped Classical in
def largeSet (X : ℕ) (a : SquareClass D.F) : Finset (PrimeIdeal D.F) :=
  (B0198.Moment.Cube.oddSupport_finite (enlargedSet D) a).toFinset.filter
    fun p => Real.exp (bOf X ^ 8) < primeNorm p

def cellList (X : ℕ) (a : SquareClass D.F) : List ℤ :=
  ((largeSet X a).image (B0198.Moment.Cube.cellOf X)).sort (· ≤ ·)

theorem mem_smallSet {X : ℕ} {a : SquareClass D.F} {p : PrimeIdeal D.F} :
    p ∈ smallSet X a ↔ p ∈ oddSupport (enlargedSet D) a ∧ primeNorm p ≤ Real.exp (bOf X ^ 8) := by
  classical
  unfold smallSet
  rw [Finset.mem_filter, Set.Finite.mem_toFinset]

theorem mem_largeSet {X : ℕ} {a : SquareClass D.F} {p : PrimeIdeal D.F} :
    p ∈ largeSet X a ↔ p ∈ largePrimes D X a := by
  classical
  unfold largeSet
  rw [Finset.mem_filter, Set.Finite.mem_toFinset]
  rfl

theorem mem_image_largeSet {X : ℕ} {a : SquareClass D.F} {c : ℤ} :
    c ∈ (largeSet X a).image (B0198.Moment.Cube.cellOf X) ↔
      ∃ p ∈ largePrimes D X a, B0198.Moment.Cube.cellOf X p = c := by
  simp only [Finset.mem_image, mem_largeSet]

theorem mem_cellList {X : ℕ} {a : SquareClass D.F} {c : ℤ} :
    c ∈ cellList X a ↔ ∃ p ∈ largePrimes D X a, B0198.Moment.Cube.cellOf X p = c := by
  unfold cellList
  rw [Finset.mem_sort]
  exact mem_image_largeSet

theorem cellOf_nonneg {X : ℕ} {p : PrimeIdeal D.F} (hp : Real.exp (bOf X ^ 8) < primeNorm p) :
    0 ≤ B0198.Moment.Cube.cellOf X p := by
  have hZ0 : 0 < Real.exp (bOf X ^ 8) := Real.exp_pos _
  have hρ : 1 < 1 + Real.exp (-bOf X) := by
    have := Real.exp_pos (-bOf X)
    linarith
  show 0 ≤ ⌊Real.log (primeNorm p / Real.exp (bOf X ^ 8)) /
    Real.log (1 + Real.exp (-bOf X))⌋
  refine Int.floor_nonneg.mpr (div_nonneg (Real.log_nonneg ?_) (Real.log_nonneg hρ.le))
  rw [le_div_iff₀ hZ0, one_mul]
  exact hp.le

theorem cellList_pairwise (X : ℕ) (a : SquareClass D.F) :
    (cellList X a).Pairwise (· < ·) := by
  unfold cellList
  exact ((Finset.pairwise_sort ((largeSet X a).image (B0198.Moment.Cube.cellOf X)) (· ≤ ·)).and
    (Finset.sort_nodup ((largeSet X a).image (B0198.Moment.Cube.cellOf X)) (· ≤ ·))).imp
      fun h => lt_of_le_of_ne h.1 h.2

theorem exists_shape_tuple (X : ℕ) (a : SquareClass D.F)
    (hinj : ∀ p ∈ largePrimes D X a, ∀ q ∈ largePrimes D X a,
      B0198.Moment.Cube.cellOf X p = B0198.Moment.Cube.cellOf X q → p = q) :
    ∃ l : List (PrimeIdeal D.F),
      List.Forall₂ (fun q c => q ∉ enlargedSet D ∧ Real.exp (bOf X ^ 8) < primeNorm q ∧
        B0198.Moment.Cube.cellOf X q = c) l (cellList X a) ∧
      oddSupport (enlargedSet D) a = ↑(smallSet X a) ∪ {q | q ∈ l} := by
  classical
  have hex : ∀ c : {c // c ∈ cellList X a}, ∃ p ∈ largePrimes D X a,
      B0198.Moment.Cube.cellOf X p = c.1 := fun c => mem_cellList.mp c.2
  let pick : {c // c ∈ cellList X a} → PrimeIdeal D.F := fun c => Classical.choose (hex c)
  have hpick : ∀ c, pick c ∈ largePrimes D X a ∧ B0198.Moment.Cube.cellOf X (pick c) = c.1 :=
    fun c => Classical.choose_spec (hex c)
  refine ⟨(cellList X a).attach.map pick, ?_, ?_⟩
  · have hf := forall₂_map_same (R := fun q c => q ∉ enlargedSet D ∧
      Real.exp (bOf X ^ 8) < primeNorm q ∧ B0198.Moment.Cube.cellOf X q = c) pick Subtype.val
      (cellList X a).attach fun c _ => ⟨(hpick c).1.1.1, (hpick c).1.2, (hpick c).2⟩
    rwa [List.attach_map_subtype_val] at hf
  · ext q
    simp only [Set.mem_union, Finset.mem_coe, mem_smallSet, Set.mem_ofPred_eq, List.mem_map,
      List.mem_attach, true_and]
    constructor
    · intro hq
      by_cases hn : primeNorm q ≤ Real.exp (bOf X ^ 8)
      · exact Or.inl ⟨hq, hn⟩
      · have hl : q ∈ largePrimes D X a := ⟨hq, not_le.mp hn⟩
        have hc : B0198.Moment.Cube.cellOf X q ∈ cellList X a := mem_cellList.mpr ⟨q, hl, rfl⟩
        refine Or.inr ⟨⟨_, hc⟩, ?_⟩
        obtain ⟨h1, h2⟩ := hpick ⟨_, hc⟩
        exact hinj _ h1 q hl h2
    · rintro (⟨hq, -⟩ | ⟨c, rfl⟩)
      · exact hq
      · exact (hpick c).1.1

theorem regular_nil {S : Finset (PrimeIdeal D.F)} {Ks : List (IntermediateField D.F D.L)}
    {Is : List (ℝ → ℝ × ℝ)} {C₀ w : ℝ} {X : ℕ} {a : SquareClass D.F}
    (h : Arith.Regular S Ks Is C₀ w X a) :
    Arith.Regular S ([] : List (IntermediateField D.F D.L)) [] C₀ w X a := by
  unfold Arith.Regular at h ⊢
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, fun K hK => absurd hK (by simp)⟩

theorem discriminantNorm_le_of_shape (hgrid : Arith.GridDecompositionAll)
    (hbig : Arith.IsEnlargedAll) {C₀ w : ℝ} (hC₀ : 0 < C₀) (hw : 0 < w) :
    ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → ∀ a a₁ : SquareClass D.F,
      Arith.Regular (enlargedSet D) ([] : List (IntermediateField D.F D.L)) [] C₀ w X a₁ →
      localize (enlargedSet D) a = localize (enlargedSet D) a₁ →
      smallSet X a = smallSet X a₁ → cellList X a = cellList X a₁ →
      (∀ p ∈ largePrimes D X a, ∀ q ∈ largePrimes D X a,
        B0198.Moment.Cube.cellOf X p = B0198.Moment.Cube.cellOf X q → p = q) →
      discriminantNorm a ≤ X := by
  classical
  obtain ⟨C, C', X₀, hX⟩ := hgrid D.F D.L (enlargedSet D)
    (fun p hp => (hbig D).1 (D.dyadic p hp)) [] (by simp) [] 1 one_pos (by simp) C₀ w hC₀ hw
  refine ⟨X₀, fun X hX₀ a a₁ hreg hloc hsmall hcell hinj => ?_⟩
  obtain ⟨h1, -⟩ := hX X hX₀
  simp only [Set.mem_ofPred_eq] at h1
  have hinj₁ : ∀ p ∈ largePrimes D X a₁, ∀ q ∈ largePrimes D X a₁,
      B0198.Moment.Cube.cellOf X p = B0198.Moment.Cube.cellOf X q → p = q := by
    intro p hp q hq e
    by_contra hne
    exact hreg.2.2.2.1 p ⟨hp.1, hp.2⟩ q ⟨hq.1, hq.2⟩ hne e
  obtain ⟨l₁, hf₁, ho₁⟩ := exists_shape_tuple X a₁ hinj₁
  obtain ⟨l, hf, ho⟩ := exists_shape_tuple X a hinj
  let σ : LocalClasses (enlargedSet D) × Finset (PrimeIdeal D.F) ×
      List (ℤ × (Fin ([] : List (IntermediateField D.F D.L)).length → Bool)) :=
    (localize (enlargedSet D) a₁, smallSet X a₁,
      (cellList X a₁).map fun c => (c, fun i => i.elim0))
  have hv1 : σ.2.2.Pairwise (fun x y => x.1 < y.1) :=
    List.pairwise_map.mpr ((cellList_pairwise X a₁).imp fun h => h)
  have hv2 : ∀ x ∈ σ.2.2, 0 ≤ x.1 := by
    intro x hx
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
    obtain ⟨p, hp, rfl⟩ := mem_cellList.mp hc
    exact cellOf_nonneg hp.2
  have hv3 : ∀ q ∈ σ.2.1, q ∉ enlargedSet D ∧ primeNorm q ≤ Real.exp (bOf X ^ 8) := by
    intro q hq
    obtain ⟨h, hn⟩ := mem_smallSet.mp hq
    exact ⟨h.1, hn⟩
  have ho' : oddSupport (enlargedSet D) a = ↑(smallSet X a₁) ∪ {q | q ∈ l} := by
    rw [← hsmall]
    exact ho
  rw [hcell] at hf
  have hA₁ := h1 σ l₁ ⟨⟨hv1, hv2, hv3⟩, forall₂_map_right (m := cellList X a₁)
    (fun c => ((c, fun i => i.elim0) :
      ℤ × (Fin ([] : List (IntermediateField D.F D.L)).length → Bool)))
    (fun q c hqc => ⟨hqc.1, hqc.2.1, hqc.2.2, fun m => m.elim0⟩) hf₁⟩ a₁ ⟨ho₁, rfl⟩
  have hA := h1 σ l ⟨⟨hv1, hv2, hv3⟩, forall₂_map_right (m := cellList X a₁)
    (fun c => ((c, fun i => i.elim0) :
      ℤ × (Fin ([] : List (IntermediateField D.F D.L)).length → Bool)))
    (fun q c hqc => ⟨hqc.1, hqc.2.1, hqc.2.2, fun m => m.elim0⟩) hf⟩ a ⟨ho', hloc⟩
  exact hA.2 (hA₁.1.mp hreg)

theorem quadraticCharacter_eq_of_bit {a a' : SquareClass D.F} {g : Gal(D.L/D.F)}
    (h : B0198.Moment.Cube.quadraticBit D.L a g = B0198.Moment.Cube.quadraticBit D.L a' g) :
    quadraticCharacter D.L a g = quadraticCharacter D.L a' g := by
  have e := B0198.Moment.Cube.quadraticBit_eq_zero_iff (L := D.L) a g
  have e' := B0198.Moment.Cube.quadraticBit_eq_zero_iff (L := D.L) a' g
  rw [h] at e
  rcases Int.units_eq_one_or (quadraticCharacter D.L a g) with f | f <;>
    rcases Int.units_eq_one_or (quadraticCharacter D.L a' g) with f' | f'
  · rw [f, f']
  · exact absurd (e'.mp (e.mpr f)) (by rw [f']; decide)
  · exact absurd (e.mp (e'.mpr f')) (by rw [f]; decide)
  · rw [f, f']

section Frames

variable {fr : B0198.Moment.Cube.CubeFrame D}

theorem sectionScalar_eq_of_table {t t₁ : B0198.Moment.Cube.ActiveTuple fr.k D.F}
    (htab : tableOf fr t = tableOf fr t₁) (P : B0198.Moment.Cube.Position fr) {v : Place D.F}
    (hv : IsOld (enlargedSet D) v) {g : Gal(D.L/D.F)} (hg : g ∈ decomposition D.L v) :
    sectionScalar fr.d (fr.primeAt t P) 1 g = sectionScalar fr.d (fr.primeAt t₁ P) 1 g := by
  have e := congrArg (fun E : B0198.Moment.Cube.TableEntry fr => E.localScalar v ⟨g, hg⟩)
    (congrFun (congrFun htab P) P)
  simp only [tableOf, B0198.Moment.Cube.CubeFrame.fixedPlaceTable, hv, true_or,
    ↓reduceIte] at e
  exact e

theorem localize_twistAt_eq (hloc : Arith.LocalClassFromCharacters)
    (hS : IsEnlargedSet D (enlargedSet D)) (hsec : IsSectionData fr.d (sectionData fr.d))
    {t t₁ : B0198.Moment.Cube.ActiveTuple fr.k D.F} (ht : fr.IsAdmissible t)
    (ht₁ : fr.IsAdmissible t₁) (htab : tableOf fr t = tableOf fr t₁) :
    localize (enlargedSet D) (fr.twistAt t) = localize (enlargedSet D) (fr.twistAt t₁) := by
  have key : ∀ v, IsOld (enlargedSet D) v → ∀ g ∈ decomposition D.L v,
      quadraticCharacter D.L (fr.twistAt t) g = quadraticCharacter D.L (fr.twistAt t₁) g := by
    intro v hv g hg
    refine quadraticCharacter_eq_of_bit ?_
    rw [fr.twistAt_spec hS hsec t ht, fr.twistAt_spec hS hsec t₁ ht₁]
    have e0 : ∀ i, sectionScalar fr.d (t.1 i) 1 g = sectionScalar fr.d (t₁.1 i) 1 g := fun i =>
      sectionScalar_eq_of_table htab (.inr (.inl i)) hv hg
    have eA : sectionScalar fr.d t.2.1 1 g = sectionScalar fr.d t₁.2.1 1 g :=
      sectionScalar_eq_of_table htab (.inr (.inr false)) hv hg
    have eB : sectionScalar fr.d t.2.2 1 g = sectionScalar fr.d t₁.2.2 1 g :=
      sectionScalar_eq_of_table htab (.inr (.inr true)) hv hg
    simp only [e0, eA, eB]
  unfold localize
  refine Prod.ext (funext fun p => ?_) (funext fun v => ?_)
  · exact (hloc D.F D.L (fr.twistAt t) (fr.twistAt t₁)).1 p.1 (key (.inl p.1) p.2)
  · exact (hloc D.F D.L (fr.twistAt t) (fr.twistAt t₁)).2 v (key (.inr v) trivial)

theorem mem_smallSet_twistAt (hS : IsEnlargedSet D (enlargedSet D))
    (hsec : IsSectionData fr.d (sectionData fr.d)) {t : B0198.Moment.Cube.ActiveTuple fr.k D.F}
    (ht : fr.IsAdmissible t) (p : PrimeIdeal D.F) :
    p ∈ smallSet fr.X (fr.twistAt t) ↔ p ∈ fr.inactive ∧
      primeNorm p ≤ Real.exp (bOf fr.X ^ 8) := by
  rw [mem_smallSet, fr.mem_oddSupport_twistAt hS hsec ht]
  constructor
  · rintro ⟨⟨P, rfl⟩, hn⟩
    rcases P with ⟨q, hq⟩ | i | b
    · exact ⟨hq, hn⟩
    · exact absurd (ht.1 i).2.1 (not_lt.mpr hn)
    · cases b
      · exact absurd ht.2.1.2.1 (not_lt.mpr hn)
      · exact absurd ht.2.2.1.2.1 (not_lt.mpr hn)
  · rintro ⟨hq, hn⟩
    exact ⟨⟨.inl ⟨p, hq⟩, rfl⟩, hn⟩

theorem mem_image_twistAt (hS : IsEnlargedSet D (enlargedSet D))
    (hsec : IsSectionData fr.d (sectionData fr.d)) {t : B0198.Moment.Cube.ActiveTuple fr.k D.F}
    (ht : fr.IsAdmissible t) (c : ℤ) :
    c ∈ (largeSet fr.X (fr.twistAt t)).image (B0198.Moment.Cube.cellOf fr.X) ↔
      ∃ P, IsLargePosition fr P ∧ fr.positionCell P = c := by
  rw [mem_image_largeSet]
  constructor
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨P, rfl⟩ := (fr.mem_oddSupport_twistAt hS hsec ht p).mp hp.1
    exact ⟨P, isLargePosition_of_large P hp.2, fr.positionCell_eq ht P⟩
  · rintro ⟨P, hP, rfl⟩
    refine ⟨fr.primeAt t P, ⟨(fr.mem_oddSupport_twistAt hS hsec ht _).mpr ⟨P, rfl⟩,
      large_of_position ht P hP⟩, (fr.positionCell_eq ht P).symm⟩

theorem cellList_twistAt_eq (hS : IsEnlargedSet D (enlargedSet D))
    (hsec : IsSectionData fr.d (sectionData fr.d)) {t t₁ : B0198.Moment.Cube.ActiveTuple fr.k D.F}
    (ht : fr.IsAdmissible t) (ht₁ : fr.IsAdmissible t₁) :
    cellList fr.X (fr.twistAt t) = cellList fr.X (fr.twistAt t₁) := by
  unfold cellList
  congr 1
  ext c
  exact (mem_image_twistAt hS hsec ht c).trans (mem_image_twistAt hS hsec ht₁ c).symm

theorem smallSet_twistAt_eq (hS : IsEnlargedSet D (enlargedSet D))
    (hsec : IsSectionData fr.d (sectionData fr.d)) {t t₁ : B0198.Moment.Cube.ActiveTuple fr.k D.F}
    (ht : fr.IsAdmissible t) (ht₁ : fr.IsAdmissible t₁) :
    smallSet fr.X (fr.twistAt t) = smallSet fr.X (fr.twistAt t₁) := by
  ext p
  rw [mem_smallSet_twistAt hS hsec ht, mem_smallSet_twistAt hS hsec ht₁]

end Frames

theorem twistAt_mem_sample (hgrid : Arith.GridDecompositionAll) (hsup : Arith.SupportMoments)
    (hbig : Arith.IsEnlargedAll) (hsec : Local.SectionFamilies)
    (hloc : Arith.LocalClassFromCharacters) (d : LowDatum D) {k : ℕ} (hk : 1 ≤ k) :
    ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → ∀ (x : FrameData D k) (t t₁ : B0198.Moment.Cube.ActiveTuple k D.F),
      HasDistinctCells (mkFrame d k X x) → (mkFrame d k X x).IsAdmissible t →
      (mkFrame d k X x).IsAdmissible t₁ →
      tableOf (mkFrame d k X x) t = tableOf (mkFrame d k X x) t₁ →
      (mkFrame d k X x).twistAt t₁ ∈ Good' D k X →
      (mkFrame d k X x).twistAt t ∈ sample (Set.univ : Set (SquareClass D.F)) X := by
  obtain ⟨hC₀, hw⟩ := regConstK'_pos (D := D) hsup hbig hk
  obtain ⟨X₀, hX₀⟩ := discriminantNorm_le_of_shape (D := D) hgrid hbig hC₀ hw
  refine ⟨X₀, fun X hX x t t₁ hdc ht ht₁ htab hgood => ?_⟩
  have hs : IsSectionData (mkFrame d k X x).d (sectionData (mkFrame d k X x).d) :=
    Classical.epsilon_spec (hsec D d)
  have hr : Arith.Regular (enlargedSet D) ([] : List (IntermediateField D.F D.L)) []
      (regConstK' D k).1 (regConstK' D k).2 X ((mkFrame d k X x).twistAt t₁) :=
    regular_nil hgood.2.1
  have h1 : localize (enlargedSet D) ((mkFrame d k X x).twistAt t) =
      localize (enlargedSet D) ((mkFrame d k X x).twistAt t₁) :=
    localize_twistAt_eq hloc (hbig D) hs ht ht₁ htab
  have h2 : smallSet X ((mkFrame d k X x).twistAt t) =
      smallSet X ((mkFrame d k X x).twistAt t₁) :=
    smallSet_twistAt_eq (hbig D) hs ht ht₁
  have h3 : cellList X ((mkFrame d k X x).twistAt t) =
      cellList X ((mkFrame d k X x).twistAt t₁) :=
    cellList_twistAt_eq (hbig D) hs ht ht₁
  have h4 : ∀ p ∈ largePrimes D X ((mkFrame d k X x).twistAt t),
      ∀ q ∈ largePrimes D X ((mkFrame d k X x).twistAt t),
        B0198.Moment.Cube.cellOf X p = B0198.Moment.Cube.cellOf X q → p = q :=
    cell_injective_of_distinctCells (hbig D) hs hdc ht
  exact ⟨Set.mem_univ _, hX₀ X hX ((mkFrame d k X x).twistAt t)
    ((mkFrame d k X x).twistAt t₁) hr h1 h2 h3 h4⟩

end B0198.Moment.Means
