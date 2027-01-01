module

public import B0198.Moment.Means.BoxCount

@[expose] public section

noncomputable section

namespace B0198.Moment.Means

open B0198.Arithmetic B0198.Twists B0198.Moment B0198.Moment.Cube Finset Filter Topology

variable {D : Datum}

abbrev Shape (D : Datum) := LocalClasses (enlargedSet D) × Finset (PrimeIdeal D.F) ×
  List (ℤ × (Fin ([] : List (IntermediateField D.F D.L)).length → Bool))

abbrev twistShape (X : ℕ) (a : SquareClass D.F) : Shape D :=
  (localize (enlargedSet D) a, smallSet X a, (cellList X a).map fun c => (c, fun i => i.elim0))

def shapeCells (σ : Shape D) : Finset ℤ := (σ.2.2.map Prod.fst).toFinset

theorem shapeCells_twistShape (X : ℕ) (a : SquareClass D.F) :
    shapeCells (twistShape X a) = (cellList X a).toFinset := by
  simp [shapeCells, List.map_map, Function.comp_def]

def shapeOf (d : LowDatum D) (k X : ℕ) (x : FrameData D k) : Shape D :=
  @Classical.epsilon (Shape D) ⟨(1, ∅, [])⟩ fun σ => ∃ a t θ, (a, θ) ∈ goodPairs d k X ∧
    chosenData d k X a θ = some (x, t) ∧ σ = twistShape X a

theorem shapeOf_spec {d : LowDatum D} {k X : ℕ} {x : FrameData D k} (hx : x ∈ frameSet d k X) :
    ∃ a t θ, (a, θ) ∈ goodPairs d k X ∧ chosenData d k X a θ = some (x, t) ∧
      shapeOf d k X x = twistShape X a := by
  obtain ⟨p, hp, t, h⟩ := hx
  exact Classical.epsilon_spec (p := fun σ => ∃ a t θ, (a, θ) ∈ goodPairs d k X ∧
    chosenData d k X a θ = some (x, t) ∧ σ = twistShape X a) ⟨_, p.1, t, p.2, hp, h, rfl⟩

def FrameFacts {k : ℕ} (X : ℕ) (x : FrameData D k) (a : SquareClass D.F) : Prop :=
  (∀ q, (recordOf x q).1 ∈ cellList X a) ∧ Function.Injective (fun q => (recordOf x q).1) ∧
  (∀ p, p ∈ x.2.2.2.1 ↔ p ∈ smallSet X a ∨
    (p ∈ largePrimes D X a ∧ ∀ q, cellOf X p ≠ (recordOf x q).1)) ∧
  (∀ p ∈ largePrimes D X a, ∀ q ∈ largePrimes D X a, cellOf X p = cellOf X q → p = q) ∧
  oddSupport (enlargedSet D) x.2.2.2.2 = ↑x.2.2.2.1

theorem frameFacts_of (hbig : Arith.IsEnlargedAll) (hsec : Local.SectionFamilies)
    {d : LowDatum D} {k X : ℕ} {x : FrameData D k} {t : ActiveTuple k D.F}
    (ht : (mkFrame d k X x).IsAdmissible t)
    (hinj : ∀ p ∈ largePrimes D X ((mkFrame d k X x).twistAt t),
      ∀ q ∈ largePrimes D X ((mkFrame d k X x).twistAt t), cellOf X p = cellOf X q → p = q) :
    FrameFacts X x ((mkFrame d k X x).twistAt t) := by
  have hs : IsSectionData (mkFrame d k X x).d (sectionData (mkFrame d k X x).d) :=
    Classical.epsilon_spec (hsec D d)
  have hodd := fun p => (mkFrame d k X x).mem_oddSupport_twistAt (hbig D) hs ht p
  have hcell : ∀ q, (recordOf x q).1 = cellOf X ((mkFrame d k X x).primeAt t (.inr q)) :=
    fun q => (positionCell_inr x q).symm.trans ((mkFrame d k X x).positionCell_eq ht (.inr q))
  have hlarge : ∀ q, (mkFrame d k X x).primeAt t (.inr q) ∈
      largePrimes D X ((mkFrame d k X x).twistAt t) := fun q =>
    ⟨(hodd _).mpr ⟨_, rfl⟩, large_of_position ht (.inr q) trivial⟩
  refine ⟨fun q => ?_, fun q q' e => ?_, fun p => ⟨fun hp => ?_, fun hp => ?_⟩, hinj,
    ht.2.2.2.2⟩
  · rw [hcell q]
    exact mem_cellList.mpr ⟨_, hlarge q, rfl⟩
  · have e' : (mkFrame d k X x).primeAt t (.inr q) = (mkFrame d k X x).primeAt t (.inr q') :=
      hinj _ (hlarge q) _ (hlarge q') (by rw [← hcell, ← hcell]; exact e)
    exact Sum.inr_injective (ht.2.2.2.1 e')
  · have hpo : p ∈ oddSupport (enlargedSet D) ((mkFrame d k X x).twistAt t) :=
      (hodd p).mpr ⟨.inl ⟨p, hp⟩, rfl⟩
    by_cases hn : primeNorm p ≤ Real.exp (bOf X ^ 8)
    · exact Or.inl (mem_smallSet.mpr ⟨hpo, hn⟩)
    · refine Or.inr ⟨⟨hpo, not_le.mp hn⟩, fun q hq => ?_⟩
      have e' : p = (mkFrame d k X x).primeAt t (.inr q) :=
        hinj _ ⟨hpo, not_le.mp hn⟩ _ (hlarge q) (by rw [← hcell]; exact hq)
      exact Sum.inl_ne_inr (ht.2.2.2.1 (show (mkFrame d k X x).primeAt t (.inl ⟨p, hp⟩) =
        (mkFrame d k X x).primeAt t (.inr q) from e'))
  · rcases hp with hp | ⟨hp, hc⟩
    · exact ((mem_smallSet_twistAt (hbig D) hs ht p).mp hp).1
    · obtain ⟨P, hP⟩ := (hodd p).mp hp.1
      rcases P with ⟨p', hp'⟩ | q
      · have e : p' = p := hP
        rw [← e]
        exact hp'
      · exact absurd (by rw [hcell q, hP] : cellOf X p = (recordOf x q).1) (hc q)

theorem frameFacts_of_mem (hbig : Arith.IsEnlargedAll) (hsec : Local.SectionFamilies)
    {d : LowDatum D} {k X : ℕ} {x : FrameData D k} (hx : x ∈ frameSet d k X) :
    ∃ a, shapeOf d k X x = twistShape X a ∧ a ∈ Good' D k X ∧ FrameFacts X x a := by
  obtain ⟨a, t, θ, hp, hch, hσ⟩ := shapeOf_spec hx
  have hc := chosenData_isChosen hch
  have had : (mkFrame d k X x).IsAdmissible t := hc.1
  have htw : (mkFrame d k X x).twistAt t = a := hc.2.1
  have hinj := cell_injective_of_good hp.1.2.1
  rw [← htw] at hinj
  have hf := frameFacts_of hbig hsec had hinj
  rw [htw] at hf
  exact ⟨a, hσ, hp.1.2.1, hf⟩

theorem card_fibre_le (hbig : Arith.IsEnlargedAll) {k X : ℕ} {C' : ℝ}
    (hC' : ∀ (J : Finset (PrimeIdeal D.F)) (ξ : LocalClasses (enlargedSet D)),
      (({β | oddSupport (enlargedSet D) β = ↑J ∧ localize (enlargedSet D) β = ξ} :
        Set (SquareClass D.F)).ncard : ℝ) ≤ C')
    (σ : Shape D) (r : Fin k ⊕ Bool → GridRecord D k) (A : Finset (FrameData D k))
    (hA : ∀ x ∈ A, recordOf x = r ∧ ∃ a, σ = twistShape X a ∧ FrameFacts X x a) :
    (A.card : ℝ) ≤ (∏ c ∈ shapeCells σ \ univ.image (fun q => (r q).1), (cellSize D X c : ℝ)) *
      (Nat.card (LocalClasses (enlargedSet D)) * C') := by
  refine card_frames_le hbig hC' σ.2.1 _ r A (fun x hx => (hA x hx).1) ?_ ?_ ?_ ?_ ?_ ?_
  · intro x hx p hp hn
    obtain ⟨-, a, rfl, -, -, f3, -⟩ := hA x hx
    rcases (f3 p).mp hp with h | h
    · exact h
    · exact absurd h.1.2 (not_lt.mpr hn)
  · intro x hx p hp
    obtain ⟨-, a, rfl, -, -, f3, -⟩ := hA x hx
    exact (f3 p).mpr (Or.inl hp)
  · intro x hx p hp hZ
    obtain ⟨hr, a, rfl, -, -, f3, -⟩ := hA x hx
    rcases (f3 p).mp hp with h | h
    · exact absurd (mem_smallSet.mp h).2 (not_le.mpr hZ)
    · rw [Finset.mem_sdiff, shapeCells_twistShape, List.mem_toFinset, mem_image]
      refine ⟨mem_cellList.mpr ⟨p, h.1, rfl⟩, ?_⟩
      rintro ⟨q, -, hq⟩
      rw [← hr] at hq
      exact h.2 q hq.symm
  · intro x hx c hc
    obtain ⟨hr, a, rfl, -, -, f3, -⟩ := hA x hx
    rw [Finset.mem_sdiff, shapeCells_twistShape, List.mem_toFinset, mem_image] at hc
    obtain ⟨p, hp, rfl⟩ := mem_cellList.mp hc.1
    refine ⟨p, (f3 p).mpr (Or.inr ⟨hp, fun q hq => hc.2 ⟨q, mem_univ _, ?_⟩⟩), hp.2, rfl⟩
    rw [← hr]
    exact hq.symm
  · intro x hx p hp q hq hpZ hqZ e
    obtain ⟨-, a, rfl, -, -, f3, f4, -⟩ := hA x hx
    have hp' : p ∈ largePrimes D X a := by
      rcases (f3 p).mp hp with h | h
      · exact absurd (mem_smallSet.mp h).2 (not_le.mpr hpZ)
      · exact h.1
    have hq' : q ∈ largePrimes D X a := by
      rcases (f3 q).mp hq with h | h
      · exact absurd (mem_smallSet.mp h).2 (not_le.mpr hqZ)
      · exact h.1
    exact f4 p hp' q hq' e
  · intro x hx
    obtain ⟨-, a, -, -, -, -, -, f5⟩ := hA x hx
    exact f5

theorem frameBoxCount (hfin : B0198.Arithmetic.Statements.FiniteDiscriminantSublevels.{0})
    (hgrid : Arith.GridDecompositionAll) (hsup : Arith.SupportMoments)
    (hbig : Arith.IsEnlargedAll) (hsec : Local.SectionFamilies)
    (d : LowDatum D) (k : ℕ) (hk : 7 ≤ k) :
    ∃ C : ℝ, ∀ᶠ X : ℕ in atTop, ∑ x ∈ (frameSet_finite d k X hfin).toFinset,
      (boxCount (mkFrame d k X x) : ℝ) ≤ X * Real.exp (C * (1 + bOf X) ^ 3) := by
  classical
  obtain ⟨hC₀, hw⟩ := regConstK'_pos (D := D) hsup hbig (k := k) (by omega)
  obtain ⟨C, C', X₀, hX⟩ := hgrid D.F D.L (enlargedSet D)
    (fun p hp => (hbig D).1 (D.dyadic p hp)) [] (by simp) [] 1 one_pos (by simp)
    (regConstK' D k).1 (regConstK' D k).2 hC₀ hw
  have : Finite (LocalClasses (enlargedSet D)) := finiteLocalClasses D.F _
  set C₀ := (regConstK' D k).1
  set nb := (levelFields D (k + 1)).length
  set M : ℝ := (Nat.card (LocalClasses (enlargedSet D)) : ℝ) * |C'|
  have hM : 0 ≤ M := by positivity
  refine ⟨((k + 2 : ℕ) : ℝ) * (C₀ * 2 ^ nb) + M + |C|, ?_⟩
  filter_upwards [eventually_ge_atTop X₀, tendsto_loglog_atTop.eventually_ge_atTop 1]
    with X hX₀ hb1
  have hb : 1 ≤ bOf X := hb1
  obtain ⟨h1, hRS, -, -, hfib, -, hsum, -⟩ := hX X hX₀
  have hC'' : ∀ (J : Finset (PrimeIdeal D.F)) (ξ : LocalClasses (enlargedSet D)),
      (({β | oddSupport (enlargedSet D) β = ↑J ∧ localize (enlargedSet D) β = ξ} :
        Set (SquareClass D.F)).ncard : ℝ) ≤ |C'| := by
    intro J ξ
    have e : ({β | oddSupport (enlargedSet D) β = ↑J ∧ localize (enlargedSet D) β = ξ} :
        Set (SquareClass D.F)) = {a | {q | q ∉ enlargedSet D ∧ ¬ Even (ord q (Quotient.out a))} =
          ↑J ∪ {q | q ∈ ([] : List (PrimeIdeal D.F))} ∧ localize (enlargedSet D) a = ξ} := by
      ext β
      simp only [Set.mem_ofPred_eq, List.not_mem_nil, Set.ofPred_false, Set.union_empty]
      rfl
    rw [e]
    exact (hfib (ξ, J, []) []).trans (le_abs_self C')
  have hreg : ∀ a : SquareClass D.F, a ∈ Good' D k X → twistShape X a ∈ hRS.toFinset := by
    intro a ha
    have hr := regular_nil ha.2.1
    obtain ⟨l, hf, ho⟩ := exists_shape_tuple X a (cell_injective_of_good ha)
    have hv1 : (twistShape X a).2.2.Pairwise (fun x y => x.1 < y.1) :=
      List.pairwise_map.mpr ((cellList_pairwise X a).imp fun h => h)
    have hv2 : ∀ x ∈ (twistShape X a).2.2, 0 ≤ x.1 := by
      intro x hx
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
      obtain ⟨p, hp, rfl⟩ := mem_cellList.mp hc
      exact cellOf_nonneg hp.2
    have hv3 : ∀ q ∈ (twistShape X a).2.1, q ∉ enlargedSet D ∧
        primeNorm q ≤ Real.exp (bOf X ^ 8) := by
      intro q hq
      obtain ⟨h, hn⟩ := mem_smallSet.mp hq
      exact ⟨h.1, hn⟩
    rw [Set.Finite.mem_toFinset]
    exact (h1 (twistShape X a) l ⟨⟨hv1, hv2, hv3⟩, forall₂_map_right (m := cellList X a)
      (fun c => ((c, fun i => i.elim0) :
        ℤ × (Fin ([] : List (IntermediateField D.F D.L)).length → Bool)))
      (fun q c hqc => ⟨hqc.1, hqc.2.1, hqc.2.2, fun m => m.elim0⟩) hf⟩ a ⟨ho, rfl⟩).1.mp hr
  have hRSlen : ∀ σ ∈ hRS.toFinset, ((σ.2.2.length : ℕ) : ℝ) ≤ C₀ * bOf X := by
    intro σ hσ
    have h := (hRS.mem_toFinset.mp hσ).2.1
    have h' : ((σ.2.2.length : ℕ) : ℝ) ≤ ((σ.2.1.card + σ.2.2.length : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_add_left _ _
    exact h'.trans h
  have hRSnodup : ∀ σ ∈ hRS.toFinset, (σ.2.2.map Prod.fst).Nodup := by
    intro σ hσ
    exact (List.pairwise_map.mpr (hRS.mem_toFinset.mp hσ).1.1).imp ne_of_lt
  have hΦ : ∀ x ∈ (frameSet_finite d k X hfin).toFinset, x ∈ frameSet d k X :=
    fun x hx => (Set.Finite.mem_toFinset _).mp hx
  have hmapσ : ∀ x ∈ (frameSet_finite d k X hfin).toFinset, shapeOf d k X x ∈ hRS.toFinset := by
    intro x hx
    obtain ⟨a, ha, hg, -⟩ := frameFacts_of_mem hbig hsec (hΦ x hx)
    rw [ha]
    exact hreg a hg
  have hy0 : 0 ≤ C₀ * bOf X * 2 ^ nb :=
    mul_nonneg (mul_nonneg hC₀.le (by linarith)) (by positivity)
  have hstep : ∀ σ ∈ hRS.toFinset,
      ∑ x ∈ (frameSet_finite d k X hfin).toFinset.filter (fun x => shapeOf d k X x = σ),
        (boxCount (mkFrame d k X x) : ℝ) ≤
          ((C₀ * bOf X * 2 ^ nb) ^ (k + 2) * M) * ∏ c ∈ shapeCells σ, (cellSize D X c : ℝ) := by
    intro σ hσ
    have hmapr : ∀ x ∈ (frameSet_finite d k X hfin).toFinset.filter
        (fun x => shapeOf d k X x = σ),
        recordOf x ∈ Fintype.piFinset fun _ : Fin k ⊕ Bool =>
          shapeCells σ ×ˢ (univ : Finset (Fin nb → Bool)) := by
      intro x hx
      obtain ⟨hxΦ, hxσ⟩ := mem_filter.mp hx
      obtain ⟨a, ha, -, f1, -⟩ := frameFacts_of_mem hbig hsec (hΦ x hxΦ)
      rw [Fintype.mem_piFinset]
      intro q
      refine mem_product.mpr ⟨?_, mem_univ _⟩
      rw [← hxσ, ha, shapeCells_twistShape, List.mem_toFinset]
      exact f1 q
    rw [← sum_fiberwise_of_maps_to hmapr]
    have hP : 0 ≤ ∏ c ∈ shapeCells σ, (cellSize D X c : ℝ) :=
      prod_nonneg fun c _ => by exact_mod_cast (cellSize_pos X c).le
    have hcardR : ((Fintype.piFinset fun _ : Fin k ⊕ Bool =>
        shapeCells σ ×ˢ (univ : Finset (Fin nb → Bool))).card : ℝ) ≤
          (C₀ * bOf X * 2 ^ nb) ^ (k + 2) := by
      have e : (Fintype.piFinset fun _ : Fin k ⊕ Bool =>
          shapeCells σ ×ˢ (univ : Finset (Fin nb → Bool))).card =
            ((shapeCells σ).card * 2 ^ nb) ^ (k + 2) := by
        simp [card_product]
      rw [e]
      push_cast
      have hc : ((shapeCells σ).card : ℝ) ≤ C₀ * bOf X := by
        have h := List.toFinset_card_le (σ.2.2.map Prod.fst)
        rw [List.length_map] at h
        exact (Nat.cast_le.mpr h).trans (hRSlen σ hσ)
      gcongr
    calc _ ≤ ∑ r ∈ Fintype.piFinset (fun _ : Fin k ⊕ Bool =>
          shapeCells σ ×ˢ (univ : Finset (Fin nb → Bool))),
            M * ∏ c ∈ shapeCells σ, (cellSize D X c : ℝ) := by
          refine sum_le_sum fun r _ => ?_
          by_cases hA : ((frameSet_finite d k X hfin).toFinset.filter
              fun x => shapeOf d k X x = σ).filter (fun x => recordOf x = r) = ∅
          · rw [hA, sum_empty]
            positivity
          obtain ⟨x₀, hx₀⟩ := nonempty_iff_ne_empty.mpr hA
          have hA' : ∀ x ∈ ((frameSet_finite d k X hfin).toFinset.filter
              fun x => shapeOf d k X x = σ).filter (fun x => recordOf x = r),
                recordOf x = r ∧ ∃ a, σ = twistShape X a ∧ FrameFacts X x a := by
            intro x hx
            obtain ⟨hx1, hxr⟩ := mem_filter.mp hx
            obtain ⟨hxΦ, hxσ⟩ := mem_filter.mp hx1
            obtain ⟨a, ha, -, hf⟩ := frameFacts_of_mem hbig hsec (hΦ x hxΦ)
            exact ⟨hxr, a, hxσ.symm.trans ha, hf⟩
          obtain ⟨hr₀, a₀, hσ₀, f1₀, f2₀, -⟩ := hA' x₀ hx₀
          have hrec : ∀ x ∈ ((frameSet_finite d k X hfin).toFinset.filter
              fun x => shapeOf d k X x = σ).filter (fun x => recordOf x = r),
                (boxCount (mkFrame d k X x) : ℝ) = ∏ q, (cellSize D X (r q).1 : ℝ) :=
            fun x hx => by rw [boxCount_cast, (hA' x hx).1]
          rw [sum_congr rfl hrec, sum_const, nsmul_eq_mul]
          have hsub : univ.image (fun q : Fin k ⊕ Bool => (r q).1) ⊆ shapeCells σ := by
            intro c hc
            obtain ⟨q, -, rfl⟩ := mem_image.mp hc
            rw [hσ₀, shapeCells_twistShape, List.mem_toFinset, ← hr₀]
            exact f1₀ q
          have hinjr : Function.Injective fun q => (r q).1 := by
            rw [← hr₀]
            exact f2₀
          have e1 : ∏ c ∈ univ.image (fun q : Fin k ⊕ Bool => (r q).1), (cellSize D X c : ℝ) =
              ∏ q, (cellSize D X (r q).1 : ℝ) := prod_image fun q _ q' _ e => hinjr e
          have hprod := prod_sdiff (f := fun c => (cellSize D X c : ℝ)) hsub
          rw [e1] at hprod
          have hcard := card_fibre_le hbig hC'' σ r _ hA'
          have hw0 : 0 ≤ ∏ q, (cellSize D X (r q).1 : ℝ) :=
            prod_nonneg fun q _ => by exact_mod_cast (cellSize_pos X _).le
          calc _ ≤ ((∏ c ∈ shapeCells σ \ univ.image (fun q => (r q).1),
                (cellSize D X c : ℝ)) * M) * ∏ q, (cellSize D X (r q).1 : ℝ) :=
                mul_le_mul_of_nonneg_right hcard hw0
            _ = M * ∏ c ∈ shapeCells σ, (cellSize D X c : ℝ) := by
                rw [← hprod]
                ring
      _ = _ := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (C₀ * bOf X * 2 ^ nb) ^ (k + 2) * (M * ∏ c ∈ shapeCells σ, (cellSize D X c : ℝ)) :=
          mul_le_mul_of_nonneg_right hcardR (mul_nonneg hM hP)
      _ = _ := by ring
  have hlist : ∀ σ ∈ hRS.toFinset, ∏ c ∈ shapeCells σ, (cellSize D X c : ℝ) =
      (σ.2.2.map fun x => (cellSize D X x.1 : ℝ)).prod := by
    intro σ hσ
    rw [shapeCells, List.prod_toFinset _ (hRSnodup σ hσ), List.map_map]
    rfl
  rw [finsum_mem_eq_finite_toFinset_sum _ hRS] at hsum
  have hsum' : ∑ σ ∈ hRS.toFinset, (σ.2.2.map fun x => (cellSize D X x.1 : ℝ)).prod ≤
      X * Real.exp (C * bOf X ^ 2) := hsum
  have hK : 0 ≤ (C₀ * bOf X * 2 ^ nb) ^ (k + 2) * M := mul_nonneg (pow_nonneg hy0 _) hM
  have hmain : ∑ x ∈ (frameSet_finite d k X hfin).toFinset, (boxCount (mkFrame d k X x) : ℝ) ≤
      ((C₀ * bOf X * 2 ^ nb) ^ (k + 2) * M) * (X * Real.exp (C * bOf X ^ 2)) := by
    rw [← sum_fiberwise_of_maps_to hmapσ]
    calc _ ≤ ∑ σ ∈ hRS.toFinset, ((C₀ * bOf X * 2 ^ nb) ^ (k + 2) * M) *
          ∏ c ∈ shapeCells σ, (cellSize D X c : ℝ) := sum_le_sum hstep
      _ = ((C₀ * bOf X * 2 ^ nb) ^ (k + 2) * M) * ∑ σ ∈ hRS.toFinset,
          (σ.2.2.map fun x => (cellSize D X x.1 : ℝ)).prod := by
        rw [mul_sum]
        exact sum_congr rfl fun σ hσ => by rw [hlist σ hσ]
      _ ≤ _ := mul_le_mul_of_nonneg_left hsum' hK
  have hyexp : (C₀ * bOf X * 2 ^ nb) ^ (k + 2) ≤
      Real.exp (((k + 2 : ℕ) : ℝ) * (C₀ * bOf X * 2 ^ nb)) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ hy0 (by linarith [Real.add_one_le_exp (C₀ * bOf X * 2 ^ nb)]) _
  have hMexp : M ≤ Real.exp M := by linarith [Real.add_one_le_exp M]
  have hX0 : (0 : ℝ) ≤ X := Nat.cast_nonneg X
  have hb0 : 0 ≤ bOf X := by linarith
  have h3 : bOf X ≤ (1 + bOf X) ^ 3 := by nlinarith [sq_nonneg (bOf X)]
  have h1' : 1 ≤ (1 + bOf X) ^ 3 := by nlinarith [sq_nonneg (bOf X)]
  have h2 : bOf X ^ 2 ≤ (1 + bOf X) ^ 3 := by nlinarith [sq_nonneg (bOf X)]
  have hK1 : 0 ≤ ((k + 2 : ℕ) : ℝ) * (C₀ * 2 ^ nb) :=
    mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hC₀.le (by positivity))
  have hCb : C * bOf X ^ 2 ≤ |C| * (1 + bOf X) ^ 3 :=
    (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)).trans
      (mul_le_mul_of_nonneg_left h2 (abs_nonneg C))
  have hexp : ((k + 2 : ℕ) : ℝ) * (C₀ * bOf X * 2 ^ nb) + M + C * bOf X ^ 2 ≤
      (((k + 2 : ℕ) : ℝ) * (C₀ * 2 ^ nb) + M + |C|) * (1 + bOf X) ^ 3 := by
    have e : ((k + 2 : ℕ) : ℝ) * (C₀ * bOf X * 2 ^ nb) =
        ((k + 2 : ℕ) : ℝ) * (C₀ * 2 ^ nb) * bOf X := by ring
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_left h3 hK1, mul_le_mul_of_nonneg_left h1' hM]
  calc _ ≤ ((C₀ * bOf X * 2 ^ nb) ^ (k + 2) * M) * (X * Real.exp (C * bOf X ^ 2)) := hmain
    _ ≤ (Real.exp (((k + 2 : ℕ) : ℝ) * (C₀ * bOf X * 2 ^ nb)) * Real.exp M) *
        (X * Real.exp (C * bOf X ^ 2)) := by gcongr
    _ = X * Real.exp (((k + 2 : ℕ) : ℝ) * (C₀ * bOf X * 2 ^ nb) + M + C * bOf X ^ 2) := by
        rw [Real.exp_add, Real.exp_add]
        ring
    _ ≤ _ := by gcongr

end B0198.Moment.Means
