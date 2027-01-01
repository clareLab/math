module

public import B0199.Moment.Main.PairTransport
public import B0199.Moment.Main.FirstPairs

@[expose] public section

noncomputable section

namespace B0199.Moment.Main

open B0198.Arithmetic B0198.Twists B0199.Cyclic B0199.Moment NumberField Filter Topology

variable {D : Datum}

open scoped Classical

section Transport

variable (d : LowDatum D) (H : ℝ) {P P' : Finset (PrimeIdeal D.F)}
  {G G' : PrimeIdeal D.F → ZMod D.p} {S S' : PrimeIdeal D.F → Residue D d.lattice 1}
  {f : PrimeIdeal D.F → PrimeIdeal D.F}

theorem secondValue_transport (zS : Gal(D.L/D.F) → Residue D d.lattice 1 × ZMod D.p)
    (hf : Set.InjOn f P) (hP' : P' = P.image f) (hG : ∀ x ∈ P, G' (f x) = G x)
    (hS : ∀ x ∈ P, S' (f x) = S x) {t : PrimeIdeal D.F} (ht : t ∈ P) (ht' : t ∈ P')
    (hft : f t = t) (htab : ∀ y ∈ P, ∀ m,
      sectionExtended d (f y) m (selPhi D t) = sectionExtended d y m (selPhi D t)) :
    secondValue d G' zS ⟨t, ht'⟩ (fun x : ↥P' => S' x.1) =
      secondValue d G zS ⟨t, ht⟩ (fun x : ↥P => S x.1) := by
  subst hP'
  have hsum : ∑ q : ↥(P.image f),
      sectionExtended d q.1 (labelVector d (G' q.1) (S' q.1)) (selPhi D t) =
      ∑ q : ↥P, sectionExtended d q.1 (labelVector d (G q.1) (S q.1)) (selPhi D t) := by
    rw [Finset.sum_coe_sort (P.image f)
      (fun q => sectionExtended d q (labelVector d (G' q) (S' q)) (selPhi D t)),
      Finset.sum_image (fun x hx y hy e => hf hx hy e),
      Finset.sum_coe_sort P (fun q => sectionExtended d q (labelVector d (G q) (S q)) (selPhi D t))]
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [hG y hy, hS y hy, htab y hy]
  have hSt : S' t = S t := by
    have := hS t ht
    rwa [hft] at this
  unfold secondValue
  simp only [hsum, hSt]

theorem fullLabels_transport (zS : Gal(D.L/D.F) → Residue D d.lattice 1 × ZMod D.p)
    (hf : Set.InjOn f P) (hP' : P' = P.image f) (hG : ∀ x ∈ P, G' (f x) = G x)
    (hS : ∀ x ∈ P, S' (f x) = S x)
    (hlarge : ∀ x ∈ P, IsLargePrime H (f x) ↔ IsLargePrime H x)
    (hsmall : ∀ x ∈ P, ¬ IsLargePrime H x → f x = x)
    (hcol : ∀ x ∈ P,
      d.column (selPhi D x) = residueAct D d.lattice 1 (selPhi D x) (S x) - S x →
      d.column (selPhi D (f x)) = residueAct D d.lattice 1 (selPhi D (f x)) (S x) - S x)
    (htab : ∀ y ∈ P, ∀ t ∈ P, ¬ IsLargePrime H t → ∀ m,
      sectionExtended d (f y) m (selPhi D t) = sectionExtended d y m (selPhi D t))
    (h : (fun x : ↥P => S x.1) ∈ fullLabels d H P G zS) :
    (fun x : ↥P' => S' x.1) ∈ fullLabels d H P' G' zS := by
  simp only [fullLabels, smallLabels, Set.mem_ofPred_eq] at h ⊢
  obtain ⟨⟨hc, hsv⟩, hgen⟩ := h
  have hset : {m | ∃ q : ↥P', IsLargePrime H q.1 ∧ ∃ g : Gal(D.L/D.F),
        m = extendedAction d g (S' q.1, 1)} =
      {m | ∃ q : ↥P, IsLargePrime H q.1 ∧ ∃ g : Gal(D.L/D.F),
        m = extendedAction d g (S q.1, 1)} := by
    ext m
    constructor
    · rintro ⟨⟨x, hx⟩, hL, g, rfl⟩
      replace hx : x ∈ P.image f := by rw [← hP']; exact hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
      exact ⟨⟨y, hy⟩, (hlarge y hy).1 hL, g, by rw [hS y hy]⟩
    · rintro ⟨⟨y, hy⟩, hL, g, rfl⟩
      exact ⟨⟨f y, hP' ▸ Finset.mem_image_of_mem f hy⟩, (hlarge y hy).2 hL, g,
        by rw [hS y hy]⟩
  refine ⟨⟨fun x => ?_, fun x hx => ?_⟩, ?_⟩
  · have hx : x.1 ∈ P.image f := by rw [← hP']; exact x.2
    obtain ⟨y, hy, hyx⟩ := Finset.mem_image.1 hx
    have := hcol y hy (hc ⟨y, hy⟩)
    change d.column (selPhi D x.1) = residueAct D d.lattice 1 (selPhi D x.1) (S' x.1) - S' x.1
    rw [← hyx, hS y hy]
    exact this
  · have hx' : x.1 ∈ P.image f := by rw [← hP']; exact x.2
    obtain ⟨y, hy, hyx⟩ := Finset.mem_image.1 hx'
    have hyL : ¬ IsLargePrime H y := fun h' => hx (by rw [← hyx]; exact (hlarge y hy).2 h')
    have hfy := hsmall y hy hyL
    obtain ⟨x, hxm⟩ := x
    have e : x = y := hyx.symm.trans hfy
    subst e
    rw [secondValue_transport d zS hf hP' hG hS hy hxm hfy fun z hz m => htab z hz x hy hyL m]
    exact hsv ⟨x, hy⟩ hyL
  · rw [hset]
    exact hgen

theorem labelFilter_transport {V : Type} (a : PrimeIdeal D.F → V → Prop)
    {S S' : PrimeIdeal D.F → V} (hP' : P' = P.image f) (hS : ∀ x ∈ P, S' (f x) = S x)
    (hlarge : ∀ x ∈ P, IsLargePrime H (f x) ↔ IsLargePrime H x)
    (ha : ∀ x ∈ P, IsLargePrime H x → a x (S x) → a (f x) (S x))
    (h : (fun x : ↥P => S x.1) ∈ labelFilter H a) :
    (fun x : ↥P' => S' x.1) ∈ labelFilter H a := by
  simp only [labelFilter, Set.mem_ofPred_eq] at h ⊢
  intro x hx
  have hx' : x.1 ∈ P.image f := by rw [← hP']; exact x.2
  obtain ⟨y, hy, hyx⟩ := Finset.mem_image.1 hx'
  have hyL : IsLargePrime H y := (hlarge y hy).1 (by rw [hyx]; exact hx)
  have := ha y hy hyL (h ⟨y, hy⟩ hyL)
  change a x.1 (S' x.1)
  rw [← hyx, hS y hy]
  exact this

open scoped Classical in
theorem zeroExtended_transport {Λ Λ' : PrimeIdeal D.F → (Residue D d.lattice 1 →+ ZMod D.p)}
    (hP' : P' = P.image f) (hΛ : ∀ x ∈ P, Λ' (f x) = Λ x)
    (hx : ∀ x ∈ P, (if IsLargePrime H x then Λ x ∈ annFinset D.p (frobeniusMap d x).range
        else Λ x = 0) →
      (if IsLargePrime H (f x) then Λ x ∈ annFinset D.p (frobeniusMap d (f x)).range
        else Λ x = 0))
    (h : (fun x : ↥P => Λ x.1) ∈ zeroExtendedDualTuples d H P) :
    (fun x : ↥P' => Λ' x.1) ∈ zeroExtendedDualTuples d H P' := by
  rw [zeroExtendedDualTuples, Fintype.mem_piFinset] at h ⊢
  intro x
  have hx' : x.1 ∈ P.image f := by rw [← hP']; exact x.2
  obtain ⟨y, hy, hyx⟩ := Finset.mem_image.1 hx'
  have := (Finset.mem_filter.1 (h ⟨y, hy⟩)).2
  refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
  rw [← hyx, hΛ y hy]
  exact hx y hy this

theorem offendingOn_transport {Dstar : ℝ}
    {Λ Λ' : PrimeIdeal D.F → (Residue D d.lattice 1 →+ ZMod D.p)}
    (hP' : P' = P.image f) (hG : ∀ x ∈ P, G' (f x) = G x) (hS : ∀ x ∈ P, S' (f x) = S x)
    (hΛ : ∀ x ∈ P, Λ' (f x) = Λ x)
    (hlarge : ∀ x ∈ P, IsLargePrime H (f x) ↔ IsLargePrime H x)
    (hlog : ∀ x ∈ P, logLevel H (f x) = logLevel H x) {x y : PrimeIdeal D.F} (hx : x ∈ P)
    (hy : y ∈ P) :
    OffendingOn d H P' G' Dstar (fun z => S' z.1) (fun z => Λ' z.1) (f x) (f y) ↔
      OffendingOn d H P G Dstar (fun z => S z.1) (fun z => Λ z.1) x y := by
  have hx' : f x ∈ P' := hP' ▸ Finset.mem_image_of_mem f hx
  have hy' : f y ∈ P' := hP' ▸ Finset.mem_image_of_mem f hy
  unfold OffendingOn IsFarP
  constructor
  · rintro ⟨_, _, h1, h2, h3, σ, hσ⟩
    refine ⟨hx, hy, (hlarge x hx).1 h1, (hlarge y hy).1 h2, ?_, σ, ?_⟩
    · rwa [hlog x hx, hlog y hy] at h3
    · dsimp only at hσ ⊢
      rwa [hG x hx, hG y hy, hS x hx, hS y hy, hΛ x hx, hΛ y hy] at hσ
  · rintro ⟨_, _, h1, h2, h3, σ, hσ⟩
    refine ⟨hx', hy', (hlarge x hx).2 h1, (hlarge y hy).2 h2, ?_, σ, ?_⟩
    · rwa [hlog x hx, hlog y hy]
    · dsimp only at hσ ⊢
      rwa [hG x hx, hG y hy, hS x hx, hS y hy, hΛ x hx, hΛ y hy]

theorem isFirstPair_transport {Dstar : ℝ}
    {Λ Λ' : PrimeIdeal D.F → (Residue D d.lattice 1 →+ ZMod D.p)}
    (hP' : P' = P.image f) (hG : ∀ x ∈ P, G' (f x) = G x) (hS : ∀ x ∈ P, S' (f x) = S x)
    (hΛ : ∀ x ∈ P, Λ' (f x) = Λ x)
    (hlarge : ∀ x ∈ P, IsLargePrime H (f x) ↔ IsLargePrime H x)
    (hlog : ∀ x ∈ P, logLevel H (f x) = logLevel H x) {p q : PrimeIdeal D.F}
    (h : B0198.Moment.IsFirstPair (logLevel H)
      (OffendingOn d H P G Dstar (fun z => S z.1) (fun z => Λ z.1)) p q) :
    B0198.Moment.IsFirstPair (logLevel H)
      (OffendingOn d H P' G' Dstar (fun z => S' z.1) (fun z => Λ' z.1)) (f p) (f q) := by
  refine isFirstPair_map (fun x y hxy => ?_) (fun x' y' hxy => ?_) h
  · obtain ⟨hx, hy, -⟩ := id hxy
    exact ⟨(offendingOn_transport d H hP' hG hS hΛ hlarge hlog hx hy).2 hxy, hlog x hx,
      hlog y hy⟩
  · obtain ⟨hx', hy', -⟩ := id hxy
    replace hx' : x' ∈ P.image f := by rw [← hP']; exact hx'
    replace hy' : y' ∈ P.image f := by rw [← hP']; exact hy'
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hx'
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hy'
    exact ⟨x, y, rfl, rfl, (offendingOn_transport d H hP' hG hS hΛ hlarge hlog hx hy).1 hxy⟩

end Transport

end B0199.Moment.Main
