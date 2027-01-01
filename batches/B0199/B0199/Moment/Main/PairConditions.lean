module

public import B0199.Moment.Main.PairLabels
public import B0199.Moment.Main.PhaseSplit

@[expose] public section

noncomputable section

namespace B0199.Moment.Main

open B0198.Arithmetic B0198.Twists B0199.Cyclic B0199.Moment NumberField Filter Topology

variable {D : Datum}

open scoped Classical

def pairMap (p q p' q' : PrimeIdeal D.F) : PrimeIdeal D.F → PrimeIdeal D.F :=
  fun x => if x = p then p' else if x = q then q' else x

section PairMap

variable {p q p' q' : PrimeIdeal D.F} {U : Finset (PrimeIdeal D.F)}

set_option linter.deprecated false in
theorem pairMap_left : pairMap p q p' q' p = p' := if_pos rfl

set_option linter.deprecated false in
theorem pairMap_right (hpq : p ≠ q) : pairMap p q p' q' q = q' := by
  unfold pairMap
  rw [if_neg (Ne.symm hpq), if_pos rfl]

set_option linter.deprecated false in
theorem pairMap_of_mem (hp : p ∉ U) (hq : q ∉ U) {x : PrimeIdeal D.F} (hx : x ∈ U) :
    pairMap p q p' q' x = x := by
  have h1 : x ≠ p := fun e => hp (e ▸ hx)
  have h2 : x ≠ q := fun e => hq (e ▸ hx)
  unfold pairMap
  rw [if_neg h1, if_neg h2]

theorem mem_insert_insert_cases {x : PrimeIdeal D.F} (hx : x ∈ insert p (insert q U)) :
    x = p ∨ x = q ∨ x ∈ U := by
  rcases Finset.mem_insert.1 hx with h | h
  · exact Or.inl h
  · rcases Finset.mem_insert.1 h with h' | h'
    · exact Or.inr (Or.inl h')
    · exact Or.inr (Or.inr h')

theorem pairMap_injOn (hp : p ∉ U) (hq : q ∉ U) (hpq : p ≠ q) (hp' : p' ∉ U) (hq' : q' ∉ U)
    (hpq' : p' ≠ q') : Set.InjOn (pairMap p q p' q') ↑(insert p (insert q U)) := by
  intro x hx y hy e
  have hx' := mem_insert_insert_cases (Finset.mem_coe.1 hx)
  have hy' := mem_insert_insert_cases (Finset.mem_coe.1 hy)
  rcases hx' with rfl | rfl | hxU <;> rcases hy' with rfl | rfl | hyU
  · rfl
  · rw [pairMap_left, pairMap_right hpq] at e
    exact absurd e hpq'
  · rw [pairMap_left, pairMap_of_mem hp hq hyU] at e
    exact absurd (e ▸ hyU) hp'
  · rw [pairMap_left, pairMap_right hpq] at e
    exact absurd e.symm hpq'
  · rfl
  · rw [pairMap_right hpq, pairMap_of_mem hp hq hyU] at e
    exact absurd (e ▸ hyU) hq'
  · rw [pairMap_left, pairMap_of_mem hp hq hxU] at e
    exact absurd (e.symm ▸ hxU) hp'
  · rw [pairMap_right hpq, pairMap_of_mem hp hq hxU] at e
    exact absurd (e.symm ▸ hxU) hq'
  · rwa [pairMap_of_mem hp hq hxU, pairMap_of_mem hp hq hyU] at e

theorem image_pairMap (hp : p ∉ U) (hq : q ∉ U) (hpq : p ≠ q) :
    (insert p (insert q U)).image (pairMap p q p' q') = insert p' (insert q' U) := by
  rw [Finset.image_insert, Finset.image_insert, pairMap_left, pairMap_right hpq]
  congr 2
  calc U.image (pairMap p q p' q') = U.image id :=
        Finset.image_congr fun x hx => pairMap_of_mem hp hq hx
    _ = U := Finset.image_id

theorem extendPair_pairMap {α : Type} [Zero α] (hp : p ∉ U) (hq : q ∉ U) (hpq : p ≠ q)
    (hp' : p' ∉ U) (hq' : q' ∉ U) (hpq' : p' ≠ q') (t : (↥U → α) × α × α)
    {x : PrimeIdeal D.F} (hx : x ∈ insert p (insert q U)) :
    extendPair U p' q' t (pairMap p q p' q' x) = extendPair U p q t x := by
  rcases mem_insert_insert_cases hx with rfl | rfl | hxU
  · rw [pairMap_left, extendPair_left, extendPair_left]
  · rw [pairMap_right hpq, extendPair_right U hpq', extendPair_right U hpq]
  · rw [pairMap_of_mem hp hq hxU, extendPair_of_mem hp' hq' t ⟨x, hxU⟩,
      extendPair_of_mem hp hq t ⟨x, hxU⟩]

end PairMap

theorem pairUpdate_pairMap {M : Type} [Zero M] (g : PrimeIdeal D.F →₀ M) (γ : M × M)
    {p q p' q' : PrimeIdeal D.F} (hp : p ∉ g.support) (hq : q ∉ g.support) (hpq : p ≠ q)
    (hp' : p' ∉ g.support) (hq' : q' ∉ g.support) (hpq' : p' ≠ q') {x : PrimeIdeal D.F}
    (hx : x ∈ insert p (insert q g.support)) :
    pairUpdate g p' q' γ (pairMap p q p' q' x) = pairUpdate g p q γ x := by
  rcases mem_insert_insert_cases hx with rfl | rfl | hxU
  · rw [pairMap_left, pairUpdate_apply_left, pairUpdate_apply_left]
  · rw [pairMap_right hpq, pairUpdate_apply_right g hpq', pairUpdate_apply_right g hpq]
  · rw [pairMap_of_mem hp hq hxU, pairUpdate_apply_of_ne g (ne_of_mem_of_not_mem hxU hp')
      (ne_of_mem_of_not_mem hxU hq'), pairUpdate_apply_of_ne g (ne_of_mem_of_not_mem hxU hp)
      (ne_of_mem_of_not_mem hxU hq)]

theorem shapeEquiv_symm_eq {α : Type} [Zero α] {g : PrimeIdeal D.F →₀ ZMod D.p}
    {p q : PrimeIdeal D.F} {γ : ZMod D.p × ZMod D.p}
    (h : p ∉ g.support ∧ q ∉ g.support ∧ p ≠ q ∧ γ.1 ≠ 0 ∧ γ.2 ≠ 0)
    (t : (↥g.support → α) × α × α) :
    (shapeEquiv h).symm t = fun x => extendPair g.support p q t x.1 :=
  funext (shapeEquiv_symm_apply h t)

def splitRecord (Ks : List (IntermediateField D.F D.L)) (p : PrimeIdeal D.F) :
    Fin Ks.length ⊕ LowDatum D → Bool :=
  Sum.elim (fun i => decide (IsSplitIn (Ks.get i) p)) (fun d' => decide (IsSplitIn (K1 d') p))

def tableRecord (d : LowDatum D) (U : Finset (PrimeIdeal D.F)) (p : PrimeIdeal D.F) :
    ↥U → (∀ d' : LowDatum D, Residue D d'.lattice 1 → Residue D d'.lattice 1) ×
      (Residue D d.lattice 1 × ZMod D.p → Residue D d.lattice 1 × ZMod D.p) :=
  fun x => (fun d' v => sectionV d' p v (selPhi D x.1),
    fun m => sectionExtended d p m (selPhi D x.1))

theorem split_iff_of_splitRecord {Ks : List (IntermediateField D.F D.L)} {p p' : PrimeIdeal D.F}
    (h : splitRecord Ks p' = splitRecord Ks p) {K : IntermediateField D.F D.L}
    (hK : K ∈ Ks ∨ ∃ d' : LowDatum D, K1 d' = K) : IsSplitIn K p' ↔ IsSplitIn K p := by
  rcases hK with hK | ⟨d', rfl⟩
  · obtain ⟨i, rfl⟩ := List.mem_iff_get.1 hK
    have := congrFun h (Sum.inl i)
    simpa [splitRecord] using this
  · have := congrFun h (Sum.inr d')
    simpa [splitRecord] using this

def IsPairRow (d : LowDatum D) (a : PrimeIdeal D.F → Residue D d.lattice 1 → Prop)
    (U : Finset (PrimeIdeal D.F)) (s : Residue D d.lattice 1)
    (l : Residue D d.lattice 1 →+ ZMod D.p) (p : PrimeIdeal D.F) : Prop :=
  p ∉ U ∧ Arith.IsAllowed D.p (enlargedSet D) p ∧
    d.column (selPhi D p) = residueAct D d.lattice 1 (selPhi D p) s - s ∧ a p s ∧
    l ∈ annFinset D.p (frobeniusMap d p).range

def PairCondition (d : LowDatum D) (H Dstar : ℝ) (Ks : List (IntermediateField D.F D.L))
    (Is : List (ℝ → ℝ × ℝ)) (C₀ w : ℝ) (a : PrimeIdeal D.F → Residue D d.lattice 1 → Prop)
    (g : PrimeIdeal D.F →₀ ZMod D.p) (zS : Gal(D.L/D.F) → Residue D d.lattice 1 × ZMod D.p)
    (t : (↥g.support → Residue D d.lattice 1) × Residue D d.lattice 1 × Residue D d.lattice 1)
    (t' : (↥g.support → (Residue D d.lattice 1 →+ ZMod D.p)) ×
      (Residue D d.lattice 1 →+ ZMod D.p) × (Residue D d.lattice 1 →+ ZMod D.p))
    (γ : ZMod D.p × ZMod D.p) (p q : PrimeIdeal D.F) : Prop :=
  ∃ h : p ∉ g.support ∧ q ∉ g.support ∧ p ≠ q ∧ γ.1 ≠ 0 ∧ γ.2 ≠ 0,
    pairUpdate g p q γ ∈ lowShapes D H ∩ regularShapes Ks Is C₀ w H ∧
    ((shapeEquiv h).symm t ∈ fullLabels d H (pairUpdate g p q γ).support
        (pairUpdate g p q γ) zS ∧ (shapeEquiv h).symm t ∈ labelFilter H a ∧
      (shapeEquiv h).symm t' ∈ zeroExtendedDualTuples d H (pairUpdate g p q γ).support ∧
      B0198.Moment.IsFirstPair (logLevel H) (OffendingOn d H (pairUpdate g p q γ).support
        (pairUpdate g p q γ) Dstar ((shapeEquiv h).symm t) ((shapeEquiv h).symm t')) p q)

set_option linter.deprecated false in
theorem pairCondition_transport (d : LowDatum D) {H Dstar : ℝ}
    {Ks : List (IntermediateField D.F D.L)} {Is : List (ℝ → ℝ × ℝ)} {C₀ w : ℝ}
    {a : PrimeIdeal D.F → Residue D d.lattice 1 → Prop} {g : PrimeIdeal D.F →₀ ZMod D.p}
    {zS : Gal(D.L/D.F) → Residue D d.lattice 1 × ZMod D.p}
    {t : (↥g.support → Residue D d.lattice 1) × Residue D d.lattice 1 × Residue D d.lattice 1}
    {t' : (↥g.support → (Residue D d.lattice 1 →+ ZMod D.p)) ×
      (Residue D d.lattice 1 →+ ZMod D.p) × (Residue D d.lattice 1 →+ ZMod D.p)}
    {γ : ZMod D.p × ZMod D.p} {p q p' q' : PrimeIdeal D.F}
    (hpL : IsLargePrime H p) (hqL : IsLargePrime H q) (hp'L : IsLargePrime H p')
    (hq'L : IsLargePrime H q') (hcp : cellIndex H p' = cellIndex H p)
    (hcq : cellIndex H q' = cellIndex H q) (hpq' : p' ≠ q')
    (hrp : IsPairRow d a g.support t.2.1 t'.2.1 p')
    (hrq : IsPairRow d a g.support t.2.2 t'.2.2 q')
    (hsp : splitRecord Ks p' = splitRecord Ks p) (hsq : splitRecord Ks q' = splitRecord Ks q)
    (htp : tableRecord d g.support p' = tableRecord d g.support p)
    (htq : tableRecord d g.support q' = tableRecord d g.support q)
    (h : PairCondition d H Dstar Ks Is C₀ w a g zS t t' γ p q) :
    PairCondition d H Dstar Ks Is C₀ w a g zS t t' γ p' q' := by
  obtain ⟨⟨hp, hq, hpq, h1, h2⟩, ⟨hlow, hreg⟩, hfull, hfilt, hzero, hfirst⟩ := h
  have hp' : p' ∉ g.support := hrp.1
  have hq' : q' ∉ g.support := hrq.1
  have hS0 : (pairUpdate g p q γ).support = insert p (insert q g.support) :=
    support_pairUpdate h1 h2
  have hS1 : (pairUpdate g p' q' γ).support = insert p' (insert q' g.support) :=
    support_pairUpdate h1 h2
  have himg : (pairUpdate g p' q' γ).support =
      (pairUpdate g p q γ).support.image (pairMap p q p' q') := by
    rw [hS0, hS1, image_pairMap hp hq hpq]
  have himgS : (↑(pairUpdate g p' q' γ).support : Set (PrimeIdeal D.F)) =
      pairMap p q p' q' '' ↑(pairUpdate g p q γ).support := by
    rw [himg, Finset.coe_image]
  have hinj : Set.InjOn (pairMap p q p' q') ↑(pairUpdate g p q γ).support := by
    rw [hS0]
    exact pairMap_injOn hp hq hpq hp' hq' hpq'
  have hmem : ∀ x ∈ (pairUpdate g p q γ).support, x = p ∨ x = q ∨ x ∈ g.support :=
    fun x hx => mem_insert_insert_cases (by rw [← hS0]; exact hx)
  have hlargeF : ∀ x ∈ (pairUpdate g p q γ).support,
      IsLargePrime H (pairMap p q p' q' x) ↔ IsLargePrime H x := by
    intro x hx
    rcases hmem x hx with rfl | rfl | hxU
    · rw [pairMap_left]
      exact ⟨fun _ => hpL, fun _ => hp'L⟩
    · rw [pairMap_right hpq]
      exact ⟨fun _ => hqL, fun _ => hq'L⟩
    · rw [pairMap_of_mem hp hq hxU]
  have hsmallU : ∀ x ∈ (pairUpdate g p q γ).support, ¬ IsLargePrime H x → x ∈ g.support := by
    intro x hx hxL
    rcases hmem x hx with rfl | rfl | hxU
    · exact absurd hpL hxL
    · exact absurd hqL hxL
    · exact hxU
  have hsmallF : ∀ x ∈ (pairUpdate g p q γ).support, ¬ IsLargePrime H x →
      pairMap p q p' q' x = x := fun x hx hxL => pairMap_of_mem hp hq (hsmallU x hx hxL)
  have hcellF : ∀ x ∈ (pairUpdate g p q γ).support,
      cellIndex H (pairMap p q p' q' x) = cellIndex H x := by
    intro x hx
    rcases hmem x hx with rfl | rfl | hxU
    · rw [pairMap_left, hcp]
    · rw [pairMap_right hpq, hcq]
    · rw [pairMap_of_mem hp hq hxU]
  have hlogF : ∀ x ∈ (pairUpdate g p q γ).support,
      logLevel H (pairMap p q p' q' x) = logLevel H x := by
    intro x hx
    by_cases hxL : IsLargePrime H x
    · rw [logLevel_of_large ((hlargeF x hx).2 hxL), logLevel_of_large hxL, hcellF x hx]
    · rw [hsmallF x hx hxL]
  have hsplitF : ∀ x ∈ (pairUpdate g p q γ).support, ∀ K : IntermediateField D.F D.L,
      (K ∈ Ks ∨ ∃ d' : LowDatum D, K1 d' = K) →
      (IsSplitIn K (pairMap p q p' q' x) ↔ IsSplitIn K x) := by
    intro x hx K hK
    rcases hmem x hx with rfl | rfl | hxU
    · rw [pairMap_left]
      exact split_iff_of_splitRecord hsp hK
    · rw [pairMap_right hpq]
      exact split_iff_of_splitRecord hsq hK
    · rw [pairMap_of_mem hp hq hxU]
  have htabV : ∀ y ∈ (pairUpdate g p q γ).support, ∀ s ∈ g.support, ∀ (d' : LowDatum D)
      (v : Residue D d'.lattice 1),
      sectionV d' (pairMap p q p' q' y) v (selPhi D s) = sectionV d' y v (selPhi D s) := by
    intro y hy s hs d' v
    rcases hmem y hy with rfl | rfl | hyU
    · rw [pairMap_left]
      exact congrArg (fun r => (r ⟨s, hs⟩).1 d' v) htp
    · rw [pairMap_right hpq]
      exact congrArg (fun r => (r ⟨s, hs⟩).1 d' v) htq
    · rw [pairMap_of_mem hp hq hyU]
  have htabE : ∀ y ∈ (pairUpdate g p q γ).support, ∀ s ∈ g.support,
      ∀ m : Residue D d.lattice 1 × ZMod D.p, sectionExtended d (pairMap p q p' q' y) m
        (selPhi D s) = sectionExtended d y m (selPhi D s) := by
    intro y hy s hs m
    rcases hmem y hy with rfl | rfl | hyU
    · rw [pairMap_left]
      exact congrArg (fun r => (r ⟨s, hs⟩).2 m) htp
    · rw [pairMap_right hpq]
      exact congrArg (fun r => (r ⟨s, hs⟩).2 m) htq
    · rw [pairMap_of_mem hp hq hyU]
  have hG : ∀ x ∈ (pairUpdate g p q γ).support,
      pairUpdate g p' q' γ (pairMap p q p' q' x) = pairUpdate g p q γ x :=
    fun x hx => pairUpdate_pairMap g γ hp hq hpq hp' hq' hpq' (by rw [← hS0]; exact hx)
  have hS : ∀ x ∈ (pairUpdate g p q γ).support,
      extendPair g.support p' q' t (pairMap p q p' q' x) = extendPair g.support p q t x :=
    fun x hx => extendPair_pairMap hp hq hpq hp' hq' hpq' t (by rw [← hS0]; exact hx)
  have hΛ : ∀ x ∈ (pairUpdate g p q γ).support,
      extendPair g.support p' q' t' (pairMap p q p' q' x) = extendPair g.support p q t' x :=
    fun x hx => extendPair_pairMap hp hq hpq hp' hq' hpq' t' (by rw [← hS0]; exact hx)
  have hsm : ∀ x ∈ (↑(pairUpdate g p q γ).support : Set (PrimeIdeal D.F)),
      primeNorm x ≤ Real.exp (Real.log (Real.log H) ^ 8) → pairMap p q p' q' x = x :=
    fun x hx hxs => hsmallF x hx (not_lt.2 hxs)
  have hlg : ∀ x ∈ (↑(pairUpdate g p q γ).support : Set (PrimeIdeal D.F)),
      Real.exp (Real.log (Real.log H) ^ 8) < primeNorm x →
      Real.exp (Real.log (Real.log H) ^ 8) < primeNorm (pairMap p q p' q' x) ∧
        cellIndex H (pairMap p q p' q' x) = cellIndex H x :=
    fun x hx hxl => ⟨(hlargeF x hx).2 hxl, hcellF x hx⟩
  obtain ⟨hall, -, hlr, hsr⟩ := hlow
  have hlr' : RegularSet (lowFields D) lowIntervals (regConst D).1 (regConst D).2 H
      ↑(pairUpdate g p' q' γ).support := by
    rw [himgS]
    refine regularSet_image hinj hsm hlg (fun x hx K hK => hsplitF x hx K (Or.inr ?_)) hlr
    obtain ⟨d', -, e⟩ := List.mem_map.1 hK
    exact ⟨d', e⟩
  have hsr' : SmallRank D H ↑(pairUpdate g p' q' γ).support := by
    rw [himgS]
    exact smallRank_image hsm (fun x hx hxl => (hlg x hx hxl).1)
      (fun x hx _ d' => hsplitF x hx (K1 d') (Or.inr ⟨d', rfl⟩))
      (fun x hx _ s hs hss d' v => htabV x hx s (hsmallU s hs (not_lt.2 hss)) d' v) hsr
  refine ⟨⟨hp', hq', hpq', h1, h2⟩, ⟨⟨fun x hx => ?_, setNorm_le_of_regularSet hlr', hlr', hsr'⟩,
    ?_⟩, ?_, ?_, ?_, ?_⟩
  · rw [hS1] at hx
    rcases mem_insert_insert_cases hx with rfl | rfl | hxU
    · exact hrp.2.1
    · exact hrq.2.1
    · exact hall x (by rw [hS0]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hxU))
  · change RegularSet Ks Is C₀ w H ↑(pairUpdate g p' q' γ).support
    rw [himgS]
    exact regularSet_image hinj hsm hlg (fun x hx K hK => hsplitF x hx K (Or.inl hK)) hreg
  · rw [shapeEquiv_symm_eq] at hfull ⊢
    refine fullLabels_transport d H zS hinj himg hG hS hlargeF hsmallF (fun x hx => ?_)
      (fun y hy s hs hsL m => htabE y hy s (hsmallU s hs hsL) m) hfull
    rcases hmem x hx with rfl | rfl | hxU
    · rw [pairMap_left, extendPair_left]
      exact fun _ => hrp.2.2.1
    · rw [pairMap_right hpq, extendPair_right _ hpq]
      exact fun _ => hrq.2.2.1
    · rw [pairMap_of_mem hp hq hxU]
      exact id
  · rw [shapeEquiv_symm_eq] at hfilt ⊢
    refine labelFilter_transport H a himg hS hlargeF (fun x hx _ => ?_) hfilt
    rcases hmem x hx with rfl | rfl | hxU
    · rw [pairMap_left, extendPair_left]
      exact fun _ => hrp.2.2.2.1
    · rw [pairMap_right hpq, extendPair_right _ hpq]
      exact fun _ => hrq.2.2.2.1
    · rw [pairMap_of_mem hp hq hxU]
      exact id
  · rw [shapeEquiv_symm_eq] at hzero ⊢
    refine zeroExtended_transport d H himg hΛ (fun x hx => ?_) hzero
    rcases hmem x hx with rfl | rfl | hxU
    · rw [pairMap_left, extendPair_left, if_pos hp'L]
      exact fun _ => hrp.2.2.2.2
    · rw [pairMap_right hpq, extendPair_right _ hpq, if_pos hq'L]
      exact fun _ => hrq.2.2.2.2
    · rw [pairMap_of_mem hp hq hxU]
      exact id
  · rw [shapeEquiv_symm_eq, shapeEquiv_symm_eq] at hfirst ⊢
    have := isFirstPair_transport d H himg hG hS hΛ hlargeF hlogF hfirst
    rwa [pairMap_left, pairMap_right hpq] at this

end B0199.Moment.Main
