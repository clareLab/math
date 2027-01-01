module

public import B0199.Moment.Main.OffMatchingOn
public import B0198.RamifiedCharacters.Core.PairDeletionTerms

@[expose] public section

noncomputable section

namespace B0199.Moment.Main

open B0198.Arithmetic B0198.Twists B0199.Cyclic B0199.Moment NumberField

section Generic

variable {β M : Type} [DecidableEq β] [Zero M]

def pairUpdate (g : β →₀ M) (p q : β) (γ : M × M) : β →₀ M := (g.update q γ.2).update p γ.1

theorem support_pairUpdate {g : β →₀ M} {p q : β} {γ : M × M} (h1 : γ.1 ≠ 0) (h2 : γ.2 ≠ 0) :
    (pairUpdate g p q γ).support = insert p (insert q g.support) := by
  unfold pairUpdate
  rw [Finsupp.support_update_ne_zero _ _ h1, Finsupp.support_update_ne_zero _ _ h2]

set_option linter.deprecated false in
theorem pairUpdate_apply_left (g : β →₀ M) (p q : β) (γ : M × M) :
    pairUpdate g p q γ p = γ.1 := by
  unfold pairUpdate
  rw [Finsupp.update_apply, if_pos rfl]

set_option linter.deprecated false in
theorem pairUpdate_apply_right (g : β →₀ M) {p q : β} (hpq : p ≠ q) (γ : M × M) :
    pairUpdate g p q γ q = γ.2 := by
  unfold pairUpdate
  rw [Finsupp.update_apply, if_neg (Ne.symm hpq), Finsupp.update_apply, if_pos rfl]

set_option linter.deprecated false in
theorem pairUpdate_apply_of_ne (g : β →₀ M) {p q x : β} (hp : x ≠ p) (hq : x ≠ q)
    (γ : M × M) : pairUpdate g p q γ x = g x := by
  unfold pairUpdate
  rw [Finsupp.update_apply, if_neg hp, Finsupp.update_apply, if_neg hq]

theorem pairUpdate_erase {g : β →₀ M} {p q : β} (hpq : p ≠ q) :
    pairUpdate ((g.erase p).erase q) p q (g p, g q) = g := by
  ext x
  by_cases hxp : x = p
  · subst hxp
    exact pairUpdate_apply_left _ _ _ _
  · by_cases hxq : x = q
    · subst hxq
      exact pairUpdate_apply_right _ hpq _
    · rw [pairUpdate_apply_of_ne _ hxp hxq, Finsupp.erase_ne hxq, Finsupp.erase_ne hxp]

theorem erase_pairUpdate {g : β →₀ M} {p q : β} (hp : p ∉ g.support) (hq : q ∉ g.support)
    (hpq : p ≠ q) (γ : M × M) : ((pairUpdate g p q γ).erase p).erase q = g := by
  ext x
  by_cases hxq : x = q
  · subst hxq
    rw [Finsupp.erase_same]
    exact (Finsupp.notMem_support_iff.1 hq).symm
  · rw [Finsupp.erase_ne hxq]
    by_cases hxp : x = p
    · subst hxp
      rw [Finsupp.erase_same]
      exact (Finsupp.notMem_support_iff.1 hp).symm
    · rw [Finsupp.erase_ne hxp, pairUpdate_apply_of_ne _ hxp hxq]

def shapesAfterDeletion [DecidableEq M] (𝒢 : Finset (β →₀ M)) : Finset (β →₀ M) :=
  ((𝒢.sigma fun g => g.support ×ˢ g.support).filter (fun x => x.2.1 ≠ x.2.2)).image
    (fun x => (x.1.erase x.2.1).erase x.2.2)

theorem erase_mem_shapesAfterDeletion [DecidableEq M] {𝒢 : Finset (β →₀ M)} {g : β →₀ M} {p q : β}
    (hg : g ∈ 𝒢) (hp : p ∈ g.support) (hq : q ∈ g.support) (hpq : p ≠ q) :
    (g.erase p).erase q ∈ shapesAfterDeletion 𝒢 :=
  Finset.mem_image.2 ⟨⟨g, p, q⟩, Finset.mem_filter.2 ⟨Finset.mem_sigma.2 ⟨hg,
    Finset.mem_product.2 ⟨hp, hq⟩⟩, hpq⟩, rfl⟩

theorem abs_sum_pairs_le_shapes [Fintype M] [DecidableEq M] (𝒢 : Finset (β →₀ M))
    (G : (β →₀ M) → β → β → ℝ) :
    |∑ g ∈ 𝒢, ∑ p ∈ g.support, ∑ q ∈ g.support.erase p, G g p q| ≤
      ∑ g' ∈ shapesAfterDeletion 𝒢, ∑ γ : M × M,
        |∑ p ∈ 𝒢.biUnion Finsupp.support, ∑ q ∈ 𝒢.biUnion Finsupp.support,
          if p ∉ g'.support ∧ q ∉ g'.support ∧ p ≠ q ∧ γ.1 ≠ 0 ∧ γ.2 ≠ 0 ∧
            pairUpdate g' p q γ ∈ 𝒢 then G (pairUpdate g' p q γ) p q else 0| := by
  set T := (𝒢.sigma fun g => g.support ×ˢ g.support).filter (fun x => x.2.1 ≠ x.2.2)
  have e1 : ∑ g ∈ 𝒢, ∑ p ∈ g.support, ∑ q ∈ g.support.erase p, G g p q =
      ∑ x ∈ T, G x.1 x.2.1 x.2.2 := by
    rw [Finset.sum_filter, Finset.sum_sigma]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext q
    rw [Finset.mem_filter, Finset.mem_erase]
    exact ⟨fun h => ⟨h.2, Ne.symm h.1⟩, fun h => ⟨Ne.symm h.2, h.1⟩⟩
  rw [e1]
  let key : (Σ _ : β →₀ M, β × β) → (β →₀ M) × (M × M) :=
    fun x => ((x.1.erase x.2.1).erase x.2.2, (x.1 x.2.1, x.1 x.2.2))
  have hmem : ∀ x ∈ T, (key x).1 ∈ shapesAfterDeletion 𝒢 := by
    rintro ⟨g, p, q⟩ hx
    obtain ⟨hT, hpq⟩ := Finset.mem_filter.1 hx
    obtain ⟨hg, hpq'⟩ := Finset.mem_sigma.1 hT
    obtain ⟨hp, hq⟩ := Finset.mem_product.1 hpq'
    exact erase_mem_shapesAfterDeletion hg hp hq hpq
  rw [← Finset.sum_fiberwise_of_maps_to (g := key) (t := shapesAfterDeletion 𝒢 ×ˢ Finset.univ)
    (fun x hx => Finset.mem_product.2 ⟨hmem x hx, Finset.mem_univ _⟩),
    Finset.sum_product]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun g' _ =>
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun γ _ => le_of_eq ?_))
  congr 1
  rw [← Finset.sum_product', ← Finset.sum_filter]
  refine Finset.sum_nbij' (fun x => (x.2.1, x.2.2))
    (fun y => ⟨pairUpdate g' y.1 y.2 γ, y.1, y.2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨g, p, q⟩ hx
    obtain ⟨hx1, hx2⟩ := Finset.mem_filter.1 hx
    obtain ⟨hT, hpq⟩ := Finset.mem_filter.1 hx1
    obtain ⟨hg, hpq'⟩ := Finset.mem_sigma.1 hT
    obtain ⟨hp, hq⟩ := Finset.mem_product.1 hpq'
    have hpq0 : p ≠ q := hpq
    obtain ⟨e1, e2⟩ := Prod.mk.inj hx2
    subst e1 e2
    refine Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨Finset.mem_biUnion.2 ⟨g, hg, hp⟩,
      Finset.mem_biUnion.2 ⟨g, hg, hq⟩⟩, ?_, ?_, hpq0, Finsupp.mem_support_iff.1 hp,
      Finsupp.mem_support_iff.1 hq, ?_⟩
    · intro h
      rw [Finsupp.support_erase, Finsupp.support_erase] at h
      exact (Finset.mem_erase.1 (Finset.mem_erase.1 h).2).1 rfl
    · intro h
      rw [Finsupp.support_erase] at h
      exact (Finset.mem_erase.1 h).1 rfl
    · change pairUpdate ((g.erase p).erase q) p q (g p, g q) ∈ 𝒢
      rw [pairUpdate_erase hpq0]
      exact hg
  · rintro ⟨p, q⟩ hy
    obtain ⟨-, hp, hq, hpq, h1, h2, hG⟩ := Finset.mem_filter.1 hy
    have hs := support_pairUpdate (g := g') (p := p) (q := q) h1 h2
    refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_sigma.2 ⟨hG,
      Finset.mem_product.2 ⟨?_, ?_⟩⟩, hpq⟩, ?_⟩
    · rw [hs]
      exact Finset.mem_insert_self _ _
    · rw [hs]
      exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    · change (((pairUpdate g' p q γ).erase p).erase q,
        (pairUpdate g' p q γ p, pairUpdate g' p q γ q)) = (g', γ)
      rw [erase_pairUpdate hp hq hpq, pairUpdate_apply_left, pairUpdate_apply_right _ hpq]
  · rintro ⟨g, p, q⟩ hx
    obtain ⟨hx1, hx2⟩ := Finset.mem_filter.1 hx
    obtain ⟨-, hpq⟩ := Finset.mem_filter.1 hx1
    obtain ⟨e1, e2⟩ := Prod.mk.inj hx2
    subst e1 e2
    change (⟨pairUpdate ((g.erase p).erase q) p q (g p, g q), p, q⟩ :
      Σ _ : β →₀ M, β × β) = ⟨g, p, q⟩
    rw [pairUpdate_erase hpq]
  · rintro ⟨p, q⟩ _
    rfl
  · rintro ⟨g, p, q⟩ hx
    obtain ⟨hx1, hx2⟩ := Finset.mem_filter.1 hx
    obtain ⟨-, hpq⟩ := Finset.mem_filter.1 hx1
    obtain ⟨e1, e2⟩ := Prod.mk.inj hx2
    subst e1 e2
    change G g p q = G (pairUpdate ((g.erase p).erase q) p q (g p, g q)) p q
    rw [pairUpdate_erase hpq]

def shapeEquiv {α : Type} {g : β →₀ M} {p q : β} {γ : M × M}
    (h : p ∉ g.support ∧ q ∉ g.support ∧ p ≠ q ∧ γ.1 ≠ 0 ∧ γ.2 ≠ 0) :
    (↥(pairUpdate g p q γ).support → α) ≃ (↥g.support → α) × α × α :=
  (Equiv.arrowCongr (Equiv.subtypeEquivRight fun x =>
      Iff.of_eq (congrArg (x ∈ ·) (support_pairUpdate h.2.2.2.1 h.2.2.2.2)))
    (Equiv.refl α)).trans (B0198.Moment.insertPairEquiv g.support h.1 h.2.1 h.2.2.1)

theorem sum_sum_sum_eq_sum_product {α ι κ : Type} [Fintype ι] [Fintype κ] (s : Finset α)
    (f : α → ι → κ → ℝ) :
    ∑ a ∈ s, ∑ b, ∑ c, f a b c =
      ∑ u ∈ s ×ˢ (Finset.univ ×ˢ Finset.univ), f u.1 u.2.1 u.2.2 := by
  rw [Finset.sum_product]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_product]

end Generic

variable {D : Datum}

open scoped Classical in
def pairDeletionTerm (d : LowDatum D) (H Dstar : ℝ) (Ks : List (IntermediateField D.F D.L))
    (Is : List (ℝ → ℝ × ℝ)) (C₀ w : ℝ) (a : PrimeIdeal D.F → Residue D d.lattice 1 → Prop)
    (g : PrimeIdeal D.F →₀ ZMod D.p) (zS : Gal(D.L/D.F) → Residue D d.lattice 1 × ZMod D.p)
    (t : (↥g.support → Residue D d.lattice 1) × Residue D d.lattice 1 × Residue D d.lattice 1)
    (t' : (↥g.support → (Residue D d.lattice 1 →+ ZMod D.p)) ×
      (Residue D d.lattice 1 →+ ZMod D.p) × (Residue D d.lattice 1 →+ ZMod D.p))
    (γ : ZMod D.p × ZMod D.p) (p q : PrimeIdeal D.F) : ℝ :=
  if h : p ∉ g.support ∧ q ∉ g.support ∧ p ≠ q ∧ γ.1 ≠ 0 ∧ γ.2 ≠ 0 then
    if pairUpdate g p q γ ∈ lowShapes D H ∩ regularShapes Ks Is C₀ w H then
      (if (shapeEquiv h).symm t ∈ fullLabels d H (pairUpdate g p q γ).support
            (pairUpdate g p q γ) zS ∧ (shapeEquiv h).symm t ∈ labelFilter H a ∧
          (shapeEquiv h).symm t' ∈ zeroExtendedDualTuples d H (pairUpdate g p q γ).support ∧
          B0198.Moment.IsFirstPair (logLevel H) (OffendingOn d H (pairUpdate g p q γ).support
            (pairUpdate g p q γ) Dstar ((shapeEquiv h).symm t) ((shapeEquiv h).symm t')) p q then
        (ZMod.stdAddChar (∑ x, (shapeEquiv h).symm t' x
          (secondValue d (pairUpdate g p q γ) zS x ((shapeEquiv h).symm t))) : ℂ).re
        else 0) /
        ∏ i : LargePosition H (pairUpdate g p q γ).support, (kernelCard d i.1.1 : ℝ)
    else 0
  else 0

open scoped Classical in
def shapePairTerm (d : LowDatum D) (H Dstar : ℝ)
    (a : PrimeIdeal D.F → Residue D d.lattice 1 → Prop)
    (Zf : Finset (Gal(D.L/D.F) → Residue D d.lattice 1 × ZMod D.p))
    (g : PrimeIdeal D.F →₀ ZMod D.p) (p q : PrimeIdeal D.F) : ℝ :=
  ∑ zS ∈ Zf, firstPairTerm d H g.support g Dstar a zS p q /
    ∏ i : LargePosition H g.support, (kernelCard d i.1.1 : ℝ)

set_option linter.deprecated false in
open scoped Classical in
theorem firstPairTerm_eq_sum_univ (d : LowDatum D) (H Dstar : ℝ)
    (P : Finset (PrimeIdeal D.F)) (γ : PrimeIdeal D.F → ZMod D.p)
    (a : PrimeIdeal D.F → Residue D d.lattice 1 → Prop)
    (zS : Gal(D.L/D.F) → Residue D d.lattice 1 × ZMod D.p) (p q : PrimeIdeal D.F) :
    firstPairTerm d H P γ Dstar a zS p q =
      ∑ s : P → Residue D d.lattice 1, ∑ l : P → (Residue D d.lattice 1 →+ ZMod D.p),
        if s ∈ fullLabels d H P γ zS ∧ s ∈ labelFilter H a ∧ l ∈ zeroExtendedDualTuples d H P ∧
            B0198.Moment.IsFirstPair (logLevel H) (OffendingOn d H P γ Dstar s l) p q then
          (ZMod.stdAddChar (∑ x, l x (secondValue d γ zS x s)) : ℂ).re else 0 := by
  unfold firstPairTerm
  rw [Finset.sum_filter]
  symm
  rw [← Finset.sum_subset (Finset.subset_univ (Set.toFinite (fullLabels d H P γ zS)).toFinset)
    (fun s _ hs => ?_)]
  · refine Finset.sum_congr rfl fun s hs => ?_
    have hs' := (Set.Finite.mem_toFinset _).1 hs
    by_cases h1 : s ∈ labelFilter H a
    · rw [if_pos h1, Finset.sum_filter,
        ← Finset.sum_subset (Finset.subset_univ (zeroExtendedDualTuples d H P)) (fun l _ hl => ?_)]
      · refine Finset.sum_congr rfl fun l hl => ?_
        by_cases hc : B0198.Moment.IsFirstPair (logLevel H) (OffendingOn d H P γ Dstar s l) p q
        · rw [if_pos hc, if_pos ⟨hs', h1, hl, hc⟩]
        · rw [if_neg hc, if_neg fun h => hc h.2.2.2]
      · exact if_neg fun h => hl h.2.2.1
    · rw [if_neg h1]
      exact Finset.sum_eq_zero fun l _ => if_neg fun h => h1 h.2.1
  · exact Finset.sum_eq_zero fun l _ => if_neg fun h => hs ((Set.Finite.mem_toFinset _).2 h.1)

set_option linter.deprecated false in
open scoped Classical in
theorem pairTerm_eq_sum_pairDeletionTerm (d : LowDatum D) (H Dstar : ℝ)
    (Ks : List (IntermediateField D.F D.L)) (Is : List (ℝ → ℝ × ℝ)) (C₀ w : ℝ)
    (a : PrimeIdeal D.F → Residue D d.lattice 1 → Prop)
    (Zf : Finset (Gal(D.L/D.F) → Residue D d.lattice 1 × ZMod D.p))
    (𝒢 : Finset (PrimeIdeal D.F →₀ ZMod D.p))
    (h𝒢 : ∀ g, g ∈ 𝒢 ↔ g ∈ lowShapes D H ∩ regularShapes Ks Is C₀ w H)
    (g : PrimeIdeal D.F →₀ ZMod D.p) (γ : ZMod D.p × ZMod D.p) (p q : PrimeIdeal D.F) :
    (if p ∉ g.support ∧ q ∉ g.support ∧ p ≠ q ∧ γ.1 ≠ 0 ∧ γ.2 ≠ 0 ∧
        pairUpdate g p q γ ∈ 𝒢 then shapePairTerm d H Dstar a Zf (pairUpdate g p q γ) p q
      else 0) =
      ∑ zS ∈ Zf, ∑ t : (↥g.support → Residue D d.lattice 1) × Residue D d.lattice 1 ×
          Residue D d.lattice 1,
        ∑ t' : (↥g.support → (Residue D d.lattice 1 →+ ZMod D.p)) ×
            (Residue D d.lattice 1 →+ ZMod D.p) × (Residue D d.lattice 1 →+ ZMod D.p),
          pairDeletionTerm d H Dstar Ks Is C₀ w a g zS t t' γ p q := by
  by_cases h : p ∉ g.support ∧ q ∉ g.support ∧ p ≠ q ∧ γ.1 ≠ 0 ∧ γ.2 ≠ 0
  · by_cases hG : pairUpdate g p q γ ∈ lowShapes D H ∩ regularShapes Ks Is C₀ w H
    · rw [if_pos ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2, (h𝒢 _).2 hG⟩]
      unfold shapePairTerm
      refine Finset.sum_congr rfl fun zS _ => ?_
      rw [firstPairTerm_eq_sum_univ, Finset.sum_div,
        ← (shapeEquiv (α := Residue D d.lattice 1) h).symm.sum_comp]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.sum_div,
        ← (shapeEquiv (α := Residue D d.lattice 1 →+ ZMod D.p) h).symm.sum_comp]
      refine Finset.sum_congr rfl fun t' _ => ?_
      unfold pairDeletionTerm
      rw [dif_pos h, if_pos hG]
    · rw [if_neg fun hc => hG ((h𝒢 _).1 hc.2.2.2.2.2)]
      symm
      refine Finset.sum_eq_zero fun zS _ => Finset.sum_eq_zero fun t _ =>
        Finset.sum_eq_zero fun t' _ => ?_
      unfold pairDeletionTerm
      rw [dif_pos h, if_neg hG]
  · rw [if_neg fun hc => h ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1⟩]
    symm
    refine Finset.sum_eq_zero fun zS _ => Finset.sum_eq_zero fun t _ =>
      Finset.sum_eq_zero fun t' _ => ?_
    unfold pairDeletionTerm
    rw [dif_neg h]

open scoped Classical in
theorem abs_sum_shapePairTerm_le (d : LowDatum D) (H Dstar : ℝ)
    (Ks : List (IntermediateField D.F D.L)) (Is : List (ℝ → ℝ × ℝ)) (C₀ w : ℝ)
    (a : PrimeIdeal D.F → Residue D d.lattice 1 → Prop)
    (Zf : Finset (Gal(D.L/D.F) → Residue D d.lattice 1 × ZMod D.p))
    (𝒢 : Finset (PrimeIdeal D.F →₀ ZMod D.p))
    (h𝒢 : ∀ g, g ∈ 𝒢 ↔ g ∈ lowShapes D H ∩ regularShapes Ks Is C₀ w H) :
    |∑ g ∈ 𝒢, ∑ p ∈ g.support, ∑ q ∈ g.support.erase p,
        shapePairTerm d H Dstar a Zf g p q| ≤
      ∑ g ∈ shapesAfterDeletion 𝒢, ∑ γ : ZMod D.p × ZMod D.p, ∑ zS ∈ Zf,
        ∑ t : (↥g.support → Residue D d.lattice 1) × Residue D d.lattice 1 ×
          Residue D d.lattice 1,
        ∑ t' : (↥g.support → (Residue D d.lattice 1 →+ ZMod D.p)) ×
            (Residue D d.lattice 1 →+ ZMod D.p) × (Residue D d.lattice 1 →+ ZMod D.p),
          |∑ p ∈ 𝒢.biUnion Finsupp.support, ∑ q ∈ 𝒢.biUnion Finsupp.support,
            pairDeletionTerm d H Dstar Ks Is C₀ w a g zS t t' γ p q| := by
  refine (abs_sum_pairs_le_shapes 𝒢 _).trans (Finset.sum_le_sum fun g _ =>
    Finset.sum_le_sum fun γ _ => ?_)
  have e : ∀ p q : PrimeIdeal D.F,
      (if p ∉ g.support ∧ q ∉ g.support ∧ p ≠ q ∧ γ.1 ≠ 0 ∧ γ.2 ≠ 0 ∧
          pairUpdate g p q γ ∈ 𝒢 then shapePairTerm d H Dstar a Zf (pairUpdate g p q γ) p q
        else 0) =
      ∑ u ∈ Zf ×ˢ (Finset.univ ×ˢ Finset.univ),
        pairDeletionTerm d H Dstar Ks Is C₀ w a g u.1 u.2.1 u.2.2 γ p q := fun p q => by
    rw [pairTerm_eq_sum_pairDeletionTerm d H Dstar Ks Is C₀ w a Zf 𝒢 h𝒢 g γ p q,
      sum_sum_sum_eq_sum_product]
  rw [Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => e p q,
    sum_sum_sum_eq_sum_product]
  exact B0198.Moment.abs_sum_sum_sum_le _ _ _ _

end B0199.Moment.Main
