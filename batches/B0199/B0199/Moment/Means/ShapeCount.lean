module

public import B0199.Moment.Means.ShapeGrid
public import B0199.Moment.Means.TripleCount
public import B0199.Moment.Means.UniverseWeight
public import B0199.Moment.Means.KappaBound

@[expose] public section

noncomputable section

namespace B0199.Moment.Means

open B0198.Arithmetic B0198.Twists B0199.Cyclic B0199.Moment B0199.Moment.Cube B0198.Sums
open NumberField Filter Topology

variable {D : Datum} {d : LowDatum D} {m : ℕ}

theorem prod_get_eq {α : Type} (f : α → ℝ) (l : List α) :
    ∏ k : Fin l.length, f (l.get k) = (l.map f).prod := by
  calc ∏ k : Fin l.length, f (l.get k) = (List.ofFn fun k => f (l.get k)).prod :=
        List.prod_ofFn.symm
    _ = ((List.ofFn l.get).map f).prod := by rw [List.map_ofFn]; rfl
    _ = (l.map f).prod := by rw [List.ofFn_get]

def gridWeight (D : Datum) (H : ℝ) (σ : GridShape D m) : ℝ :=
  (σ.2.map fun x => (gridSize D H x.1 : ℝ)).prod

def IsGoodShape (H : ℝ) (R : ℕ) (fr : Shape D d m) : Prop :=
  fr.H = H ∧ fr.R = R ∧ ∃ t, fr.IsAdmissible t ∧
    fr.twistAt t ∈ charSample D.p D.L (enlargedSet D) H ∧
    Arith.RegularP D.p (enlargedSet D) (levelFields D m) (windowList m) (regConstK D m).1
      (regConstK D m).2 H (fr.twistAt t)

theorem fibre_shapes_card_le {E' : ℕ}
    (hCFE : ∀ (h : Finset (PrimeIdeal D.F)) (γ : PrimeIdeal D.F → ZMod D.p),
      {χ : PChar D.p D.F D.L | supportSet D.p D.L (enlargedSet D) χ = ↑h ∧
        ∀ q ∈ h, Multiplicative.toAdd (χ.1 (selTau D q)) = γ q}.encard ≤ E')
    (htame : Local.TameGeneratorP) (hES : Arith.EnlargedSetSpec)
    (hsec : ∀ (D : Datum) (d : LowDatum D), IsSectionData d (sectionData d)) {H : ℝ} {R : ℕ}
    (σ : GridShape D m) (ι : Position m → ℕ) (F : Finset (Shape D d m))
    (hF : ∀ fr ∈ F, ∃ (t : ActiveTuple m D.F) (x : List (PrimeIdeal D.F)), fr.H = H ∧
      fr.R = R ∧ fr.IsAdmissible t ∧ IsShapeGrid H fr t σ x ι) :
    (F.card : ℝ) ≤ E' * ∏ k, ((activeChoices H σ ι k).card : ℝ) := by
  classical
  have hF' : ∀ fr : F, ∃ p : ActiveTuple m D.F × List (PrimeIdeal D.F), fr.1.H = H ∧
      fr.1.R = R ∧ fr.1.IsAdmissible p.1 ∧ IsShapeGrid H fr.1 p.1 σ p.2 ι := by
    intro fr
    obtain ⟨t, x, h⟩ := hF fr.1 fr.2
    exact ⟨(t, x), h⟩
  choose dat hdat using hF'
  let y : F → Fin σ.2.length → Option (PrimeIdeal D.F) := fun fr => activeOff σ ι (dat fr).2
  have hcardF : F.card = (Finset.univ : Finset F).card := by
    rw [Finset.card_univ, Fintype.card_coe]
  have hfib : ∀ a ∈ (Finset.univ : Finset F).image y,
      ((Finset.univ : Finset F).filter fun fr => y fr = a).card ≤ E' := by
    intro a _
    set S := {χ : PChar D.p D.F D.L | supportSet D.p D.L (enlargedSet D) χ =
      ↑(inactiveOf σ a) ∧ ∀ q ∈ inactiveOf σ a,
        Multiplicative.toAdd (χ.1 (selTau D q)) = coordOf σ a q}
    have hfin : S.Finite := Set.finite_of_encard_le_coe (hCFE _ _)
    have hin : ∀ fr : F, y fr = a → fr.1.inactive = inactiveOf σ a := by
      intro fr hfr
      obtain ⟨hH, -, ha, hd⟩ := hdat fr
      rw [← hfr]
      exact inactive_eq_inactiveOf htame hES hsec hH ha hd
    have hmaps : ∀ fr ∈ (Finset.univ : Finset F).filter (fun fr => y fr = a),
        fr.1.base ∈ hfin.toFinset := by
      intro fr hfr
      have hya := (Finset.mem_filter.1 hfr).2
      obtain ⟨hH, -, ha, hd⟩ := hdat fr
      rw [Set.Finite.mem_toFinset]
      refine ⟨by rw [ha.2.2.2, hin fr hya], fun q hq => ?_⟩
      rw [← hin fr hya] at hq
      rw [← hya]
      exact base_coord htame hES hsec hH ha hd q hq
    have hinj : Set.InjOn (fun fr : F => fr.1.base)
        ↑((Finset.univ : Finset F).filter fun fr => y fr = a) := by
      intro fr hfr fr' hfr' hb
      have hya := (Finset.mem_filter.1 hfr).2
      have hya' := (Finset.mem_filter.1 hfr').2
      obtain ⟨hH, hR, ha, hd⟩ := hdat fr
      obtain ⟨hH', hR', ha', hd'⟩ := hdat fr'
      apply Subtype.ext
      refine shape_eq_of_fields (hH.trans hH'.symm) (hR.trans hR'.symm) (fun s => ?_)
        ((hin fr hya).trans (hin fr' hya').symm) hb
      have e1 := record_eq_recordOf htame hES hsec hH ha hd s
      have e2 := record_eq_recordOf htame hES hsec hH' ha' hd' s
      exact Option.some_injective _ (e1.symm.trans e2)
    calc ((Finset.univ : Finset F).filter fun fr => y fr = a).card
        ≤ hfin.toFinset.card := Finset.card_le_card_of_injOn _ hmaps hinj
      _ = S.ncard := (Set.ncard_eq_toFinset_card S hfin).symm
      _ ≤ E' := by
        have h1 := hCFE (inactiveOf σ a) (coordOf σ a)
        rw [← hfin.cast_ncard_eq] at h1
        exact_mod_cast h1
  have himg : (Finset.univ : Finset F).image y ⊆ Fintype.piFinset (activeChoices H σ ι) := by
    intro a ha
    obtain ⟨fr, -, rfl⟩ := Finset.mem_image.1 ha
    exact activeOff_mem (hdat fr).2.2.2
  have h1 := Finset.card_le_mul_card_image (Finset.univ : Finset F) E' hfib
  have h2 := Finset.card_le_card himg
  rw [Fintype.card_piFinset] at h2
  rw [hcardF]
  calc ((Finset.univ : Finset F).card : ℝ) ≤ E' * ((Finset.univ : Finset F).image y).card := by
        exact_mod_cast h1
    _ ≤ E' * ∏ k, ((activeChoices H σ ι k).card : ℝ) := by
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        exact_mod_cast h2

theorem prod_compl_image {n : ℕ} {ι : Position m → Fin n} (hι : Function.Injective ι)
    (f : Fin n → ℝ) :
    (∏ k, (if k ∈ Finset.univ.image ι then 1 else f k)) * ∏ s, f (ι s) = ∏ k, f k := by
  classical
  rw [← Finset.prod_image (s := Finset.univ) (g := ι) (f := f) fun a _ b _ h => hι h,
    ← Finset.prod_mul_prod_compl (Finset.univ.image ι) f,
    mul_comm (∏ k ∈ Finset.univ.image ι, f k), Finset.prod_ite, Finset.prod_const_one, one_mul]
  congr 1
  refine Finset.prod_congr ?_ fun _ _ => rfl
  ext k
  simp

theorem shapes_sum_le {C : ℝ} {E E' : ℕ} {H : ℝ} (hG : GridFacts D m C E H)
    (hCFE : ∀ (h : Finset (PrimeIdeal D.F)) (γ : PrimeIdeal D.F → ZMod D.p),
      {χ : PChar D.p D.F D.L | supportSet D.p D.L (enlargedSet D) χ = ↑h ∧
        ∀ q ∈ h, Multiplicative.toAdd (χ.1 (selTau D q)) = γ q}.encard ≤ E')
    (htame : Local.TameGeneratorP) (hES : Arith.EnlargedSetSpec)
    (hsec : ∀ (D : Datum) (d : LowDatum D), IsSectionData d (sectionData d)) (hm : 3 ≤ m)
    (hb : 0 ≤ gridB H) (hC₀ : 0 < (regConstK D m).1) {R : ℕ} (Sh : Finset (Shape D d m))
    (hSh : ∀ fr ∈ Sh, IsGoodShape H R fr) :
    ∑ fr ∈ Sh, paddedCard fr ≤
      E' * ((regConstK D m).1 * gridB H) ^ m * (H * Real.exp (C * gridB H ^ 3)) := by
  classical
  have hdata : ∀ fr : Sh, ∃ p : GridShape D m × List (PrimeIdeal D.F) × (Position m → ℕ) ×
      ActiveTuple m D.F, fr.1.IsAdmissible p.2.2.2 ∧
        IsShapeGrid H fr.1 p.2.2.2 p.1 p.2.1 p.2.2.1 := by
    intro fr
    obtain ⟨hH, -, t, ha, hs, hr⟩ := hSh fr.1 fr.2
    obtain ⟨σ, x, ι, hd⟩ := exists_shapeGrid hG htame hES hsec ha hH hs hr
    exact ⟨(σ, x, ι, t), ha, hd⟩
  choose dat hdat using hdata
  let key : Sh → GridShape D m × (Position m → ℕ) := fun fr => ((dat fr).1, (dat fr).2.2.1)
  set K := (Finset.univ : Finset Sh).image key with hK
  have hG0 : ∀ σ : GridShape D m, 0 ≤ gridWeight D H σ := fun σ => List.prod_nonneg fun a ha => by
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 ha
    exact_mod_cast (zero_le_one.trans (gridSize_pos D H x.1))
  have hKdata : ∀ κ ∈ K, ∃ fr : Sh, key fr = κ := fun κ hκ => by
    obtain ⟨fr, -, h⟩ := Finset.mem_image.1 hκ
    exact ⟨fr, h⟩
  have hKfacts : ∀ κ ∈ K, GridRegular D m H κ.1 ∧ ∀ s, κ.2 s < κ.1.2.length := by
    intro κ hκ
    obtain ⟨fr, rfl⟩ := hKdata κ hκ
    obtain ⟨-, hd⟩ := hdat fr
    obtain ⟨hreg, hx, -, hι⟩ := hd
    refine ⟨hreg, fun s => ?_⟩
    show (dat fr).2.2.1 s < (dat fr).1.2.length
    rw [← hx.2.length_eq]
    exact (List.getElem?_eq_some_iff.1 (hι s)).1
  have step1 : ∑ fr ∈ Sh, paddedCard fr =
      ∑ κ ∈ K, ∑ fr ∈ (Finset.univ : Finset Sh).filter (fun fr => key fr = κ), paddedCard fr.1 := by
    rw [← Finset.sum_coe_sort Sh]
    exact (Finset.sum_fiberwise_of_maps_to
      (fun fr _ => Finset.mem_image_of_mem key (Finset.mem_univ fr)) _).symm
  have step2 : ∀ κ ∈ K, ∑ fr ∈ (Finset.univ : Finset Sh).filter (fun fr => key fr = κ),
      paddedCard fr.1 ≤ E' * gridWeight D H κ.1 := by
    intro κ hκ
    obtain ⟨-, hlt⟩ := hKfacts κ hκ
    obtain ⟨fr₀, hfr₀⟩ := hKdata κ hκ
    obtain ⟨σ, ι⟩ := κ
    have hι : Function.Injective ι := by
      obtain ⟨ha₀, hd₀⟩ := hdat fr₀
      have hσ : (dat fr₀).1 = σ := congrArg Prod.fst hfr₀
      have hι₀ : (dat fr₀).2.2.1 = ι := congrArg Prod.snd hfr₀
      rw [hσ, hι₀] at hd₀
      intro s s' e
      have h1 := hd₀.2.2.2 s
      have h2 := hd₀.2.2.2 s'
      rw [e, h2] at h1
      exact tuple_injective ha₀ (Option.some_injective _ h1).symm
    let ι' : Position m → Fin σ.2.length := fun s => ⟨ι s, hlt s⟩
    have hι' : Function.Injective ι' := fun s s' e => hι (congrArg Fin.val e)
    let P : ℝ := ∏ s, (gridSize D H (recordOf σ ι s).1 : ℝ)
    have hrec : ∀ s, recordOf σ ι s = σ.2.get (ι' s) := by
      intro s
      rw [recordOf, List.getElem?_eq_getElem (hlt s), Option.getD_some, List.get_eq_getElem]
    have hPeq : P = ∏ s, (gridSize D H (σ.2.get (ι' s)).1 : ℝ) :=
      Finset.prod_congr rfl fun s _ => by rw [hrec s]
    set Fib := (Finset.univ : Finset Sh).filter (fun fr => key fr = (σ, ι)) with hFib
    have hfr : ∀ fr ∈ Fib, (dat fr).1 = σ ∧ (dat fr).2.2.1 = ι := fun fr hfr => by
      have hk : key fr = (σ, ι) := (Finset.mem_filter.1 hfr).2
      exact ⟨congrArg Prod.fst hk, congrArg Prod.snd hk⟩
    have hpad : ∀ fr ∈ Fib, paddedCard fr.1 = P := by
      intro fr hf
      obtain ⟨ha, hd⟩ := hdat fr
      obtain ⟨hσ, hι₁⟩ := hfr fr hf
      rw [hσ, hι₁] at hd
      obtain ⟨hH, -, -⟩ := hSh fr.1 fr.2
      rw [paddedCard_eq]
      refine Finset.prod_congr rfl fun s _ => ?_
      rw [paddedLength_eq, hH, recordOf, record_eq_recordOf htame hES hsec hH ha hd s,
        Option.getD_some]
    rw [Finset.sum_congr rfl hpad, Finset.sum_const, nsmul_eq_mul]
    have hcard := fibre_shapes_card_le (R := R) hCFE htame hES hsec σ ι
      (Fib.map (Function.Embedding.subtype _)) (by
        intro fr hf
        obtain ⟨fr', hf', rfl⟩ := Finset.mem_map.1 hf
        obtain ⟨ha, hd⟩ := hdat fr'
        obtain ⟨hσ, hι₁⟩ := hfr fr' hf'
        rw [hσ, hι₁] at hd
        obtain ⟨hH, hR, -⟩ := hSh fr'.1 fr'.2
        exact ⟨_, _, hH, hR, ha, hd⟩)
    rw [Finset.card_map] at hcard
    have hA : ∏ k, ((activeChoices H σ ι k).card : ℝ) ≤
        ∏ k, (if k ∈ Finset.univ.image ι' then 1 else (gridSize D H (σ.2.get k).1 : ℝ)) := by
      refine Finset.prod_le_prod₀ (fun k _ => Nat.cast_nonneg _) fun k _ => ?_
      have h := card_activeChoices_le hG σ ι k
      have hiff : ((k : ℕ) ∈ Set.range ι) ↔ k ∈ Finset.univ.image ι' := by
        constructor
        · rintro ⟨s, hs⟩
          exact Finset.mem_image.2 ⟨s, Finset.mem_univ _, Fin.ext hs⟩
        · intro hk
          obtain ⟨s, -, hs⟩ := Finset.mem_image.1 hk
          exact ⟨s, congrArg Fin.val hs⟩
      by_cases hk : k ∈ Finset.univ.image ι'
      · have h1 : (k : ℕ) ∈ Set.range ι := hiff.2 hk
        simp only [h1, hk, ↓reduceIte] at h ⊢
        exact h
      · have h1 : (k : ℕ) ∉ Set.range ι := fun h' => hk (hiff.1 h')
        simp only [h1, hk, ↓reduceIte] at h ⊢
        exact h
    have hGσ : gridWeight D H σ = ∏ k, (gridSize D H (σ.2.get k).1 : ℝ) := by
      rw [gridWeight, ← prod_get_eq]
    have hP0 : 0 ≤ P := Finset.prod_nonneg fun s _ => by
      exact_mod_cast (zero_le_one.trans (gridSize_pos D H _))
    calc (Fib.card : ℝ) * P ≤ (E' * ∏ k, ((activeChoices H σ ι k).card : ℝ)) * P :=
          mul_le_mul_of_nonneg_right hcard hP0
      _ ≤ (E' * ∏ k, (if k ∈ Finset.univ.image ι' then 1 else
            (gridSize D H (σ.2.get k).1 : ℝ))) * P := by
          refine mul_le_mul_of_nonneg_right ?_ hP0
          exact mul_le_mul_of_nonneg_left hA (Nat.cast_nonneg _)
      _ = E' * gridWeight D H σ := by
          rw [hGσ, mul_assoc, hPeq]
          congr 1
          exact prod_compl_image hι' _
  have step3 : ∑ κ ∈ K, gridWeight D H κ.1 ≤ ((regConstK D m).1 * gridB H) ^ m *
      ∑ σ ∈ K.image Prod.fst, gridWeight D H σ := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := Prod.fst) (t := K.image Prod.fst)
      (fun κ hκ => Finset.mem_image_of_mem _ hκ), Finset.mul_sum]
    refine Finset.sum_le_sum fun σ hσ => ?_
    have hterm : ∑ κ ∈ K.filter (fun κ => κ.1 = σ), gridWeight D H κ.1 =
        (K.filter fun κ => κ.1 = σ).card * gridWeight D H σ := by
      calc ∑ κ ∈ K.filter (fun κ => κ.1 = σ), gridWeight D H κ.1
          = ∑ κ ∈ K.filter (fun κ => κ.1 = σ), gridWeight D H σ :=
            Finset.sum_congr rfl fun κ hκ => by rw [(Finset.mem_filter.1 hκ).2]
        _ = (K.filter fun κ => κ.1 = σ).card * gridWeight D H σ := by
            rw [Finset.sum_const, nsmul_eq_mul]
    rw [hterm]
    obtain ⟨κ₀, hκ₀, rfl⟩ := Finset.mem_image.1 hσ
    obtain ⟨hreg, -⟩ := hKfacts κ₀ hκ₀
    obtain ⟨-, hlen, -⟩ := hreg
    have hcardK : (K.filter fun κ => κ.1 = κ₀.1).card ≤ κ₀.1.2.length ^ m := by
      have hsub : (K.filter fun κ => κ.1 = κ₀.1).image Prod.snd ⊆
          Fintype.piFinset fun _ : Position m => Finset.range κ₀.1.2.length := by
        intro f hf
        obtain ⟨κ, hκ, rfl⟩ := Finset.mem_image.1 hf
        obtain ⟨hκK, hκ1⟩ := Finset.mem_filter.1 hκ
        rw [Fintype.mem_piFinset]
        intro s
        rw [Finset.mem_range, ← hκ1]
        exact (hKfacts κ hκK).2 s
      have hinj : Set.InjOn (Prod.snd : GridShape D m × (Position m → ℕ) → Position m → ℕ)
          ↑(K.filter fun κ => κ.1 = κ₀.1) := by
        intro κ hκ κ' hκ' h
        exact Prod.ext ((Finset.mem_filter.1 hκ).2.trans (Finset.mem_filter.1 hκ').2.symm) h
      rw [← Finset.card_image_of_injOn hinj]
      refine (Finset.card_le_card hsub).trans_eq ?_
      rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_range, Finset.card_univ,
        Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
      congr 1
      omega
    have hl : (κ₀.1.2.length : ℝ) ≤ (regConstK D m).1 * gridB H := by
      have h := hlen
      push_cast at h
      unfold gridB
      linarith [(Nat.cast_nonneg κ₀.1.1.support.card : (0 : ℝ) ≤ _)]
    calc ((K.filter fun κ => κ.1 = κ₀.1).card : ℝ) * gridWeight D H κ₀.1
        ≤ (κ₀.1.2.length : ℝ) ^ m * gridWeight D H κ₀.1 := by
          refine mul_le_mul_of_nonneg_right ?_ (hG0 _)
          exact_mod_cast hcardK
      _ ≤ ((regConstK D m).1 * gridB H) ^ m * gridWeight D H κ₀.1 := by
          refine mul_le_mul_of_nonneg_right ?_ (hG0 _)
          exact pow_le_pow_left₀ (Nat.cast_nonneg _) hl m
  have step4 : ∑ σ ∈ K.image Prod.fst, gridWeight D H σ ≤ H * Real.exp (C * gridB H ^ 3) := by
    refine le_trans ?_ hG.2.2.2.2.2
    rw [finsum_mem_eq_finite_toFinset_sum _ hG.1]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun σ _ _ => hG0 σ
    intro σ hσ
    obtain ⟨κ, hκ, rfl⟩ := Finset.mem_image.1 hσ
    rw [Set.Finite.mem_toFinset]
    exact (hKfacts κ hκ).1
  have hC0 : 0 ≤ (regConstK D m).1 * gridB H := mul_nonneg hC₀.le hb
  rw [step1]
  calc ∑ κ ∈ K, ∑ fr ∈ (Finset.univ : Finset Sh).filter (fun fr => key fr = κ), paddedCard fr.1
      ≤ ∑ κ ∈ K, E' * gridWeight D H κ.1 := Finset.sum_le_sum step2
    _ = E' * ∑ κ ∈ K, gridWeight D H κ.1 := by rw [Finset.mul_sum]
    _ ≤ E' * (((regConstK D m).1 * gridB H) ^ m * ∑ σ ∈ K.image Prod.fst, gridWeight D H σ) :=
        mul_le_mul_of_nonneg_left step3 (Nat.cast_nonneg _)
    _ ≤ E' * (((regConstK D m).1 * gridB H) ^ m * (H * Real.exp (C * gridB H ^ 3))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left step4 (pow_nonneg hC0 m))
          (Nat.cast_nonneg _)
    _ = E' * ((regConstK D m).1 * gridB H) ^ m * (H * Real.exp (C * gridB H ^ 3)) := by ring

end B0199.Moment.Means
