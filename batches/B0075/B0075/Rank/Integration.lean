module

public import B0075.Rank.BinomialTerm

@[expose] public section

namespace B0075

open Finset Function Labelling

open scoped Classical

variable {p : ℕ} [hp : Fact p.Prime] {n k : ℕ}

def fibreCard (σ : Fin k → Fin n) (i : Fin n) : ℕ := (univ.filter fun j => σ j = i).card

noncomputable def singletonLabelling (σ : Fin k → Fin n) : Labelling (Fin n) k :=
  fun B => if hB : B.card = 1 then some (σ (B.orderEmbOfFin hB ⟨0, by omega⟩)) else none

theorem singletonLabelling_singleton (σ : Fin k → Fin n) (j : Fin k) :
    singletonLabelling σ {j} = some (σ j) := by
  simp [singletonLabelling, orderEmbOfFin_singleton]

theorem singletonLabelling_of_card_ne (σ : Fin k → Fin n) {B : Finset (Fin k)}
    (hB : B.card ≠ 1) : singletonLabelling σ B = none := by
  simp [singletonLabelling, hB]

theorem singletonLabelling_eq_some {σ : Fin k → Fin n} {B : Finset (Fin k)} {i : Fin n}
    (hB : singletonLabelling σ B = some i) : ∃ j, B = {j} ∧ σ j = i := by
  by_cases hc : B.card = 1
  · obtain ⟨j, rfl⟩ := card_eq_one.1 hc
    rw [singletonLabelling_singleton, Option.some.injEq] at hB
    exact ⟨j, rfl, hB⟩
  · rw [singletonLabelling_of_card_ne σ hc] at hB
    exact absurd hB (by simp)

theorem isPartition_singletonLabelling (σ : Fin k → Fin n) :
    IsPartition univ (singletonLabelling σ).supp where
  nonempty B hB := by
    obtain ⟨i, hi⟩ := Option.isSome_iff_exists.1 (mem_supp.1 hB)
    obtain ⟨j, rfl, -⟩ := singletonLabelling_eq_some hi
    exact singleton_nonempty j
  disjoint B hB B' hB' hne := by
    obtain ⟨i, hi⟩ := Option.isSome_iff_exists.1 (mem_supp.1 hB)
    obtain ⟨i', hi'⟩ := Option.isSome_iff_exists.1 (mem_supp.1 hB')
    obtain ⟨j, rfl, -⟩ := singletonLabelling_eq_some hi
    obtain ⟨j', rfl, -⟩ := singletonLabelling_eq_some hi'
    rw [disjoint_singleton]
    exact fun h => hne (by rw [h])
  mem_iff j := by
    simp only [mem_univ, true_iff]
    exact ⟨{j}, mem_supp.2 (by rw [singletonLabelling_singleton]; rfl), mem_singleton_self j⟩

theorem count_singletonLabelling (σ : Fin k → Fin n) :
    (singletonLabelling σ).count = fibreCard σ := by
  funext i
  unfold count fibreCard
  have : univ.filter (fun B => singletonLabelling σ B = some i) =
      (univ.filter fun j => σ j = i).map ⟨fun j => {j}, singleton_injective⟩ := by
    ext B
    simp only [mem_filter, mem_univ, true_and, mem_map, Embedding.coeFn_mk]
    constructor
    · intro hB
      obtain ⟨j, rfl, hj⟩ := singletonLabelling_eq_some hB
      exact ⟨j, hj, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      rw [singletonLabelling_singleton, hj]
  have h2 := congrArg Finset.card this
  rw [card_map] at h2
  convert h2 using 2
  ext B
  simp

theorem symmetrisedProduct_coordinates (a : Fin n → ℕ) (h : Fin k → Fin n → ZMod p) :
    symmetrisedProduct (fun i => (⟨1, fun z => z 0 i⟩ : Form (ZMod p) (Fin n → ZMod p))) a h =
      ∑ σ ∈ univ.filter (fun σ : Fin k → Fin n => fibreCard σ = a), ∏ j, h j (σ j) := by
  have hval : ∀ σ : Fin k → Fin n, labelEval (fun i => (⟨1, fun z => z 0 i⟩ :
      Form (ZMod p) (Fin n → ZMod p))) (singletonLabelling σ) h = ∏ j, h j (σ j) := by
    intro σ
    rw [labelEval, ← prod_subset (subset_univ (univ.image fun j : Fin k => ({j} : Finset (Fin k))))
      fun B _ hB => ?_, prod_image fun j _ j' _ hjj' => singleton_injective hjj']
    · refine prod_congr rfl fun j _ => ?_
      rw [singletonLabelling_singleton]
      simp [blockEval, orderEmbOfFin_singleton]
    · have hc : B.card ≠ 1 := by
        intro hc
        obtain ⟨j, rfl⟩ := card_eq_one.1 hc
        exact hB (mem_image_of_mem _ (mem_univ j))
      rw [singletonLabelling_of_card_ne σ hc]
      rfl
  rw [symmetrisedProduct]
  symm
  refine sum_bij_ne_zero (fun σ _ _ => singletonLabelling σ) (fun σ hσ _ => ?_)
    (fun σ _ _ τ _ _ hστ => ?_) (fun L hL hne => ?_) (fun σ _ _ => (hval σ).symm)
  · exact mem_filter.2 ⟨mem_univ _, isPartition_singletonLabelling σ,
      by rw [count_singletonLabelling]; exact (mem_filter.1 hσ).2⟩
  · funext j
    have := congrFun hστ {j}
    rw [singletonLabelling_singleton, singletonLabelling_singleton] at this
    exact Option.some_injective _ this
  · obtain ⟨hP, hc⟩ := (mem_filter.1 hL).2
    have hsize : ∀ B i, L B = some i → B.card = 1 := by
      intro B i hB
      by_contra hne'
      exact hne (labelEval_eq_zero_of_card_ne _ hB hne' h)
    have hex : ∀ j, ∃ i, L {j} = some i := by
      intro j
      obtain ⟨B, hB, hjB⟩ := (hP.mem_iff j).1 (mem_univ j)
      obtain ⟨i, hi⟩ := Option.isSome_iff_exists.1 (mem_supp.1 hB)
      obtain ⟨j', rfl⟩ := card_eq_one.1 (hsize B i hi)
      rw [mem_singleton.1 hjB]
      exact ⟨i, hi⟩
    choose σ hσ using hex
    have hL : singletonLabelling σ = L := by
      funext B
      by_cases hB : B.card = 1
      · obtain ⟨j, rfl⟩ := card_eq_one.1 hB
        rw [singletonLabelling_singleton, hσ]
      · rw [singletonLabelling_of_card_ne σ hB]
        cases hLB : L B with
        | none => rfl
        | some i => exact absurd (hsize B i hLB) hB
    refine ⟨σ, mem_filter.2 ⟨mem_univ _, ?_⟩, ?_, hL⟩
    · rw [← count_singletonLabelling, hL, hc]
    · rw [← hval σ, hL]
      exact hne

theorem cubeDiff_monomial (a : Fin n → ℕ) (ha : ∀ i, a i < p) (hka : ∑ i, a i = k)
    (h : Fin k → Fin n → ZMod p) (x : Fin n → ZMod p) :
    cubeDiff (fun y => divPrimePowCircle p 1 (∏ i, Ring.choose ((y i).val : ℤ) (a i))) h x =
      ZMod.toAddCircle (∑ σ ∈ univ.filter (fun σ : Fin k → Fin n => fibreCard σ = a),
        ∏ j, h j (σ j)) := by
  let Q : BinomialTerm (Fin n → ZMod p) := ⟨n, fun i y => ((y i).val : ℤ), fun _ => 1, a, 1⟩
  have hQD : Q.degreeBound p = k := by simp [BinomialTerm.degreeBound, Q, hka]
  have hdeg : ∀ i, HasPadicDegree p (Q.s i) (Q.R i) := fun i =>
    hasPadicDegree_val_comp (Pi.evalAddMonoidHom (fun _ => ZMod p) i)
  have : cubeDiff (fun y => divPrimePowCircle p 1 (∏ i, Ring.choose ((y i).val : ℤ) (a i))) h x =
      ZMod.toAddCircle (binomialTopForm p Q.R Q.s Q.m h) :=
    cubeDiff_binomial (p := p) (R := Q.R) (s := Q.s) (m := Q.m) (e := 1) hdeg
      (fun _ => le_rfl) (fun i => Or.inr (ha i)) le_rfl (by simpa [Q] using hka.symm) h x
  rw [this, BinomialTerm.binomialTopForm_eq_symmetrisedProduct (Q := Q) rfl hQD h]
  have htop : ∀ i, topForm p (fun y => divPrimePowCircle p 1 (Q.R i y)) (Q.s i) =
      fun z : Fin 1 → Fin n → ZMod p => z 0 i := by
    intro i
    funext z
    have hP1 := (hdeg i).isNonclassicalPoly hp.out.pos 0
    simp only [zero_mul, add_zero, zero_add] at hP1
    refine topForm_eq (p := p) (T := fun z : Fin 1 → Fin n → ZMod p => z 0 i) hP1 le_rfl
      (fun z y => ?_) z
    rw [← Fin.cons_self_tail z, cubeDiff_cons, cubeDiff_eq_mixedDiff, univ_eq_empty,
      mixedDiff_empty]
    simp only [fwdDiff, Q, Fin.cons_zero]
    rw [← map_sub, divPrimePowCircle_one_eq]
    congr 1
    push_cast
    simp
  simp only [htop]
  rw [symmetrisedProduct_coordinates]

theorem multilinear_expansion {g : (Fin k → Fin n → ZMod p) → ZMod p}
    (hm : IsMultilinearOn univ g) (h : Fin k → Fin n → ZMod p) :
    g h = ∑ σ : Fin k → Fin n,
      (∏ j, h j (σ j)) * g (fun j l => if σ j = l then 1 else 0) := by
  let G := toMultilinearMap g hm
  have hG : ∀ h', G h' = g h' := fun _ => rfl
  have hh : h = fun j => ∑ i, h j i • fun l => if i = l then (1 : ZMod p) else 0 :=
    funext fun j => pi_eq_sum_univ (h j)
  show G h = _
  conv_lhs => rw [hh]
  rw [MultilinearMap.map_sum]
  refine sum_congr rfl fun σ _ => ?_
  rw [MultilinearMap.map_smul_univ, smul_eq_mul, hG]
  simp only [RingHom.id_apply]

theorem exists_integral {g : (Fin k → Fin n → ZMod p) → ZMod p} (hm : IsMultilinearOn univ g)
    (hs : IsSymmetricOn univ g) (hc : IsClassicalOn p univ g) :
    ∃ R : (Fin n → ZMod p) → ℤ, HasPadicDegree p k R ∧
      ∀ h x, cubeDiff (fun y => divPrimePowCircle p 1 (R y)) h x = ZMod.toAddCircle (g h) := by
  let c : (Fin k → Fin n) → ZMod p := fun σ => g fun j l => if σ j = l then 1 else 0
  have hcperm : ∀ σ τ : Fin k → Fin n, fibreCard σ = fibreCard τ → c σ = c τ := by
    intro σ τ hστ
    have he : ∀ i, {j // σ j = i} ≃ {j // τ j = i} := fun i => Fintype.equivOfCardEq (by
      rw [Fintype.card_subtype, Fintype.card_subtype]
      exact congrFun hστ i)
    let β := Equiv.ofFiberEquiv he
    have hβ : ∀ j, τ (β j) = σ j := Equiv.ofFiberEquiv_map he
    have := hs β (fun i hi => absurd (mem_univ i) hi) (fun j l => if τ j = l then 1 else 0)
    simp only [c]
    rw [← this]
    congr 1
    funext j
    simp [Function.comp, hβ]
  have hczero : ∀ σ : Fin k → Fin n, (∃ i, p ≤ fibreCard σ i) → c σ = 0 := by
    rintro σ ⟨i, hi⟩
    obtain ⟨A, hA, hAc⟩ := exists_subset_card_eq hi
    refine hc A (subset_univ A) hAc _ fun j hj j' hj' => ?_
    rw [(mem_filter.1 (hA hj)).2, (mem_filter.1 (hA hj')).2]
  let S := univ.filter fun σ : Fin k → Fin n => ∀ i, fibreCard σ i < p
  let 𝒜 := S.image fibreCard
  let coeff : (Fin n → ℕ) → ZMod p := fun a => if h : ∃ σ, fibreCard σ = a then c h.choose else 0
  have hcoeff : ∀ σ, coeff (fibreCard σ) = c σ := by
    intro σ
    have h : ∃ τ, fibreCard τ = fibreCard σ := ⟨σ, rfl⟩
    simp only [coeff, h, ↓reduceDIte]
    exact hcperm _ _ h.choose_spec
  have hsumfib : ∀ σ : Fin k → Fin n, ∑ i, fibreCard σ i = k := by
    intro σ
    have := card_eq_sum_card_fiberwise (s := univ) (t := univ) (f := σ) fun _ _ => mem_univ _
    rw [card_univ, Fintype.card_fin] at this
    exact this.symm
  have hA : ∀ a ∈ 𝒜, (∀ i, a i < p) ∧ ∑ i, a i = k := by
    intro a ha
    obtain ⟨σ, hσ, rfl⟩ := mem_image.1 ha
    exact ⟨(mem_filter.1 hσ).2, hsumfib σ⟩
  refine ⟨fun y : Fin n → ZMod p => ∑ a ∈ 𝒜, ((coeff a).val : ℤ) *
    ∏ i, Ring.choose ((y i).val : ℤ) (a i), HasPadicDegree.sum _ fun a ha => ?_, fun h x => ?_⟩
  · refine HasPadicDegree.const_mul ?_ _
    have := hasPadicDegree_prod_choose (p := p)
      (R := fun i (y : Fin n → ZMod p) => ((y i).val : ℤ))
      (s := fun _ => 1) (m := a) (fun i => hasPadicDegree_val_comp
        (Pi.evalAddMonoidHom (fun _ => ZMod p) i)) (fun _ => le_rfl)
      (fun i => Or.inr ((hA a ha).1 i))
    simpa [(hA a ha).2] using this
  · have hlin : ∀ y : Fin n → ZMod p, divPrimePowCircle p 1 (∑ a ∈ 𝒜, ((coeff a).val : ℤ) *
        ∏ i, Ring.choose ((y i).val : ℤ) (a i)) = ∑ a ∈ 𝒜, (coeff a).val •
          divPrimePowCircle p 1 (∏ i, Ring.choose ((y i).val : ℤ) (a i)) := by
      intro y
      rw [map_sum]
      refine sum_congr rfl fun a _ => ?_
      rw [← smul_eq_mul, map_zsmul, natCast_zsmul]
    have hns : ∀ a : Fin n → ℕ, cubeDiff (fun y => (coeff a).val • divPrimePowCircle p 1
        (∏ i, Ring.choose ((y i).val : ℤ) (a i))) h x = (coeff a).val • cubeDiff
          (fun y => divPrimePowCircle p 1 (∏ i, Ring.choose ((y i).val : ℤ) (a i))) h x := by
      intro a
      rw [cubeDiff_eq_mixedDiff, mixedDiff_nsmul, cubeDiff_eq_mixedDiff]
    simp only [hlin]
    rw [cubeDiff_eq_mixedDiff, mixedDiff_sum]
    simp only [← cubeDiff_eq_mixedDiff]
    rw [sum_congr rfl fun a ha => by
      rw [hns, cubeDiff_monomial a (hA a ha).1 (hA a ha).2 h x], multilinear_expansion hm h]
    simp only [← toAddCircle_mul, ← map_sum (ZMod.toAddCircle (N := p))]
    congr 1
    rw [← sum_subset (subset_univ S) fun σ _ hσ => by
      have h0 := hczero σ (by simpa [S] using hσ)
      simp only [c] at h0
      rw [h0, mul_zero]]
    rw [← sum_fiberwise_of_maps_to (g := fibreCard) (t := 𝒜) fun σ hσ => mem_image_of_mem _ hσ]
    refine sum_congr rfl fun a ha => ?_
    rw [mul_sum]
    refine sum_congr ?_ fun σ hσ => ?_
    · ext σ
      simp only [mem_filter, mem_univ, true_and, S]
      constructor
      · rintro rfl
        exact ⟨(hA _ ha).1, rfl⟩
      · rintro ⟨-, h1⟩
        exact h1
    · rw [← (mem_filter.1 hσ).2, hcoeff, mul_comm]

end B0075
