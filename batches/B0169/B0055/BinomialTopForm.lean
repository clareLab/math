module

public import B0055.BinomialValuation
public import B0055.SymProd

@[expose] public section

namespace B0055

open Finset Function Statements Labelling

open scoped Classical

theorem Labelling.sum_elim_eq_sum_count {Λ : Type} [Fintype Λ] {d : ℕ} {N : Type*}
    [AddCommMonoid N] (L : Labelling Λ d) (f : Λ → N) :
    ∑ B, (L B).elim 0 f = ∑ x, L.count x • f x := by
  have h1 : ∀ B, (L B).elim 0 f = ∑ x, if L B = some x then f x else 0 := by
    intro B
    cases L B with
    | none => simp
    | some y => simp
  simp only [h1]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_filter, sum_const]
  rfl

theorem blockEval_eq_of_card {K V : Type} [Field K] [AddCommGroup V] [Module K V] {d s : ℕ}
    (S : (Fin s → V) → K) {B : Finset (Fin d)} (hB : B.card = s) (h : Fin d → V) :
    blockEval S B h = S fun j => h (B.orderEmbOfFin hB j) := by
  unfold blockEval
  split_ifs
  rfl

theorem blockEval_eq_zero_of_card_ne {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    {d s : ℕ} (S : (Fin s → V) → K) {B : Finset (Fin d)} (hB : B.card ≠ s) (h : Fin d → V) :
    blockEval S B h = 0 := by
  unfold blockEval
  split_ifs with h'
  · exact absurd h' hB
  · rfl

variable {p : ℕ} [hp : Fact p.Prime] {V : Type} [AddCommGroup V] [Module (ZMod p) V] {M D : ℕ}

noncomputable def binomialFactor (p : ℕ) [Fact p.Prime] [Module (ZMod p) V] (R : V → ℤ)
    (s : ℕ) (B : Finset (Fin D)) (h : Fin D → V) : ZMod p :=
  blockEval (topForm p (fun y => circleDiv p ((B.card - s) / (p - 1) + 1) (R y))
    (s + (B.card - s) / (p - 1) * (p - 1))) B h

noncomputable def binomialEval (p : ℕ) [Fact p.Prime] [Module (ZMod p) V] (R : Fin M → V → ℤ)
    (s : Fin M → ℕ) (L : Labelling (Fin M) D) (h : Fin D → V) : ZMod p :=
  ∏ B, (L B).elim 1 fun i => binomialFactor p (R i) (s i) B h

noncomputable def partitionLabellings (M D : ℕ) (m : Fin M → ℕ) :
    Finset (Labelling (Fin M) D) :=
  univ.filter fun L => IsPartition univ L.supp ∧ L.count = m

noncomputable def binomialTopForm (p : ℕ) [Fact p.Prime] [Module (ZMod p) V]
    (R : Fin M → V → ℤ) (s m : Fin M → ℕ) (h : Fin D → V) : ZMod p :=
  ∑ L ∈ partitionLabellings M D m, binomialEval p R s L h

def toMultiIndex (L : Labelling (Fin M) D) : Fin M → Finset (Fin D) → ℕ :=
  fun i A => if L A = some i then 1 else 0

theorem exists_binomialFactor {R : V → ℤ} {s : ℕ} (hR : HasPadicDegree p s R) (hs : 1 ≤ s)
    {B : Finset (Fin D)} (hsB : s ≤ B.card) (hdvd : (p - 1) ∣ B.card - s) (h : Fin D → V)
    (x : V) : ∃ q : ℤ, mixedDiff R h B x = (p : ℤ) ^ ((B.card - s) / (p - 1)) * q ∧
      binomialFactor p R s B h = (q : ZMod p) := by
  have hp2 := hp.out.two_le
  set v := (B.card - s) / (p - 1) with hv
  have hk : s + v * (p - 1) = B.card := by
    rw [hv, Nat.div_mul_cancel hdvd]
    omega
  have hmap : ∀ (hB : B.card = s + v * (p - 1)) (R' : V → ℤ),
      cubeDiff R' (fun j => h (B.orderEmbOfFin hB j)) x = mixedDiff R' h B x := by
    intro hB R'
    rw [cubeDiff_eq_mixedDiff,
      show (fun j => h (B.orderEmbOfFin hB j)) = h ∘ (B.orderEmbOfFin hB).toEmbedding from rfl,
      mixedDiff_map, map_orderEmbOfFin_univ]
  have hdv : (p : ℤ) ^ v ∣ mixedDiff R h B x := by
    rcases Nat.eq_zero_or_pos v with h0 | h0
    · rw [h0, pow_zero]
      exact one_dvd _
    · have := hR (v - 1) (s + v * (p - 1)) (fun j => h (B.orderEmbOfFin hk.symm j)) x (by
        have : (v - 1) * (p - 1) < v * (p - 1) :=
          Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
        omega)
      rwa [Nat.sub_add_cancel h0, hmap hk.symm] at this
  obtain ⟨q, hq⟩ := hdv
  refine ⟨q, hq, ?_⟩
  have hQ := (hR.isNonclassicalPoly hp.out.pos v)
  have hk1 : 1 ≤ s + v * (p - 1) := by omega
  apply toCircle_injective
  rw [binomialFactor, ← hv, blockEval_eq_of_card _ hk.symm,
    toCircle_topForm hQ hk1 _ x, cubeDiff_eq_mixedDiff, mixedDiff_comp_hom,
    ← cubeDiff_eq_mixedDiff, hmap hk.symm, hq, add_comm v 1, circleDiv_pow_mul hp.out.pos,
    circleDiv_one_eq]

variable {R : Fin M → V → ℤ} {s m : Fin M → ℕ} {e : ℕ}

theorem sum_level_eq (hD : D = ∑ i, m i * s i + (e - 1) * (p - 1))
    {L : Labelling (Fin M) D} (hL : L ∈ partitionLabellings M D m)
    (hadm : ∀ B i, L B = some i → s i ≤ B.card ∧ (p - 1) ∣ B.card - s i) :
    ∑ B, (L B).elim 0 (fun i => (B.card - s i) / (p - 1)) = e - 1 := by
  have hp2 := hp.out.two_le
  obtain ⟨hP, hc⟩ := (mem_filter.1 hL).2
  have h1 : ∀ B, (p - 1) * (L B).elim 0 (fun i => (B.card - s i) / (p - 1)) +
      (L B).elim 0 s = (L B).elim 0 (fun _ => B.card) := by
    intro B
    cases hB : L B with
    | none => rfl
    | some i =>
      obtain ⟨hsB, hdvd⟩ := hadm B i hB
      simp only [Option.elim]
      rw [Nat.mul_div_cancel' hdvd]
      omega
  have h2 : ∑ B, (L B).elim 0 (fun _ => B.card) = D := by
    have : ∀ B, (L B).elim 0 (fun _ => B.card) = if B ∈ L.supp then B.card else 0 := by
      intro B
      cases hB : L B with
      | none => simp [mem_supp, hB]
      | some i => simp [mem_supp, hB]
    simp only [this]
    rw [← sum_filter, show univ.filter (· ∈ L.supp) = L.supp by ext; simp, hP.sum_card,
      card_univ, Fintype.card_fin]
  have h3 : ∑ B, (L B).elim 0 s = ∑ i, m i * s i := by
    rw [sum_elim_eq_sum_count, hc]
    rfl
  have h4 := congrArg (fun f => ∑ B, f B) (funext h1)
  simp only [sum_add_distrib, ← mul_sum, h2, h3] at h4
  have h5 : (p - 1) * ∑ B, (L B).elim 0 (fun i => (B.card - s i) / (p - 1)) =
      (p - 1) * (e - 1) := by
    rw [mul_comm (p - 1) (e - 1)]
    omega
  exact Nat.eq_of_mul_eq_mul_left (by omega) h5

theorem binomialProduct_toMultiIndex (h : Fin D → V) (x : V) (L : Labelling (Fin M) D) :
    binomialProduct R h x (toMultiIndex L) = ∏ B, (L B).elim 1 fun i => mixedDiff (R i) h B x := by
  rw [binomialProduct, prod_comm]
  refine prod_congr rfl fun B _ => ?_
  cases hB : L B with
  | none => simp [toMultiIndex, hB]
  | some i₀ =>
    simp only [toMultiIndex, hB, Option.some.injEq, Option.elim]
    rw [prod_eq_single i₀]
    · simp
    · intro i _ hi
      simp [Ne.symm hi]
    · simp

theorem toCircle_binomialEval (hR : ∀ i, HasPadicDegree p (s i) (R i)) (hs : ∀ i, 1 ≤ s i)
    (he : 1 ≤ e) (hD : D = ∑ i, m i * s i + (e - 1) * (p - 1))
    {L : Labelling (Fin M) D} (hL : L ∈ partitionLabellings M D m)
    (hadm : ∀ B i, L B = some i → s i ≤ B.card ∧ (p - 1) ∣ B.card - s i) (h : Fin D → V)
    (x : V) : toCircle p (binomialEval p R s L h) =
      circleDiv p e (binomialProduct R h x (toMultiIndex L)) := by
  have hq : ∀ B, ∃ q : ℤ, (L B).elim 1 (fun i => mixedDiff (R i) h B x) =
      (p : ℤ) ^ ((L B).elim 0 fun i => (B.card - s i) / (p - 1)) * q ∧
      (L B).elim 1 (fun i => binomialFactor p (R i) (s i) B h) = (q : ZMod p) := by
    intro B
    cases hB : L B with
    | none => exact ⟨1, by simp, by simp⟩
    | some i =>
      obtain ⟨hsB, hdvd⟩ := hadm B i hB
      exact exists_binomialFactor (hR i) (hs i) hsB hdvd h x
  choose q hq1 hq2 using hq
  rw [binomialProduct_toMultiIndex, binomialEval, prod_congr rfl fun B _ => hq1 B,
    prod_congr rfl fun B _ => hq2 B, prod_mul_distrib, prod_pow_eq_pow_sum,
    sum_level_eq hD hL hadm, ← Int.cast_prod, ← circleDiv_one_eq]
  have := circleDiv_pow_mul hp.out.pos 1 (e - 1) (∏ B, q B)
  rw [Nat.add_sub_cancel' he] at this
  exact this.symm

theorem admissible_of_binomialEval_ne_zero {L : Labelling (Fin M) D} {h : Fin D → V}
    (hne : binomialEval p R s L h ≠ 0) :
    ∀ B i, L B = some i → s i ≤ B.card ∧ (p - 1) ∣ B.card - s i := by
  intro B i hB
  have hf := (prod_ne_zero_iff.1 hne) B (mem_univ B)
  rw [hB] at hf
  simp only [Option.elim, binomialFactor, blockEval] at hf
  by_cases hc : B.card = s i + (B.card - s i) / (p - 1) * (p - 1)
  · refine ⟨by omega, ⟨(B.card - s i) / (p - 1), by rw [mul_comm]; omega⟩⟩
  · exact absurd (blockEval_eq_zero_of_card_ne _ hc h) hf

omit [Module (ZMod p) V] in
theorem exists_labelling_of_not_dvd (hR : ∀ i, HasPadicDegree p (s i) (R i))
    (hs : ∀ i, 1 ≤ s i) (hε : ∀ i, 2 ≤ s i ∨ m i < p) (he : 1 ≤ e)
    (hD : D = ∑ i, m i * s i + (e - 1) * (p - 1)) (h : Fin D → V) (x : V)
    {l : Fin M → Finset (Fin D) → ℕ} (hl : l ∈ multiIndices M D m)
    (hcov : supportUnion l = univ) (hnd : ¬(p : ℤ) ^ e ∣ binomialProduct R h x l) :
    ∃ L ∈ partitionLabellings M D m,
      (∀ B i, L B = some i → s i ≤ B.card ∧ (p - 1) ∣ B.card - s i) ∧ toMultiIndex L = l := by
  have hp2 := hp.out.two_le
  obtain ⟨K, hK, hKD, heq⟩ := exists_pow_dvd_binomialProduct hR hs hε h x hl hcov
  have hKe : K < e := by
    by_contra hc
    exact hnd ((pow_dvd_pow _ (not_lt.1 hc)).trans hK)
  have hDeq : D = (p - 1) * K + ∑ i, m i * s i := by
    have : (p - 1) * K ≤ (p - 1) * (e - 1) := Nat.mul_le_mul_left _ (by omega)
    rw [mul_comm (e - 1)] at hD
    omega
  obtain ⟨hshape, hsum⟩ := heq hDeq
  let Q := (univ : Finset (Fin M × Finset (Fin D))).filter fun q => l q.1 q.2 ≠ 0
  have hQsum : ∑ q ∈ Q, q.2.card = D := by
    rw [sum_filter, ← univ_product_univ, sum_product]
    exact hsum
  have hdc : ∑ j : Fin D, (Q.filter fun q => j ∈ q.2).card = ∑ q ∈ Q, q.2.card := by
    simp only [card_eq_sum_ones, sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun q _ => ?_
    simp
  have hcj : ∀ j : Fin D, 1 ≤ (Q.filter fun q => j ∈ q.2).card := by
    intro j
    have hj : j ∈ supportUnion l := by rw [hcov]; exact mem_univ j
    obtain ⟨-, i, A, hjA, hA⟩ := mem_filter.1 hj
    exact card_pos.2 ⟨(i, A), mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, hA⟩, hjA⟩⟩
  have hone := (sum_eq_sum_iff_of_le fun j (_ : j ∈ univ) => hcj j).1 (by
    rw [hdc, hQsum, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one])
  have huniq : ∀ (j : Fin D) (q q' : Fin M × Finset (Fin D)), l q.1 q.2 ≠ 0 →
      l q'.1 q'.2 ≠ 0 → j ∈ q.2 → j ∈ q'.2 → q = q' := by
    intro j q q' hq hq' hjq hjq'
    obtain ⟨q₀, hq₀⟩ := card_eq_one.1 (hone j (mem_univ j)).symm
    have h1 : q ∈ Q.filter fun q => j ∈ q.2 := mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, hq⟩, hjq⟩
    have h2 : q' ∈ Q.filter fun q => j ∈ q.2 :=
      mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, hq'⟩, hjq'⟩
    rw [hq₀, mem_singleton] at h1 h2
    rw [h1, h2]
  let L : Labelling (Fin M) D := fun A => if hA : ∃ i, l i A ≠ 0 then some hA.choose else none
  have hLi : ∀ A i, L A = some i ↔ l i A ≠ 0 := by
    intro A i
    constructor
    · intro hLA
      by_cases hA : ∃ i, l i A ≠ 0
      · simp only [L, hA, ↓reduceDIte, Option.some.injEq] at hLA
        rw [← hLA]
        exact hA.choose_spec
      · simp [L, hA] at hLA
    · intro hiA
      have hA : ∃ i, l i A ≠ 0 := ⟨i, hiA⟩
      simp only [L, hA, ↓reduceDIte, Option.some.injEq]
      obtain ⟨j, hj⟩ := (hshape i A hiA).2.1
      exact (congrArg Prod.fst (huniq j (hA.choose, A) (i, A) hA.choose_spec hiA hj hj))
  have hval : ∀ i A, l i A = if l i A ≠ 0 then 1 else 0 := by
    intro i A
    by_cases h0 : l i A = 0
    · simp [h0]
    · simp [(hshape i A h0).1]
  have hmult : toMultiIndex L = l := by
    funext i A
    simp only [toMultiIndex]
    rw [hval i A]
    by_cases h0 : l i A = 0
    · have : ¬ L A = some i := fun hc => ((hLi A i).1 hc) h0
      simp [h0, this]
    · have : L A = some i := (hLi A i).2 h0
      simp [h0, this]
  have hsupp : ∀ A, A ∈ L.supp ↔ ∃ i, l i A ≠ 0 := by
    intro A
    rw [mem_supp, Option.isSome_iff_exists]
    exact exists_congr fun i => hLi A i
  refine ⟨L, mem_filter.2 ⟨mem_univ _, ⟨?_, ?_, ?_⟩, ?_⟩, ?_, hmult⟩
  · intro B hB
    obtain ⟨i, hi⟩ := (hsupp B).1 hB
    exact (hshape i B hi).2.1
  · intro B hB B' hB' hne
    obtain ⟨i, hi⟩ := (hsupp B).1 hB
    obtain ⟨i', hi'⟩ := (hsupp B').1 hB'
    rw [disjoint_left]
    intro j hj hj'
    exact hne (congrArg Prod.snd (huniq j (i, B) (i', B') hi hi' hj hj'))
  · intro j
    simp only [mem_univ, true_iff]
    have hj : j ∈ supportUnion l := by rw [hcov]; exact mem_univ j
    obtain ⟨-, i, A, hjA, hA⟩ := mem_filter.1 hj
    exact ⟨A, (hsupp A).2 ⟨i, hA⟩, hjA⟩
  · funext i
    rw [← mem_multiIndices.1 hl i]
    simp only [count]
    rw [card_eq_sum_ones, sum_filter]
    refine sum_congr rfl fun A _ => ?_
    rw [hval i A]
    by_cases h0 : l i A = 0
    · have : ¬ L A = some i := fun hc => ((hLi A i).1 hc) h0
      simp [h0, this]
    · have : L A = some i := (hLi A i).2 h0
      simp [h0, this]
  · intro B i hB
    obtain ⟨-, -, k, hk⟩ := hshape i B ((hLi B i).1 hB)
    exact ⟨by omega, ⟨k, by omega⟩⟩

omit [AddCommGroup V] [Module (ZMod p) V] hp in
theorem toMultiIndex_mem {L : Labelling (Fin M) D}
    (hL : L ∈ partitionLabellings M D m) :
    toMultiIndex L ∈ (multiIndices M D m).filter fun l => supportUnion l = univ := by
  obtain ⟨hP, hc⟩ := (mem_filter.1 hL).2
  refine mem_filter.2 ⟨mem_multiIndices.2 fun i => ?_, ?_⟩
  · rw [← hc]
    simp only [toMultiIndex, count]
    rw [card_eq_sum_ones, sum_filter]
    exact sum_congr rfl fun A _ => by split_ifs <;> simp_all
  · rw [eq_univ_iff_forall]
    intro j
    obtain ⟨B, hB, hjB⟩ := (hP.mem_iff j).1 (mem_univ j)
    obtain ⟨i, hi⟩ := Option.isSome_iff_exists.1 (mem_supp.1 hB)
    exact mem_filter.2 ⟨mem_univ j, i, B, hjB, by simp [toMultiIndex, hi]⟩

theorem toMultiIndex_injective : Injective (toMultiIndex (M := M) (D := D)) := by
  intro L₁ L₂ h12
  funext A
  have hA := fun i => congrFun (congrFun h12 i) A
  simp only [toMultiIndex] at hA
  cases h1 : L₁ A with
  | none =>
    cases h2 : L₂ A with
    | none => rfl
    | some i => have := hA i; simp [h1, h2] at this
  | some i =>
    have := hA i
    simp only [h1, ↓reduceIte] at this
    split_ifs at this with h2
    exact h2.symm

theorem cubeDiff_binomial (hR : ∀ i, HasPadicDegree p (s i) (R i)) (hs : ∀ i, 1 ≤ s i)
    (hε : ∀ i, 2 ≤ s i ∨ m i < p) (he : 1 ≤ e) (hD : D = ∑ i, m i * s i + (e - 1) * (p - 1))
    (h : Fin D → V) (x : V) :
    cubeDiff (fun y => circleDiv p e (∏ i, Ring.choose (R i y) (m i))) h x =
      toCircle p (binomialTopForm p R s m h) := by
  rw [cubeDiff_eq_mixedDiff, mixedDiff_comp_hom, ← cubeDiff_eq_mixedDiff, cubeDiff_prod_choose,
    map_sum, binomialTopForm, toCircle_sum]
  symm
  refine sum_bij_ne_zero (fun L _ _ => toMultiIndex L) (fun L hL _ => toMultiIndex_mem hL)
    (fun L₁ _ _ L₂ _ _ h12 => toMultiIndex_injective h12) ?_ ?_
  · intro l hl hne
    obtain ⟨hl, hcov⟩ := mem_filter.1 hl
    have hnd : ¬(p : ℤ) ^ e ∣ binomialProduct R h x l := fun hd =>
      hne ((circleDiv_eq_zero_iff hp.out.pos e _).2 hd)
    obtain ⟨L, hL, hadm, rfl⟩ := exists_labelling_of_not_dvd hR hs hε he hD h x hl hcov hnd
    refine ⟨L, hL, ?_, rfl⟩
    rw [toCircle_binomialEval hR hs he hD hL hadm h x]
    exact hne
  · intro L hL hne
    have hne' : binomialEval p R s L h ≠ 0 := fun h0 => hne (by rw [h0, toCircle_zero])
    exact toCircle_binomialEval hR hs he hD hL (admissible_of_binomialEval_ne_zero hne') h x

end B0055
