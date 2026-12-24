module

public import B0093.DecisionTrees
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.LinearIndependent.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Data.Rat.Cast.Order

@[expose] public section

namespace B0093

open Finset DecisionTree

variable {I : Type} [DecidableEq I]

theorem sum_accept_eq_zero (T : DecisionTree I) :
    ∀ (q : ℕ) (Y : Finset (Finset I)) (w : Finset I → ℚ),
      (∀ A : Finset I, A.card ≤ q → ∑ G ∈ Y.filter (fun G => Disjoint G A), w G = 0) →
      (∀ G ∈ Y, T.numQueries (charVec G) ≤ q) →
      ∑ G ∈ Y.filter (fun G => T.eval (charVec G) = true), w G = 0 := by
  induction T with
  | leaf y =>
    intro q Y w hY _
    cases y
    · simp [eval]
    · have := hY ∅ (by simp)
      simpa [eval] using this
  | node i next ih =>
    intro q Y w hY hq
    rcases Nat.eq_zero_or_pos q with rfl | hqpos
    · have hY0 : Y = ∅ := by
        apply eq_empty_of_forall_notMem
        intro G hG
        have := hq G hG
        simp [numQueries] at this
      simp [hY0]
    obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
    set Y0 := Y.filter fun G => i ∉ G
    set Y1 := Y.filter fun G => i ∈ G
    have hY0 : ∀ A : Finset I, A.card ≤ q' →
        ∑ G ∈ Y0.filter (fun G => Disjoint G A), w G = 0 := by
      intro A hA
      have h := hY (insert i A) (by have := card_insert_le i A; omega)
      rw [filter_filter]
      convert h using 2
      ext G
      simp [disjoint_insert_right, and_comm]
    have hY1 : ∀ A : Finset I, A.card ≤ q' →
        ∑ G ∈ Y1.filter (fun G => Disjoint G A), w G = 0 := by
      intro A hA
      have h1 := hY A (by omega)
      have h2 := hY (insert i A) (by have := card_insert_le i A; omega)
      have hsplit := sum_filter_add_sum_filter_not (Y.filter fun G => Disjoint G A)
        (fun G => i ∈ G) w
      rw [filter_filter, filter_filter] at hsplit
      have hb : (Y.filter fun G => Disjoint G A ∧ ¬i ∈ G) =
          Y.filter fun G => Disjoint G (insert i A) := by
        ext G
        simp [disjoint_insert_right, and_comm]
      rw [hb, h2, h1, add_zero] at hsplit
      rw [filter_filter]
      convert hsplit using 2
      ext G
      simp [and_comm]
    have hq0 : ∀ G ∈ Y0, (next false).numQueries (charVec G) ≤ q' := by
      intro G hG
      have hiG := (mem_filter.mp hG).2
      have := hq G (mem_filter.mp hG).1
      simp [numQueries, charVec, hiG] at this
      omega
    have hq1 : ∀ G ∈ Y1, (next true).numQueries (charVec G) ≤ q' := by
      intro G hG
      have hiG := (mem_filter.mp hG).2
      have := hq G (mem_filter.mp hG).1
      simp [numQueries, charVec, hiG] at this
      omega
    have e0 := ih false q' Y0 w hY0 hq0
    have e1 := ih true q' Y1 w hY1 hq1
    have hsplit := sum_filter_add_sum_filter_not
      (Y.filter fun G => (node i next).eval (charVec G) = true) (fun G => i ∈ G) w
    rw [filter_filter, filter_filter] at hsplit
    rw [← hsplit]
    have ha : (Y.filter fun G => (node i next).eval (charVec G) = true ∧ i ∈ G) =
        Y1.filter fun G => (next true).eval (charVec G) = true := by
      rw [filter_filter]
      apply filter_congr
      intro G _
      by_cases hiG : i ∈ G <;> simp [eval, charVec, hiG]
    have hb : (Y.filter fun G => (node i next).eval (charVec G) = true ∧ ¬i ∈ G) =
        Y0.filter fun G => (next false).eval (charVec G) = true := by
      rw [filter_filter]
      apply filter_congr
      intro G _
      by_cases hiG : i ∈ G <;> simp [eval, charVec, hiG]
    rw [ha, hb, e0, e1, add_zero]

def smallSubsets (U : Finset I) (q : ℕ) : Finset (Finset I) := U.powerset.filter fun B => B.card ≤ q

omit [DecidableEq I] in
theorem card_smallSubsets (U : Finset I) (q : ℕ) :
    (smallSubsets U q).card = hammingBallVolume U.card q := by
  unfold smallSubsets hammingBallVolume
  rw [card_eq_sum_card_fiberwise (f := Finset.card) (t := range (q + 1))]
  · apply sum_congr rfl
    intro i hi
    rw [← card_powersetCard]
    congr 1
    ext B
    simp only [mem_filter, mem_powerset, mem_powersetCard]
    constructor
    · rintro ⟨⟨h1, _⟩, h3⟩
      exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩
      exact ⟨⟨h1, by rw [h3]; exact Nat.lt_succ_iff.mp (mem_range.mp hi)⟩, h3⟩
  · intro B hB
    exact mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hB).2)

theorem card_le_card_mul_hammingBallVolume {S : Type} [Fintype S] [DecidableEq S]
    (Z : Finset (Finset I)) (U : Finset I) (hZU : ∀ G ∈ Z, G ⊆ U) (κ : Finset I → S) (q : ℕ)
    (htree : ∀ x ∈ Z, ∃ T : DecisionTree I, ∀ G ∈ Z, κ G = κ x →
      T.eval (charVec G) = decide (G ⊆ x) ∧ T.numQueries (charVec G) ≤ q) :
    Z.card ≤ Fintype.card S * hammingBallVolume U.card q := by
  classical
  set L := smallSubsets U q
  let v : Z → (S × L → ℚ) := fun G sB =>
    if κ G.1 = sB.1 ∧ Disjoint G.1 sB.2.1 then 1 else 0
  have hli : LinearIndependent ℚ v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    by_contra hne
    simp only [not_forall] at hne
    set w : Finset I → ℚ := fun G => if h : G ∈ Z then g ⟨G, h⟩ else 0
    have hwg : ∀ G : Z, w G.1 = g G := fun G => by simp [w, G.2]
    have hsupp : (Z.filter fun G => w G ≠ 0).Nonempty := by
      obtain ⟨G, hG⟩ := hne
      exact ⟨G.1, mem_filter.mpr ⟨G.2, by rw [hwg]; exact hG⟩⟩
    obtain ⟨x, hx, hmin⟩ := exists_min_image _ Finset.card hsupp
    obtain ⟨hxZ, hwx⟩ := mem_filter.mp hx
    set Y := Z.filter fun G => κ G = κ x
    have hcoord : ∀ A : Finset I, A.card ≤ q →
        ∑ G ∈ Y.filter (fun G => Disjoint G A), w G = 0 := by
      intro A hA
      have hAU : A ∩ U ∈ L := by
        simp only [L, smallSubsets, mem_filter, mem_powerset]
        exact ⟨inter_subset_right, (card_le_card inter_subset_left).trans hA⟩
      have h := congrFun hg (κ x, ⟨A ∩ U, hAU⟩)
      rw [Finset.sum_apply] at h
      simp only [Pi.smul_apply, Pi.zero_apply, v,
        show ∀ a b : ℚ, a • b = a * b from fun _ _ => rfl] at h
      rw [filter_filter, sum_filter, ← sum_attach Z, ← univ_eq_attach]
      refine Eq.trans ?_ h
      apply sum_congr rfl
      intro G _
      have hdis : Disjoint G.1 (A ∩ U) ↔ Disjoint G.1 A := by
        constructor
        · intro hd
          rw [disjoint_left] at hd ⊢
          intro a haG haA
          exact hd haG (mem_inter.mpr ⟨haA, hZU G.1 G.2 haG⟩)
        · intro hd
          exact disjoint_of_subset_right inter_subset_left hd
      rw [hwg G]
      simp only [hdis]
      split_ifs <;> simp
    obtain ⟨T, hT⟩ := htree x hxZ
    have hY : ∀ G ∈ Y, T.numQueries (charVec G) ≤ q := fun G hG =>
      (hT G (mem_filter.mp hG).1 (mem_filter.mp hG).2).2
    have hacc := sum_accept_eq_zero T q Y w hcoord hY
    have hfilt : (Y.filter fun G => T.eval (charVec G) = true) = Y.filter fun G => G ⊆ x := by
      apply filter_congr
      intro G hG
      rw [(hT G (mem_filter.mp hG).1 (mem_filter.mp hG).2).1]
      simp
    rw [hfilt] at hacc
    have hxY : x ∈ Y.filter (fun G => G ⊆ x) :=
      mem_filter.mpr ⟨mem_filter.mpr ⟨hxZ, rfl⟩, subset_rfl⟩
    have hsingle : ∑ G ∈ Y.filter (fun G => G ⊆ x), w G = w x := by
      apply sum_eq_single_of_mem x hxY
      intro G hG hGx
      obtain ⟨hGY, hGsub⟩ := mem_filter.mp hG
      by_contra hwG
      have hlt : G.card < x.card := card_lt_card (ssubset_of_subset_of_ne hGsub hGx)
      have := hmin G (mem_filter.mpr ⟨(mem_filter.mp hGY).1, hwG⟩)
      omega
    rw [hsingle] at hacc
    exact hwx hacc
  have h := hli.fintype_card_le_finrank
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_coe,
    Fintype.card_coe] at h
  rw [← card_smallSubsets]
  exact h

theorem two_mul_hammingBallVolume_le (n b : ℕ) (h : 3 * (b + 1) ≤ n) :
    2 * hammingBallVolume n b ≤ hammingBallVolume n (b + 1) := by
  unfold hammingBallVolume
  rw [sum_range_succ' (fun i => n.choose i) (b + 1), mul_sum]
  have : ∀ i ∈ range (b + 1), 2 * n.choose i ≤ n.choose (i + 1) := by
    intro i hi
    have hi' := Nat.lt_succ_iff.mp (mem_range.mp hi)
    have hc := Nat.choose_succ_right_eq n i
    have h2 : 2 * (i + 1) ≤ n - i := by omega
    have : (i + 1) * (2 * n.choose i) ≤ (i + 1) * n.choose (i + 1) := by
      calc (i + 1) * (2 * n.choose i) = n.choose i * (2 * (i + 1)) := by ring
        _ ≤ n.choose i * (n - i) := Nat.mul_le_mul_left _ h2
        _ = (i + 1) * n.choose (i + 1) := by rw [← hc]; ring
    exact Nat.le_of_mul_le_mul_left this (by omega)
  have := sum_le_sum this
  omega

theorem pow_mul_hammingBallVolume_le (n a b : ℕ) (hab : a ≤ b) (hn : 3 * b ≤ n) :
    2 ^ (b - a) * hammingBallVolume n a ≤ hammingBallVolume n b := by
  induction b with
  | zero =>
    have : a = 0 := by omega
    subst this
    simp
  | succ b ih =>
    rcases Nat.eq_or_lt_of_le hab with h | h
    · subst h
      simp
    · have := ih (by omega) (by omega)
      have h2 := two_mul_hammingBallVolume_le n b hn
      rw [show b + 1 - a = (b - a) + 1 by omega, pow_succ]
      nlinarith

theorem one_le_hammingBallVolume (n q : ℕ) : 1 ≤ hammingBallVolume n q := by
  unfold hammingBallVolume
  rw [sum_range_succ']
  simp

theorem amplification {S : Type} {d q : ℕ} {c : Finset I → S}
    {p : S → Finset I → DecisionTree I} (hp : DecidesWithIndex d q c p) (D : Finset I)
    (hD : d ≤ D.card) (s : S) (t : ℕ) :
    ∀ A : Finset I, A.card ≤ d * t → ∃ T : DecisionTree I, ∀ E : Finset I, Disjoint E D →
      c E = s → T.eval (charVec E) = decide (Disjoint E A) ∧
        T.numQueries (charVec E) ≤ q * t := by
  induction t with
  | zero =>
    intro A hA
    have : A = ∅ := card_eq_zero.mp (by simpa using hA)
    subst this
    exact ⟨leaf true, fun E _ _ => by simp [eval, numQueries]⟩
  | succ t ih =>
    intro A hA
    obtain ⟨B, hBA, hBc⟩ := exists_subset_card_eq (s := A) (n := min A.card d) (min_le_left _ _)
    have hBD : d ≤ (B ∪ D).card := hD.trans (card_le_card subset_union_right)
    obtain ⟨W, hBW, hWBD, hWc⟩ :=
      exists_subsuperset_card_eq (subset_union_left (s₂ := D)) (by rw [hBc]; omega) hBD
    have hAB : (A \ B).card ≤ d * t := by
      rw [card_sdiff_of_subset hBA, hBc]
      rw [mul_add, mul_one] at hA
      omega
    obtain ⟨T', hT'⟩ := ih (A \ B) hAB
    refine ⟨(p s W).andThen T', fun E hED hEs => ?_⟩
    obtain ⟨h1, h2⟩ := hp W hWc E
    rw [hEs] at h1 h2
    obtain ⟨h3, h4⟩ := hT' E hED hEs
    refine ⟨?_, ?_⟩
    · rw [eval_andThen, h1, h3]
      have hEW : Disjoint E W ↔ Disjoint E B := by
        constructor
        · exact fun h => disjoint_of_subset_right hBW h
        · intro h
          rw [disjoint_left] at h ⊢
          intro x hxE hxW
          rcases mem_union.mp (hWBD hxW) with hxB | hxD
          · exact h hxE hxB
          · exact disjoint_left.mp hED hxE hxD
      have hEA : Disjoint E A ↔ Disjoint E B ∧ Disjoint E (A \ B) := by
        rw [← disjoint_union_right, union_sdiff_of_subset hBA]
      simp only [hEW, hEA, Bool.decide_and]
    · have := numQueries_andThen_le (p s W) T' (charVec E)
      rw [mul_add, mul_one]
      omega

theorem indexSizeBound {S : Type} [Fintype I] [Fintype S] (d q : ℕ) (c : Finset I → S)
    (p : S → Finset I → DecisionTree I) (hp : DecidesWithIndex d q c p) (D U : Finset I)
    (hD : d ≤ D.card) (hUD : Disjoint U D) (t : ℕ) :
    hammingBallVolume U.card (d * t) ≤ Fintype.card S * hammingBallVolume U.card (q * t) := by
  classical
  set Z := U.powerset.filter fun G => (U \ G).card ≤ d * t
  have hZc : Z.card = hammingBallVolume U.card (d * t) := by
    rw [← card_smallSubsets]
    apply card_nbij' (fun G => U \ G) (fun G => U \ G)
    · intro G hG
      simp only [Z, coe_filter, mem_powerset, Set.mem_ofPred_eq] at hG
      simp only [smallSubsets, coe_filter, mem_powerset, Set.mem_ofPred_eq]
      exact ⟨sdiff_subset, hG.2⟩
    · intro G hG
      simp only [smallSubsets, coe_filter, mem_powerset, Set.mem_ofPred_eq] at hG
      simp only [Z, coe_filter, mem_powerset, Set.mem_ofPred_eq]
      exact ⟨sdiff_subset, by rw [Finset.sdiff_sdiff_eq_self hG.1]; exact hG.2⟩
    · intro G hG
      simp only [Z, coe_filter, mem_powerset, Set.mem_ofPred_eq] at hG
      exact Finset.sdiff_sdiff_eq_self hG.1
    · intro G hG
      simp only [smallSubsets, coe_filter, mem_powerset, Set.mem_ofPred_eq] at hG
      exact Finset.sdiff_sdiff_eq_self hG.1
  rw [← hZc]
  apply card_le_card_mul_hammingBallVolume Z U
    (fun G hG => (mem_powerset.mp (mem_filter.mp hG).1)) c (q * t)
  intro x hx
  obtain ⟨hxU, hxc⟩ := mem_filter.mp hx
  obtain ⟨T, hT⟩ := amplification hp D hD (c x) t (U \ x) hxc
  refine ⟨T, fun G hG hcG => ?_⟩
  have hGU : G ⊆ U := mem_powerset.mp (mem_filter.mp hG).1
  obtain ⟨h1, h2⟩ := hT G (disjoint_of_subset_left hGU hUD) hcG
  refine ⟨?_, h2⟩
  rw [h1]
  congr 1
  apply propext
  constructor
  · intro hd y hy
    by_contra hyx
    exact disjoint_left.mp hd hy (mem_sdiff.mpr ⟨hGU hy, hyx⟩)
  · intro hsub
    rw [disjoint_left]
    intro y hy hyUx
    exact (mem_sdiff.mp hyUx).2 (hsub hy)

theorem indexSizeWithoutComplement {S : Type} [Fintype I] [Fintype S] (d q t : ℕ)
    (c : Finset I → S) (p : S → Finset I → DecisionTree I) (hp : DecidesWithIndex d q c p)
    (hqd : q ≤ d) (hN : d + 3 * (d * t) ≤ Fintype.card I) :
    2 ^ ((d - q) * t) ≤ Fintype.card S := by
  obtain ⟨D, -, hDc⟩ := exists_subset_card_eq (s := (univ : Finset I)) (n := d)
    (by rw [card_univ]; omega)
  set U := univ \ D
  have hUc : U.card = Fintype.card I - d := by rw [card_sdiff_of_subset (subset_univ _), hDc,
    card_univ]
  have h1 := indexSizeBound d q c p hp D U hDc.ge sdiff_disjoint t
  have h2 := pow_mul_hammingBallVolume_le U.card (q * t) (d * t) (Nat.mul_le_mul_right _ hqd)
    (by rw [hUc]; omega)
  have h3 := one_le_hammingBallVolume U.card (q * t)
  rw [show d * t - q * t = (d - q) * t by rw [Nat.sub_mul]] at h2
  have h4 : 2 ^ ((d - q) * t) * hammingBallVolume U.card (q * t) ≤
      Fintype.card S * hammingBallVolume U.card (q * t) := h2.trans h1
  exact Nat.le_of_mul_le_mul_right h4 (by omega)

end B0093
