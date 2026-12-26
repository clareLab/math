module

public import B0140.Parity.Facet
public import B0140.Construction.Realization

@[expose] public section

namespace B0140

open B0047

variable {L : Type} [Fintype L] [DecidableEq L]

def pivotStarWeight (M : Finset L) (h : L) (x : L) : ℕ :=
  if x = h then M.card - 3 else if x ∈ M then 1 else 0

def separatedCount (M : Finset L) (h : L) (X : Finset L) : ℕ :=
  ((M.erase h).filter fun q => (q ∈ X ↔ h ∉ X)).card

def evenClosure (h : L) (T : Finset L) : Finset L :=
  if T.card % 2 = 0 then T else insert h T

omit [Fintype L] in
theorem parityTable_empty : parityTable (∅ : Finset L) = 0 := by
  funext X
  simp [parityTable]

omit [Fintype L] in
theorem parityTable_pair_apply {h q : L} (hq : q ≠ h) (X : Finset L) :
    parityTable {h, q} X = if (q ∈ X ↔ h ∉ X) then 1 else 0 := by
  rw [parityTable, Finset.inter_comm, ← Finset.filter_mem_eq_inter]
  by_cases hh : h ∈ X <;> by_cases hqX : q ∈ X <;>
    simp [Finset.filter_insert, Finset.filter_singleton, hh, hqX, hq.symm]

omit [Fintype L] in
theorem sum_parityTable_pair (M : Finset L) (h : L) (X : Finset L) :
    ∑ q ∈ M.erase h, parityTable {h, q} X = (separatedCount M h X : ℝ) := by
  rw [Finset.sum_congr rfl fun q hq => parityTable_pair_apply (Finset.ne_of_mem_erase hq) X,
    Finset.sum_boole, separatedCount]

omit [Fintype L] in
theorem sum_pivotStarWeight (M : Finset L) (h : L) (Y : Finset L) :
    ∑ x ∈ Y, pivotStarWeight M h x =
      (if h ∈ Y then M.card - 3 else 0) + ((M.erase h).filter fun q => q ∈ Y).card := by
  have e : ∀ x, pivotStarWeight M h x =
      (if x = h then M.card - 3 else 0) + if x ∈ M.erase h then 1 else 0 := by
    intro x
    unfold pivotStarWeight
    by_cases hx : x = h <;> simp [hx, Finset.mem_erase]
  simp only [e, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_boole, Nat.cast_id]
  congr 1
  rw [Finset.filter_mem_eq_inter, Finset.filter_mem_eq_inter, Finset.inter_comm]

theorem starCut_pivotStarWeight {M : Finset L} {h : L} (hh : h ∈ M) (hm : 4 ≤ M.card)
    (X : Finset L) :
    starCut (pivotStarWeight M h) X =
      (separatedCount M h X : ℝ) - 2 * if separatedCount M h X = M.card - 1 then 1 else 0 := by
  have hab : ((M.erase h).filter fun q => q ∈ X).card +
      ((M.erase h).filter fun q => ¬ q ∈ X).card = M.card - 1 := by
    rw [Finset.card_filter_add_card_filter_not, Finset.card_erase_of_mem hh]
  have hc : ((M.erase h).filter fun q => q ∈ Xᶜ) =
      ((M.erase h).filter fun q => ¬ q ∈ X) := by
    simp only [Finset.mem_compl]
  unfold starCut
  rw [← Nat.cast_sum, ← Nat.cast_sum, sum_pivotStarWeight, sum_pivotStarWeight, hc, ← Nat.cast_min]
  by_cases hX : h ∈ X
  · have hs : separatedCount M h X = ((M.erase h).filter fun q => ¬ q ∈ X).card := by
      unfold separatedCount
      simp only [hX, not_true_eq_false, iff_false]
    have hX' : ¬ h ∈ Xᶜ := by simp [hX]
    rw [ite_eq_left hX, ite_eq_right hX', hs]
    split_ifs with h1
    · have e : min (M.card - 3 + ((M.erase h).filter fun q => q ∈ X).card)
          (0 + ((M.erase h).filter fun q => ¬ q ∈ X).card) =
          ((M.erase h).filter fun q => ¬ q ∈ X).card - 2 := by omega
      rw [e, Nat.cast_sub (by omega)]
      norm_num
    · have e : min (M.card - 3 + ((M.erase h).filter fun q => q ∈ X).card)
          (0 + ((M.erase h).filter fun q => ¬ q ∈ X).card) =
          ((M.erase h).filter fun q => ¬ q ∈ X).card := by omega
      rw [e]
      ring
  · have hs : separatedCount M h X = ((M.erase h).filter fun q => q ∈ X).card := by
      unfold separatedCount
      simp only [hX, not_false_eq_true, iff_true]
    have hX' : h ∈ Xᶜ := by simp [hX]
    rw [ite_eq_right hX, ite_eq_left hX', hs]
    split_ifs with h1
    · have e : min (0 + ((M.erase h).filter fun q => q ∈ X).card)
          (M.card - 3 + ((M.erase h).filter fun q => ¬ q ∈ X).card) =
          ((M.erase h).filter fun q => q ∈ X).card - 2 := by omega
      rw [e, Nat.cast_sub (by omega)]
      norm_num
    · have e : min (0 + ((M.erase h).filter fun q => q ∈ X).card)
          (M.card - 3 + ((M.erase h).filter fun q => ¬ q ∈ X).card) =
          ((M.erase h).filter fun q => q ∈ X).card := by omega
      rw [e]
      ring

def signAt (X : Finset L) (x : L) : ℝ := if x ∈ X then -1 else 1

omit [Fintype L] in
theorem signAt_sq (X : Finset L) (x : L) : signAt X x * signAt X x = 1 := by
  unfold signAt
  split_ifs <;> norm_num

omit [Fintype L] in
theorem signAt_pow (X : Finset L) (x : L) (n : ℕ) :
    signAt X x ^ n = if n % 2 = 0 then 1 else signAt X x := by
  rcases Nat.even_or_odd n with hn | hn
  · rw [ite_eq_left (Nat.even_iff.mp hn)]
    obtain ⟨r, rfl⟩ := hn
    rw [pow_add, ← mul_pow, signAt_sq, one_pow]
  · rw [ite_eq_right (by have := Nat.odd_iff.mp hn; omega)]
    obtain ⟨r, rfl⟩ := hn
    rw [pow_succ, pow_mul, sq, signAt_sq, one_pow, one_mul]

omit [Fintype L] in
theorem neg_one_pow_mul_characterTable_evenClosure {h : L} {T : Finset L} (hT : h ∉ T)
    (X : Finset L) :
    (-1 : ℝ) ^ T.card * characterTable (evenClosure h T) X =
      ∏ q ∈ T, -(signAt X h * signAt X q) := by
  have e : ∏ q ∈ T, -(signAt X h * signAt X q) =
      (-1 : ℝ) ^ T.card * (signAt X h ^ T.card * ∏ q ∈ T, signAt X q) := by
    rw [← Finset.prod_const, ← Finset.prod_const, ← Finset.prod_mul_distrib,
      ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun q _ => by ring
  rw [e, signAt_pow]
  unfold evenClosure characterTable
  split_ifs with h1
  · rw [one_mul]
    rfl
  · rw [Finset.prod_insert hT]
    rfl

omit [Fintype L] in
theorem sum_powerset_neg_one_pow {S : Finset L} (hS : S.Nonempty) :
    ∑ T ∈ S.powerset, (-1 : ℝ) ^ T.card = 0 := by
  have h2 := Finset.prod_add (fun _ : L => (-1 : ℝ)) (fun _ => 1) S
  simp only [Finset.prod_const_one, mul_one, Finset.prod_const] at h2
  rw [← h2, neg_add_cancel, zero_pow (Finset.card_ne_zero.mpr hS)]

omit [Fintype L] in
theorem sum_signed_parityTable {M : Finset L} {h : L} (hh : h ∈ M) (hm : 2 ≤ M.card)
    (X : Finset L) :
    ∑ T ∈ (M.erase h).powerset, (-1 : ℝ) ^ T.card * parityTable (evenClosure h T) X =
      -(2 : ℝ) ^ (M.card - 2) * if separatedCount M h X = M.card - 1 then 1 else 0 := by
  have hne : (M.erase h).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem hh]
    omega
  have e1 : ∀ T ∈ (M.erase h).powerset,
      (-1 : ℝ) ^ T.card * parityTable (evenClosure h T) X =
        ((-1 : ℝ) ^ T.card - ∏ q ∈ T, -(signAt X h * signAt X q)) / 2 := by
    intro T hT
    have hhT : h ∉ T := fun h' => by
      have := Finset.mem_powerset.mp hT h'
      simp at this
    rw [← neg_one_pow_mul_characterTable_evenClosure hhT, characterTable_eq]
    ring
  rw [Finset.sum_congr rfl e1, ← Finset.sum_div, Finset.sum_sub_distrib,
    sum_powerset_neg_one_pow hne, zero_sub]
  have h2 := Finset.prod_add (fun q => -(signAt X h * signAt X q)) (fun _ => (1 : ℝ)) (M.erase h)
  simp only [Finset.prod_const_one, mul_one] at h2
  rw [← h2]
  have e2 : ∀ q ∈ M.erase h, -(signAt X h * signAt X q) + 1 =
      if (q ∈ X ↔ h ∉ X) then 2 else 0 := by
    intro q _
    unfold signAt
    by_cases hX : h ∈ X <;> by_cases hq : q ∈ X <;> simp [hX, hq] <;> norm_num
  rw [Finset.prod_congr rfl e2]
  have hcard : (M.erase h).card = M.card - 1 := Finset.card_erase_of_mem hh
  by_cases hall : ∀ q ∈ M.erase h, (q ∈ X ↔ h ∉ X)
  · have hs : separatedCount M h X = M.card - 1 := by
      rw [separatedCount, Finset.filter_true_of_mem hall, hcard]
    rw [Finset.prod_congr rfl fun q hq => ite_eq_left (hall q hq), Finset.prod_const, hcard,
      ite_eq_left hs]
    have e3 : M.card - 1 = (M.card - 2) + 1 := by omega
    rw [e3, pow_succ]
    ring
  · obtain ⟨q, hq, hsep⟩ : ∃ q ∈ M.erase h, ¬ (q ∈ X ↔ h ∉ X) := by
      by_contra hc
      exact hall fun q hq => by_contra fun hn => hc ⟨q, hq, hn⟩
    have hs : separatedCount M h X ≠ M.card - 1 := by
      intro hs
      rw [separatedCount, ← hcard] at hs
      have hfe := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) hs.ge
      rw [← hfe] at hq
      exact hsep (Finset.mem_filter.mp hq).2
    rw [Finset.prod_eq_zero hq (ite_eq_right hsep), ite_eq_right hs]
    ring

theorem pivotStarWeight_expansion {M : Finset L} {h : L} (hh : h ∈ M) (hm : 4 ≤ M.card) :
    (2 : ℝ) ^ (M.card - 3) • (starCut (pivotStarWeight M h) - ∑ q ∈ M.erase h, parityTable {h, q}) =
      ∑ T ∈ (M.erase h).powerset, (-1 : ℝ) ^ T.card • parityTable (evenClosure h T) := by
  funext X
  simp only [Pi.smul_apply, Pi.sub_apply, Finset.sum_apply, smul_eq_mul]
  rw [starCut_pivotStarWeight hh hm, sum_parityTable_pair, sum_signed_parityTable hh (by omega)]
  have e3 : M.card - 2 = (M.card - 3) + 1 := by omega
  rw [e3, pow_succ]
  ring

theorem parityTable_mem_of_pivotStarWeight {S : Submodule ℝ (Finset L → ℝ)} {E : Finset L} {h : L}
    (hh : h ∈ E) (hm : 4 ≤ E.card) (heven : E.card % 2 = 0)
    (hW : starCut (pivotStarWeight E h) ∈ S) (hpair : ∀ q ∈ E.erase h, parityTable {h, q} ∈ S)
    (hsub : ∀ E' : Finset L, E' ⊂ E → E'.Nonempty → E'.card % 2 = 0 → parityTable E' ∈ S) :
    parityTable E ∈ S := by
  have hsub' : ∀ E' : Finset L, E' ⊂ E → E'.card % 2 = 0 → parityTable E' ∈ S := by
    intro E' hE' he'
    rcases E'.eq_empty_or_nonempty with rfl | hne
    · rw [parityTable_empty]
      exact S.zero_mem
    · exact hsub E' hE' hne he'
  have hexp := pivotStarWeight_expansion hh hm
  have hmem : (E.erase h) ∈ (E.erase h).powerset := Finset.mem_powerset_self _
  rw [← Finset.add_sum_erase _ _ hmem] at hexp
  have hcard : (E.erase h).card = E.card - 1 := Finset.card_erase_of_mem hh
  have htop : evenClosure h (E.erase h) = E := by
    rw [evenClosure, ite_eq_right (by omega), Finset.insert_erase hh]
  have hsign : (-1 : ℝ) ^ (E.erase h).card = -1 := by
    rw [hcard]
    exact Odd.neg_one_pow (Nat.odd_iff.mpr (by omega))
  rw [htop, hsign, neg_one_smul] at hexp
  have hrest : ∑ T ∈ ((E.erase h).powerset).erase (E.erase h),
      (-1 : ℝ) ^ T.card • parityTable (evenClosure h T) ∈ S := by
    refine S.sum_mem fun T hT => S.smul_mem _ ?_
    obtain ⟨hTne, hT⟩ := Finset.mem_erase.mp hT
    have hTsub := Finset.mem_powerset.mp hT
    have hTs : T ⊂ E.erase h := Finset.ssubset_iff_subset_ne.mpr ⟨hTsub, hTne⟩
    have hTlt := Finset.card_lt_card hTs
    have hhT : h ∉ T := fun h' => by simpa using hTsub h'
    unfold evenClosure
    split_ifs with he
    · exact hsub' T (Finset.ssubset_of_ssubset_of_subset hTs (Finset.erase_subset h E)) he
    · refine hsub' _ (Finset.ssubset_iff_subset_ne.mpr ⟨?_, fun heq => ?_⟩) ?_
      · exact Finset.insert_subset hh (hTsub.trans (Finset.erase_subset h E))
      · have := congrArg Finset.card heq
        rw [Finset.card_insert_of_notMem hhT] at this
        omega
      · rw [Finset.card_insert_of_notMem hhT]
        omega
  have hlhs : (2 : ℝ) ^ (E.card - 3) •
      (starCut (pivotStarWeight E h) - ∑ q ∈ E.erase h, parityTable {h, q}) ∈ S :=
    S.smul_mem _ (S.sub_mem hW (S.sum_mem hpair))
  have e : parityTable E = ∑ T ∈ ((E.erase h).powerset).erase (E.erase h),
      (-1 : ℝ) ^ T.card • parityTable (evenClosure h T) -
      (2 : ℝ) ^ (E.card - 3) •
        (starCut (pivotStarWeight E h) - ∑ q ∈ E.erase h, parityTable {h, q}) := by
    rw [hexp]
    abel
  rw [e]
  exact S.sub_mem hrest hlhs

end B0140
