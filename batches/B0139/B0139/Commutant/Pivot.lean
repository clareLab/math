module

public import Mathlib.Algebra.BigOperators.Module
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

namespace B0139

open Module Finset

theorem abel_nonneg (x g : ℕ → ℝ) (N : ℕ) (hx : ∀ i, i + 1 < N → x (i + 1) ≤ x i)
    (hG : ∑ j ∈ range N, g j = 0)
    (hcut : ∀ i, i + 1 < N → x (i + 1) ≠ x i → 0 ≤ ∑ j ∈ range (i + 1), g j) :
    0 ≤ ∑ i ∈ range N, x i * g i := by
  have h := Finset.sum_range_by_parts x g N
  simp only [smul_eq_mul] at h
  rw [h, hG, mul_zero, zero_sub, ← Finset.sum_neg_distrib]
  refine Finset.sum_nonneg fun i hi => ?_
  have hi' : i + 1 < N := by
    rw [Finset.mem_range] at hi
    omega
  by_cases he : x (i + 1) = x i
  · rw [he, sub_self, zero_mul, neg_zero]
  · have h1 := hcut i hi' he
    have h2 := hx i hi'
    nlinarith

def lowerCount {N : ℕ} (T : Finset (Fin N)) (n : ℕ) : ℕ := (T.filter fun i => i.val < n).card

theorem lowerCount_succ {N : ℕ} (T : Finset (Fin N)) {n : ℕ} (hn : n < N) :
    lowerCount T (n + 1) = lowerCount T n + if (⟨n, hn⟩ : Fin N) ∈ T then 1 else 0 := by
  simp only [lowerCount, Finset.card_filter]
  have e : ∀ i ∈ T, (if i.val < n + 1 then 1 else 0 : ℕ) =
      (if i.val < n then 1 else 0) + if i = ⟨n, hn⟩ then 1 else 0 := by
    intro i _
    by_cases h1 : i.val < n
    · have h2 : i ≠ ⟨n, hn⟩ := fun h => by
        rw [h] at h1
        exact lt_irrefl n h1
      simp [h1, Nat.lt_succ_of_lt h1, h2]
    · by_cases h3 : i.val = n
      · have : i = ⟨n, hn⟩ := Fin.ext h3
        simp [this]
      · have h4 : ¬ i.val < n + 1 := by omega
        have h5 : i ≠ ⟨n, hn⟩ := fun h => h3 (by rw [h])
        simp [h1, h4, h5]
  rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, Finset.sum_ite_eq']

theorem lowerCount_zero {N : ℕ} (T : Finset (Fin N)) : lowerCount T 0 = 0 := by
  simp [lowerCount]

theorem lowerCount_of_le {N : ℕ} (T : Finset (Fin N)) {n : ℕ} (hn : N ≤ n) :
    lowerCount T n = T.card := by
  unfold lowerCount
  congr 1
  exact Finset.filter_true_of_mem fun i _ => lt_of_lt_of_le i.2 hn

noncomputable def indicatorWeight {N : ℕ} (T : Finset (Fin N)) (a b : ℝ) (n : ℕ) : ℝ :=
  if h : n < N then (if (⟨n, h⟩ : Fin N) ∈ T then a else b) else 0

theorem sum_indicatorWeight {N : ℕ} (T : Finset (Fin N)) (a b : ℝ) {k : ℕ} (hk : k ≤ N) :
    ∑ j ∈ range k, indicatorWeight T a b j = a * lowerCount T k + b * (k - lowerCount T k) := by
  induction k with
  | zero => simp [lowerCount_zero]
  | succ k ih =>
    have hk' : k < N := by omega
    rw [Finset.sum_range_succ, ih hk'.le, lowerCount_succ T hk']
    simp only [indicatorWeight, hk', ↓reduceDIte]
    split_ifs <;> push_cast <;> ring

theorem abel_admissible {N w : ℕ} (x : Fin N → ℝ) (hx : Antitone x) (T : Finset (Fin N))
    (hT : T.card = w)
    (hcut : ∀ n : ℕ, ∀ h1 : n + 1 < N, x ⟨n + 1, h1⟩ ≠ x ⟨n, by omega⟩ →
      w * (n + 1) ≤ N * lowerCount T (n + 1)) :
    (w : ℝ) * ∑ i, x i ≤ N * ∑ i ∈ T, x i := by
  set xN : ℕ → ℝ := fun n => if h : n < N then x ⟨n, h⟩ else 0
  set gN : ℕ → ℝ := indicatorWeight T ((N : ℝ) - w) (-(w : ℝ))
  have hsum : ∀ k, k ≤ N → ∑ j ∈ range k, gN j = N * lowerCount T k - w * k := by
    intro k hk
    rw [sum_indicatorWeight T _ _ hk]
    ring
  have hmain := abel_nonneg xN gN N
    (fun i hi => by
      simp only [xN, hi, show i < N by omega, ↓reduceDIte]
      exact hx (show (⟨i, by omega⟩ : Fin N) ≤ ⟨i + 1, hi⟩ from Nat.le_succ i))
    (by rw [hsum N le_rfl, lowerCount_of_le T le_rfl, hT]; ring)
    (fun i hi hne => by
      have hne' : x ⟨i + 1, hi⟩ ≠ x ⟨i, by omega⟩ := by
        simpa [xN, hi, show i < N by omega] using hne
      rw [hsum (i + 1) hi.le]
      have := hcut i hi hne'
      have : (w : ℝ) * (i + 1 : ℕ) ≤ N * lowerCount T (i + 1) := by exact_mod_cast this
      push_cast at this ⊢
      linarith)
  have e : ∑ i ∈ range N, xN i * gN i = ∑ i : Fin N, x i * gN i := by
    rw [← Fin.sum_univ_eq_sum_range (fun n => xN n * gN n) N]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [xN, i.2, ↓reduceDIte, Fin.eta]
  have e2 : ∑ i : Fin N, x i * gN i = N * ∑ i ∈ T, x i - w * ∑ i, x i := by
    have : ∀ i : Fin N, x i * gN i = (N : ℝ) * (if i ∈ T then x i else 0) - w * x i := by
      intro i
      simp only [gN, indicatorWeight, i.2, ↓reduceDIte, Fin.eta]
      split_ifs <;> ring
    simp_rw [this]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_ite_mem,
      Finset.univ_inter]
  rw [e, e2] at hmain
  linarith

noncomputable def pivotRows {N w : ℕ} (M : Matrix (Fin N) (Fin w) ℂ) : Finset (Fin N) := by
  classical
  exact Finset.univ.filter fun i => M i ∉ Submodule.span ℂ ((fun k => M k) '' {k | k < i})

theorem mem_pivotRows {N w : ℕ} (M : Matrix (Fin N) (Fin w) ℂ) (i : Fin N) :
    i ∈ pivotRows M ↔ M i ∉ Submodule.span ℂ ((fun k => M k) '' {k | k < i}) := by
  classical
  unfold pivotRows
  rw [Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]

noncomputable def rowSpan {N w : ℕ} (M : Matrix (Fin N) (Fin w) ℂ) (n : ℕ) :
    Submodule ℂ (Fin w → ℂ) :=
  Submodule.span ℂ ((fun k => M k) '' {k | k.val < n})

noncomputable def pivotSpan {N w : ℕ} (M : Matrix (Fin N) (Fin w) ℂ) (n : ℕ) :
    Submodule ℂ (Fin w → ℂ) :=
  Submodule.span ℂ ((fun k => M k) '' {k | k ∈ pivotRows M ∧ k.val < n})

theorem finrank_sup_span_singleton {m : ℕ} {W : Submodule ℂ (Fin m → ℂ)} {v : Fin m → ℂ}
    (hv : v ∉ W) :
    finrank ℂ ↥(W ⊔ Submodule.span ℂ {v}) = finrank ℂ W + 1 := by
  have hv0 : v ≠ 0 := fun h => hv (h ▸ W.zero_mem)
  have hinf : W ⊓ Submodule.span ℂ {v} = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    obtain ⟨hxW, hxv⟩ := Submodule.mem_inf.1 hx
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hxv
    rw [Submodule.mem_bot]
    by_contra hc
    have hc' : c ≠ 0 := fun h => hc (by rw [h, zero_smul])
    exact hv (by simpa [hc'] using W.smul_mem c⁻¹ hxW)
  have h := Submodule.finrank_sup_add_finrank_inf_eq W (Submodule.span ℂ {v})
  rw [hinf, finrank_bot, add_zero, finrank_span_singleton hv0] at h
  exact h

theorem image_lt_succ {N w : ℕ} (M : Matrix (Fin N) (Fin w) ℂ) {n : ℕ} (hn : n < N) :
    (fun k => M k) '' {k : Fin N | k.val < n + 1} =
      insert (M ⟨n, hn⟩) ((fun k => M k) '' {k : Fin N | k.val < n}) := by
  have : {k : Fin N | k.val < n + 1} = insert ⟨n, hn⟩ {k : Fin N | k.val < n} := by
    ext k
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Fin.ext_iff]
    omega
  rw [this, Set.image_insert_eq]

theorem rowSpan_pivot {N w : ℕ} (M : Matrix (Fin N) (Fin w) ℂ) (n : ℕ) :
    rowSpan M n = pivotSpan M n ∧ finrank ℂ ↥(rowSpan M n) = lowerCount (pivotRows M) n := by
  induction n with
  | zero =>
    have h0 : (fun k => M k) '' {k : Fin N | k.val < 0} = ∅ := by
      rw [Set.image_eq_empty]
      ext k
      simp
    have h1 : (fun k => M k) '' {k : Fin N | k ∈ pivotRows M ∧ k.val < 0} = ∅ := by
      rw [Set.image_eq_empty]
      ext k
      simp
    refine ⟨?_, ?_⟩
    · rw [rowSpan, pivotSpan, h0, h1]
    · rw [rowSpan, h0, Submodule.span_empty, finrank_bot, lowerCount_zero]
  | succ n ih =>
    by_cases hn : n < N
    · have hlt : {k : Fin N | k < ⟨n, hn⟩} = {k : Fin N | k.val < n} := by
        ext k
        simp [Fin.lt_def]
      have hrow : rowSpan M (n + 1) = rowSpan M n ⊔ Submodule.span ℂ {M ⟨n, hn⟩} := by
        rw [rowSpan, image_lt_succ M hn, Submodule.span_insert, sup_comm, rowSpan]
      by_cases hp : (⟨n, hn⟩ : Fin N) ∈ pivotRows M
      · have hnot : M ⟨n, hn⟩ ∉ rowSpan M n := by
          have := (mem_pivotRows M _).1 hp
          rwa [hlt] at this
        have hpiv : pivotSpan M (n + 1) = pivotSpan M n ⊔ Submodule.span ℂ {M ⟨n, hn⟩} := by
          have : {k : Fin N | k ∈ pivotRows M ∧ k.val < n + 1} =
              insert ⟨n, hn⟩ {k : Fin N | k ∈ pivotRows M ∧ k.val < n} := by
            ext k
            simp only [Set.mem_ofPred_eq, Set.mem_insert_iff]
            constructor
            · rintro ⟨hk, hk'⟩
              by_cases hkn : k.val = n
              · exact Or.inl (Fin.ext hkn)
              · exact Or.inr ⟨hk, by omega⟩
            · rintro (rfl | ⟨hk, hk'⟩)
              · exact ⟨hp, Nat.lt_succ_self n⟩
              · exact ⟨hk, by omega⟩
          rw [pivotSpan, this, Set.image_insert_eq, Submodule.span_insert, sup_comm, pivotSpan]
        refine ⟨by rw [hrow, hpiv, ih.1], ?_⟩
        rw [hrow, finrank_sup_span_singleton hnot, ih.2, lowerCount_succ _ hn]
        simp only [hp, ↓reduceIte]
      · have hin : M ⟨n, hn⟩ ∈ rowSpan M n := by
          have : ¬ M ⟨n, hn⟩ ∉ Submodule.span ℂ ((fun k => M k) '' {k | k < ⟨n, hn⟩}) :=
            fun h => hp ((mem_pivotRows M _).2 h)
          rw [not_not, hlt] at this
          exact this
        have hrow' : rowSpan M (n + 1) = rowSpan M n := by
          rw [hrow]
          exact sup_eq_left.2
            ((Submodule.span_singleton_le_iff_mem (M ⟨n, hn⟩) (rowSpan M n)).2 hin)
        have hpiv : pivotSpan M (n + 1) = pivotSpan M n := by
          have : {k : Fin N | k ∈ pivotRows M ∧ k.val < n + 1} =
              {k : Fin N | k ∈ pivotRows M ∧ k.val < n} := by
            ext k
            simp only [Set.mem_ofPred_eq]
            constructor
            · rintro ⟨hk, hk'⟩
              refine ⟨hk, ?_⟩
              by_contra hkn
              have : k = ⟨n, hn⟩ := Fin.ext (show k.val = n by omega)
              exact hp (this ▸ hk)
            · rintro ⟨hk, hk'⟩
              exact ⟨hk, by omega⟩
          rw [pivotSpan, this, pivotSpan]
        refine ⟨by rw [hrow', hpiv, ih.1], ?_⟩
        rw [hrow', ih.2, lowerCount_succ _ hn]
        simp only [hp, ↓reduceIte, add_zero]
    · have hs : ∀ m, n ≤ m → {k : Fin N | k.val < m} = Set.univ := by
        intro m hm
        ext k
        simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        omega
      have hs' : ∀ m, n ≤ m → {k : Fin N | k ∈ pivotRows M ∧ k.val < m} =
          {k : Fin N | k ∈ pivotRows M} := by
        intro m hm
        ext k
        simp only [Set.mem_ofPred_eq, and_iff_left_iff_imp]
        intro _
        omega
      have e1 : rowSpan M (n + 1) = rowSpan M n := by
        rw [rowSpan, rowSpan, hs n le_rfl, hs (n + 1) (Nat.le_succ n)]
      have e2 : pivotSpan M (n + 1) = pivotSpan M n := by
        rw [pivotSpan, pivotSpan, hs' n le_rfl, hs' (n + 1) (Nat.le_succ n)]
      have e3 : lowerCount (pivotRows M) (n + 1) = lowerCount (pivotRows M) n := by
        rw [lowerCount_of_le _ (by omega), lowerCount_of_le _ (by omega)]
      rw [e1, e2, e3]
      exact ih

theorem rowSpan_eq_span_rows {N w : ℕ} (M : Matrix (Fin N) (Fin w) ℂ) :
    rowSpan M N = Submodule.span ℂ (Set.range fun k => M k) := by
  rw [rowSpan]
  congr 1
  ext v
  simp

theorem pivotRows_card {N w : ℕ} (M : Matrix (Fin N) (Fin w) ℂ) :
    (pivotRows M).card = M.rank := by
  rw [Matrix.rank_eq_finrank_span_row]
  show _ = finrank ℂ ↥(Submodule.span ℂ (Set.range fun k => M k))
  rw [← rowSpan_eq_span_rows, (rowSpan_pivot M N).2,
    lowerCount_of_le _ le_rfl]

theorem pivotRows_linearIndependent {N w : ℕ} (M : Matrix (Fin N) (Fin w) ℂ) :
    LinearIndependent ℂ (fun k : pivotRows M => M k) := by
  rw [linearIndependent_iff_card_eq_finrank_span]
  have e : Set.range (fun k : pivotRows M => M k) =
      (fun k => M k) '' {k | k ∈ pivotRows M ∧ k.val < N} := by
    ext v
    simp only [Set.mem_range, Set.mem_image, Set.mem_ofPred_eq, Subtype.exists]
    constructor
    · rintro ⟨k, hk, rfl⟩
      exact ⟨k, ⟨hk, k.2⟩, rfl⟩
    · rintro ⟨k, ⟨hk, _⟩, rfl⟩
      exact ⟨k, hk, rfl⟩
  rw [e, Set.finrank, ← pivotSpan, ← (rowSpan_pivot M N).1, (rowSpan_pivot M N).2,
    lowerCount_of_le _ le_rfl, Fintype.card_coe]

theorem det_pivot_ne_zero {N w : ℕ} (M : Matrix (Fin N) (Fin w) ℂ) (h : (pivotRows M).card = w) :
    (M.submatrix ((pivotRows M).orderEmbOfFin h) id).det ≠ 0 := by
  have hli : LinearIndependent ℂ (M.submatrix ((pivotRows M).orderEmbOfFin h) id).row := by
    have := (pivotRows_linearIndependent M).comp
      (fun a => (⟨(pivotRows M).orderEmbOfFin h a, (pivotRows M).orderEmbOfFin_mem h a⟩ :
        pivotRows M))
      (fun a b hab => by
        have := congrArg Subtype.val hab
        exact ((pivotRows M).orderEmbOfFin h).injective this)
    exact this
  rw [Matrix.linearIndependent_row_iff_isUnit] at hli
  exact (Matrix.isUnit_iff_isUnit_det _).1 hli |>.ne_zero

end B0139
