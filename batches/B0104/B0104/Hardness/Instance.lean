module

public import B0104.Exact
public import B0104.Statements.Main

@[expose] public section

namespace B0104

open Finset Statements
open scoped Classical

theorem replicate_append_false_inj : ∀ (a b : ℕ) (s t : List Bool),
    List.replicate a true ++ false :: s = List.replicate b true ++ false :: t → a = b ∧ s = t
  | 0, 0, s, t, h => ⟨rfl, by simpa using h⟩
  | 0, b + 1, s, t, h => by simp [List.replicate_succ] at h
  | a + 1, 0, s, t, h => by simp [List.replicate_succ] at h
  | a + 1, b + 1, s, t, h => by
      simp only [List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at h
      obtain ⟨h1, h2⟩ := replicate_append_false_inj a b s t h
      exact ⟨by rw [h1], h2⟩

theorem flatMap_finRange_inj : ∀ (m n : ℕ) (A A' : Fin m → Fin n → Bool),
    ((List.finRange m).flatMap fun i => (List.finRange n).map (A i)) =
      ((List.finRange m).flatMap fun i => (List.finRange n).map (A' i)) → A = A'
  | 0, _, _, _, _ => funext fun i => i.elim0
  | m + 1, n, A, A', h => by
      rw [List.finRange_succ, List.flatMap_cons, List.flatMap_cons] at h
      obtain ⟨h0, hrest⟩ := List.append_inj h (by simp)
      have e0 : A 0 = A' 0 := funext fun j => List.map_inj_left.mp h0 j (List.mem_finRange j)
      have hrest' : ((List.finRange m).flatMap fun i => (List.finRange n).map (A i.succ)) =
          ((List.finRange m).flatMap fun i => (List.finRange n).map (A' i.succ)) := by
        simpa [List.flatMap_map, Function.comp_def] using hrest
      have erest := flatMap_finRange_inj m n (fun i => A i.succ) (fun i => A' i.succ) hrest'
      funext i
      refine Fin.cases ?_ (fun k => ?_) i
      · rw [e0]
      · exact congrFun erest k

theorem encInstance_inj {m n r d m' n' r' d' : ℕ} {A : Fin m → Fin n → Bool}
    {A' : Fin m' → Fin n' → Bool} (h : encInstance m n r d A = encInstance m' n' r' d' A') :
    m = m' ∧ n = n' ∧ r = r' ∧ d = d' ∧ HEq A A' := by
  simp only [encInstance, List.append_assoc, List.singleton_append] at h
  obtain ⟨h1, h⟩ := replicate_append_false_inj m m' _ _ h
  subst h1
  obtain ⟨h2, h⟩ := replicate_append_false_inj n n' _ _ h
  subst h2
  obtain ⟨h3, h⟩ := replicate_append_false_inj r r' _ _ h
  obtain ⟨h4, h⟩ := replicate_append_false_inj d d' _ _ h
  exact ⟨rfl, rfl, h3, h4, heq_of_eq (flatMap_finRange_inj _ _ _ _ h)⟩

theorem supportRestrictedLang_encInstance (S : Set ℕ) (m n r d : ℕ)
    (A : Fin m → Fin n → Bool) :
    SupportRestrictedLang S (encInstance m n r d A) ↔ d ∈ S ∧
      ∃ W M : Matrix (Fin m) (Fin n) ℝ,
        (∀ i, 1 ≤ ∑ j, W i j ^ 2 ∧ ∀ j, W i j ≠ 0 → A i j = true) ∧
          M.rank ≤ r ∧ ∑ i, ∑ j, (W i j - M i j) ^ 2 ≤ d := by
  constructor
  · rintro ⟨m', n', r', d', A', hd, he, hW⟩
    obtain ⟨rfl, rfl, rfl, rfl, hA⟩ := encInstance_inj he
    obtain rfl := eq_of_heq hA
    exact ⟨hd, hW⟩
  · rintro ⟨hd, hW⟩
    exact ⟨m, n, r, d, A, hd, rfl, hW⟩

theorem zero_error_iff_cover {I J : Type*} [Fintype I] [Fintype J] (A : I → J → Bool) (r : ℕ) :
    (∃ W M : Matrix I J ℝ, (∀ i, 1 ≤ ∑ j, W i j ^ 2 ∧ ∀ j, W i j ≠ 0 → A i j = true) ∧
        M.rank ≤ r ∧ ∑ i, ∑ j, (W i j - M i j) ^ 2 ≤ ((0 : ℕ) : ℝ)) ↔
      ∃ B : Finset J, B.card ≤ r ∧ ∀ i, ∃ j ∈ B, A i j = true := by
  constructor
  · rintro ⟨W, M, hW, hM, hD⟩
    obtain ⟨B, hB, hsum⟩ := exists_cover_le (fun i j => A i j = true) (fun _ => 1) W M
      (fun i => ⟨by simpa using (hW i).1, (hW i).2⟩)
    have hsum' : ∑ i ∈ univ.filter (fun i => ∀ j ∈ B, ¬ A i j = true), (1 : ℝ) ^ 2 ≤
        ∑ i, ∑ j, (W i j - M i j) ^ 2 := by
      convert hsum
    refine ⟨B, hB.trans hM, fun i => ?_⟩
    by_contra hcon
    have key : (1 : ℝ) ≤ 0 := by
      have h := le_trans (Finset.single_le_sum (fun k _ => sq_nonneg (1 : ℝ))
        (Finset.mem_filter.mpr ⟨mem_univ i, fun j hj hA => hcon ⟨j, hj, hA⟩⟩)) (hsum'.trans hD)
      simpa using h
    linarith
  · rintro ⟨B, hB, hcov⟩
    obtain ⟨W, M, hW, hM, heq⟩ := exists_realisation (fun i j => A i j = true) (fun _ => 1)
      (fun i _ => by
        obtain ⟨j, _, hj⟩ := hcov i
        exact ⟨j, hj⟩) B
    have hzero : ∑ i ∈ univ.filter (fun i => ∀ j ∈ B, ¬ A i j = true), (1 : ℝ) ^ 2 = 0 :=
      Finset.sum_eq_zero fun i hi => by
        simp only [mem_filter, mem_univ, true_and] at hi
        obtain ⟨j, hj, hA⟩ := hcov i
        exact absurd hA (hi j hj)
    refine ⟨W, M, fun i => ⟨by simpa using (hW i).1, (hW i).2⟩,
      (rank_le_card_of_apply_eq_zero M B hM).trans hB, ?_⟩
    rw [heq]
    convert hzero.le
    simp

end B0104
