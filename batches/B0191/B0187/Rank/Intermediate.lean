module

public import B0187.Rank.Comparison
public import B0187.Rank.CountableSubring

@[expose] public section

namespace B0187

noncomputable section

open Statements

variable {R : Type*} [Ring R] {r : RankFunction R}

theorem exists_comparison_subring (hv : IsVonNeumannRegular R) (hc : StrictRankComparison r)
    (s : Set R) (hs : s.Countable) :
    ∃ B : Subring R, Countable B ∧ s ⊆ B ∧ IsVonNeumannRegular B ∧
      StrictRankComparison (r.comap B.subtype) ∧
      ∀ x : B, x ∈ Set.center B → (x : R) ∈ Set.center R := by
  classical
  choose g hg using hv
  have hex (x : R) : ∃ y : R, y * x = x * y → x ∈ Set.center R := by
    by_cases h : x ∈ Set.center R
    · exact ⟨0, fun _ => h⟩
    rw [Semigroup.mem_center_iff] at h
    push Not at h
    obtain ⟨y, hy⟩ := h
    exact ⟨y, fun he => (hy he).elim⟩
  choose z hz using hex
  have he (a b c d : ℕ) (X : Matrix (Fin a) (Fin b) R) (Y : Matrix (Fin c) (Fin d) R) :
      ∃ (P : Matrix (Fin a) (Fin c) R) (Q : Matrix (Fin d) (Fin b) R),
        r a b X < r c d Y → P * Y * Q = X := by
    by_cases h : r a b X < r c d Y
    · obtain ⟨P, Q, hPQ⟩ := hc X Y h
      exact ⟨P, Q, fun _ => hPQ⟩
    · exact ⟨0, 0, fun h' => (h h').elim⟩
  choose P Q hpq using he
  let F := fun a b c d X Y =>
    Set.range (fun ij : Fin a × Fin c => P a b c d X Y ij.1 ij.2) ∪
    Set.range (fun ij : Fin d × Fin b => Q a b c d X Y ij.1 ij.2) ∪
    Set.range (fun ij : Fin a × Fin b => g (X ij.1 ij.2)) ∪
    Set.range (fun ij : Fin a × Fin b => z (X ij.1 ij.2))
  obtain ⟨B, hB, hsub, h⟩ := exists_countable_subring s hs F fun _ _ _ _ _ _ =>
    (((Set.countable_range _).union (Set.countable_range _)).union (Set.countable_range _)).union
      (Set.countable_range _)
  have he' (x : B) := h 1 1 1 1 (Matrix.of fun _ _ => x) 0
  refine ⟨B, hB, hsub, ?_, ?_, ?_⟩
  · intro x
    have hg' : g x ∈ B := he' x (Or.inl (Or.inr ⟨(0, 0), rfl⟩))
    exact ⟨⟨g x, hg'⟩, Subtype.ext (hg x)⟩
  · intro a b c d X Y hlt
    let L := P a b c d (X.map B.subtype) (Y.map B.subtype)
    let M := Q a b c d (X.map B.subtype) (Y.map B.subtype)
    have hL (i j) : L i j ∈ B := h _ _ _ _ X Y (Or.inl (Or.inl (Or.inl ⟨(i, j), rfl⟩)))
    have hM (i j) : M i j ∈ B := h _ _ _ _ X Y (Or.inl (Or.inl (Or.inr ⟨(i, j), rfl⟩)))
    let L' : Matrix (Fin a) (Fin c) B := Matrix.of fun i j => ⟨L i j, hL i j⟩
    let M' : Matrix (Fin d) (Fin b) B := Matrix.of fun i j => ⟨M i j, hM i j⟩
    refine ⟨L', M', ?_⟩
    have hmap : (L' * Y * M').map B.subtype = X.map B.subtype := by
      rw [Matrix.map_mul, Matrix.map_mul]
      exact hpq _ _ _ _ _ _ hlt
    exact Matrix.ext fun i j => Subtype.ext (Matrix.ext_iff.mpr hmap i j)
  · intro x hx
    have hz' : z x ∈ B := he' x (Or.inr ⟨(0, 0), rfl⟩)
    exact hz x (congrArg Subtype.val (Semigroup.mem_center_iff.mp hx ⟨z x, hz'⟩))

end

end B0187
