module

public import B0181.Representation.GateTriples

@[expose] public section

noncomputable section

open B0178

namespace B0181

open GatePoint

variable {α : Type} {L : Set (Set α)}

theorem triple_not_subset_of_notMem (hL : IsPartialLinearSpace L)
    {a b c : α} {ℓ : Set α} (hl : ℓ ∈ L) (ha : a ∉ ℓ) (hb : b ∈ ℓ) (hc : c ∈ ℓ)
    (hbc : b ≠ c) : ∀ l ∈ L, ¬ {a, b, c} ⊆ l := by
  intro l h hsub
  have he := hL l h ℓ hl b c hbc (hsub (by simp)) (hsub (by simp)) hb hc
  exact ha (he ▸ hsub (by simp : a ∈ ({a, b, c} : Set α)))

theorem ncard_triple_of_notMem {a b c : α} {ℓ : Set α} (ha : a ∉ ℓ) (hb : b ∈ ℓ)
    (hc : c ∈ ℓ) (hbc : b ≠ c) : ({a, b, c} : Set α).ncard = 3 :=
  Set.ncard_eq_three.mpr ⟨a, b, c, fun e => ha (e.symm ▸ hb), fun e => ha (e.symm ▸ hc),
    hbc, rfl⟩

namespace GateSystem

variable {Λ A M : Type} {S : GateSystem Λ A M}

theorem triple_of_not_isLinePoint (hS : S.IsAdmissible) {a b c : GatePoint Λ A M}
    (ha : ¬ IsLinePoint a) (hb : IsLinePoint b) (hc : IsLinePoint c) (hbc : b ≠ c) :
    ({a, b, c} : Set _).ncard = 3 ∧ ∀ l ∈ S.lines, ¬ {a, b, c} ⊆ l :=
  ⟨ncard_triple_of_notMem (ℓ := commonLine) ha hb hc hbc,
    triple_not_subset_of_notMem (isPartialLinearSpace_lines hS) (ℓ := commonLine)
      (.inl rfl) ha hb hc hbc⟩

theorem exists_triple (hS : S.IsAdmissible) {a : GatePoint Λ A M} (ha : ¬ IsLinePoint a) :
    ∃ T : Set (GatePoint Λ A M), T.ncard = 3 ∧ ∀ ℓ ∈ S.lines, ¬ T ⊆ ℓ :=
  ⟨{a, zero, infinity}, triple_of_not_isLinePoint hS ha (b := zero) (c := infinity)
    trivial trivial (by simp)⟩

variable [Finite Λ] [Finite A] [Finite M]

def matroid (S : GateSystem Λ A M) (hS : S.IsAdmissible) : Matroid (GatePoint Λ A M) :=
  matroidOfLines S.lines (isPartialLinearSpace_lines hS)

theorem isSimpleRankThree (hS : S.IsAdmissible) {a : GatePoint Λ A M} (ha : ¬ IsLinePoint a) :
    IsSimpleRankThree (S.matroid hS) :=
  isSimpleRankThree_matroidOfLines (exists_triple hS ha)

theorem isBase_of_not_isLinePoint (hS : S.IsAdmissible) {a b c : GatePoint Λ A M}
    (ha : ¬ IsLinePoint a) (hb : IsLinePoint b) (hc : IsLinePoint c) (hbc : b ≠ c) :
    (S.matroid hS).IsBase {a, b, c} :=
  (isBase_matroidOfLines_iff (exists_triple hS ha)).mpr
    (triple_of_not_isLinePoint hS ha hb hc hbc)

theorem isBase_of_notMem (hS : S.IsAdmissible) {a b c d : GatePoint Λ A M}
    (hd : ¬ IsLinePoint d) {ℓ : Set (GatePoint Λ A M)} (hl : ℓ ∈ S.lines)
    (ha : a ∉ ℓ) (hb : b ∈ ℓ) (hc : c ∈ ℓ) (hbc : b ≠ c) :
    (S.matroid hS).IsBase {a, b, c} :=
  (isBase_matroidOfLines_iff (exists_triple hS hd)).mpr
    ⟨ncard_triple_of_notMem ha hb hc hbc,
      triple_not_subset_of_notMem (isPartialLinearSpace_lines hS) hl ha hb hc hbc⟩

theorem not_isBase_of_mem (hS : S.IsAdmissible) {a b c d : GatePoint Λ A M}
    (hd : ¬ IsLinePoint d) {ℓ : Set (GatePoint Λ A M)} (hl : ℓ ∈ S.lines)
    (ha : a ∈ ℓ) (hb : b ∈ ℓ) (hc : c ∈ ℓ) : ¬ (S.matroid hS).IsBase {a, b, c} := by
  intro h
  exact ((isBase_matroidOfLines_iff (exists_triple hS hd)).mp h).2 ℓ hl
    (by simp [Set.insert_subset_iff, ha, hb, hc])

end GateSystem

end B0181
