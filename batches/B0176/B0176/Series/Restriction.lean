module

public import B0176.Series.FactorRelations

@[expose] public section

noncomputable section

namespace B0176.Series

open Matrix

universe u w

variable {K : Type u} [Field K] {X Z : Type w} {a b r l : ℕ} {A : Mat (Series K X) a b}

def pullback (f : Z → X) : Series K X →+* Series K Z where
  toFun g := ⟨fun w => g.coeff (w.map f)⟩
  map_one' := by
    ext w
    change (1 : Series K X).coeff (w.map f) = _
    rw [coeff_one, coeff_one, List.length_map]
  map_mul' g h := by
    ext w
    change (g * h).coeff (w.map f) = _
    rw [coeff_mul, List.length_map, coeff_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← List.map_take, ← List.map_drop]
  map_zero' := rfl
  map_add' _ _ := rfl

theorem pullback_mulVec (f : Z → X) (Y : Mat (Series K X) a l) (d : Fin l → Series K X) :
    (fun i => pullback f ((Y *ᵥ d) i)) = Y.map (pullback f) *ᵥ (fun j => pullback f (d j)) := by
  funext i
  simp [Matrix.mulVec, dotProduct, map_sum]

theorem pullback_C (f : Z → X) (c : K) : pullback f (C c) = C c := by
  ext w
  change (C c : Series K X).coeff (w.map f) = _
  rw [coeff_C, List.length_map, coeff_C]

theorem LeftFactor.pullback_map {P : Mat (Series K X) a r}
    (h : LeftFactor A P) (f : Z → X) : LeftFactor (A.map (pullback f)) (P.map (pullback f)) := by
  obtain ⟨Q, rfl⟩ := h
  exact ⟨Q.map (pullback f), Matrix.map_mul⟩

theorem InFactor.pullback_map {y : Fin a → Series K X} (h : InFactor A r y) (f : Z → X) :
    InFactor (A.map (pullback f)) r (fun i => pullback f (y i)) := by
  obtain ⟨P, hp, d, rfl⟩ := h
  exact ⟨_, hp.pullback_map f, _, pullback_mulVec f P d⟩

theorem FactorRelation.pullback_map {Y : Mat (Series K X) a l} {c : Fin l → K}
    (h : FactorRelation A r Y c) (f : Z → X) :
    FactorRelation (A.map (pullback f)) r (Y.map (pullback f)) c := by
  obtain ⟨P, hp, d, hd, he⟩ := h
  refine ⟨_, hp.pullback_map f, fun j => pullback f (d j), hd, ?_⟩
  have hh := congrArg (fun y : Fin a → Series K X => fun i => pullback f (y i)) he
  rw [pullback_mulVec, pullback_mulVec] at hh
  simpa only [pullback_C] using hh

def inclusion {J J' : Finset X} (h : J ⊆ J') : J → J' := fun x => ⟨x.val, h x.property⟩

theorem pullback_restrict {J J' : Finset X} (h : J ⊆ J') (g : Series K X) :
    pullback (inclusion h) (restrict J' g) = restrict J g := by
  ext w
  change g.coeff ((w.map (inclusion h)).map Subtype.val) = _
  rw [List.map_map]
  rfl

theorem map_restrict_inclusion {J J' : Finset X} (h : J ⊆ J') (Y : Mat (Series K X) a l) :
    (Y.map (restrict J')).map (pullback (inclusion h)) = Y.map (restrict J) :=
  Matrix.ext fun _ _ => pullback_restrict h _

theorem innerRank_restrict_mono (A : Mat (Series K X) a b) {J J' : Finset X} (h : J ⊆ J') :
    innerRank (A.map (restrict J)) ≤ innerRank (A.map (restrict J')) := by
  rw [← map_restrict_inclusion h A]
  exact innerRank_map_le _ _

theorem exists_maximal_restriction (A : Mat (Series K X) a b) :
    ∃ (J₀ : Finset X) (r : ℕ), ∀ J : Finset X, J₀ ⊆ J → innerRank (A.map (restrict J)) = r := by
  let R := fun J : Finset X => innerRank (A.map (restrict J))
  have hb : BddAbove (Set.range R) := ⟨b, by
    rintro _ ⟨J, rfl⟩
    exact innerRank_le_width _⟩
  obtain ⟨J₀, hJ₀⟩ := Nat.sSup_mem (Set.range_nonempty R) hb
  refine ⟨J₀, sSup (Set.range R), fun J hJ => le_antisymm (le_csSup hb ⟨J, rfl⟩) ?_⟩
  rw [← hJ₀]
  exact innerRank_restrict_mono A hJ

end B0176.Series
