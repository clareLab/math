module

public import B0192.Hughes.LaurentTwist

@[expose] public section

namespace B0192

open Filter SkewLaurentSeries

variable {U G D R I : Type*} [Group U] [Group G] [DivisionRing D] [Ring R]
  {deg : U →* G} {φ : U →* Dˣ} {H : Subgroup G}

theorem isCosetIndependent_of_eventually_rank (l : Ultrafilter I)
    (χ : I → H →* Multiplicative ℤ) (f : R →+* D) (g : I → R →+* CentralLaurentSeries D)
    (hu : ∀ u, deg u ∈ H → ∃ r, f r = φ u ∧ ∀ i, g i r = laurentTwist χ deg φ u i)
    (hr : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) R),
      ∀ᶠ i in l, rightRank (A.map (g i)) = rightRank (A.map f)) :
    IsCosetIndependent deg φ H ((eventualKernel l χ).map H.subtype) := by
  let E := fun _ : I => CentralLaurentSeries D
  let _ := ultraproductDivisionRing l E
  let q := reducedMap l E
  let p := q.comp (RingHom.pi g)
  let e := (reducedDiagonal (R := CentralLaurentSeries D) (l : Filter I)).comp (C 1)
  have he (n : ℕ) (A : Matrix (Fin n) (Fin n) R) : IsUnit (A.map f) ↔ IsUnit (A.map p) := by
    let B := A.map (RingHom.pi g)
    obtain ⟨i, hi, hi'⟩ := ((hr n A).and (eventually_columnRank_eq l E B)).exists
    rw [rightRank_eq_columnRank, rightRank_eq_columnRank] at hi
    rw [isUnit_iff_columnRank_eq, isUnit_iff_columnRank_eq, ← hi]
    change columnRank (A.map (g i)) = columnRank (A.map p) at hi'
    rw [hi']
  intro ι
  refine isCosetIndependent_of_twist (isUnit_map_iff_of_fin he) e
    (fun u => q (laurentTwist χ deg φ u)) ?_ (Subgroup.map_subtype_le _)
    (fun u h => laurentTwist_of_mem l χ deg φ h) ?_ (ι := ι)
  · intro u h
    obtain ⟨r, hr', hg⟩ := hu u h
    have hp : p r = q (laurentTwist χ deg φ u) := congrArg q (funext hg)
    rw [← hp, ← hr']
    exact corresponds_map r
  · intro κ s u h hsep c hz
    exact eq_zero_of_laurentTwist l χ s u h hsep c hz

def HasRankPreservingTwists (deg : U →* G) (φ : U →* Dˣ) (H : Subgroup G) (f : R →+* D) :
    Prop :=
  ∃ r : U → R, (∀ u, deg u ∈ H → f (r u) = φ u) ∧
  ∀ s : Finset (Σ n : ℕ, Matrix (Fin n) (Fin n) R),
    ∃ (α : H →* Multiplicative ℤ) (g : R →+* CentralLaurentSeries D), (∃ x, α x ≠ 1) ∧
      (∀ u, deg u ∈ H → g (r u) = single (φ u : D) (characterExponent α (deg u))) ∧
      ∀ a ∈ s, rightRank (a.2.map g) = rightRank (a.2.map f)

theorem HasRankPreservingTwists.exists_powerIndependentAlong [IsMulFG H] {f : R →+* D}
    (h : HasRankPreservingTwists deg φ H f) (hd : Function.Surjective deg) :
    ∃ α : H →* Multiplicative ℤ, Function.Surjective α ∧ IsPowerIndependentAlong deg φ α := by
  classical
  obtain ⟨r, hr, h⟩ := h
  choose χ g hn hu he using h
  let I := Finset (Σ n : ℕ, Matrix (Fin n) (Fin n) R)
  let l := Ultrafilter.of (atTop : Filter I)
  apply exists_powerIndependentAlong_of_eventualKernel (l := (l : Filter I)) hd hn
  refine isCosetIndependent_of_eventually_rank l χ f g
    (fun u h' => ⟨r u, hr u h', fun i => hu i u h'⟩) ?_
  intro n A
  filter_upwards [(eventually_ge_atTop ({⟨n, A⟩} : I)).filter_mono (Ultrafilter.of_le _)]
    with s hs
  exact he s ⟨n, A⟩ (hs (Finset.mem_singleton_self _))

end B0192
