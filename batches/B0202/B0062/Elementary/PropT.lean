-- Modified for clarelab/math batch B0062: contains a lemma adapted from
-- nonempty_kazhdanPair_of_real in lean/HNS/PropT.lean of peterburton1728/hyperlinear-not-sofic
-- (Apache-2.0), commit 5aab82506f6a044e7034a625f7701a721e1283b5; see NOTICE.
module

public import B0062.Statements.Main
public import GroupApproximation.Pestov91.Kazhdan
public import NonSoficSlice.Part1

@[expose] public section

namespace B0062

open Statements GroupApproximation

theorem hasPropertyT_of_real {G : Type} [Group G] (h : HasKazhdanPropertyT.{0, 0} G) :
    HasPropertyT G := by
  obtain ⟨Q, ε, hε, hQ⟩ := h
  refine ⟨Q, ε, hε, ?_⟩
  intro H _ _ _ π ξ hξ hnear
  let : InnerProductSpace ℝ H := InnerProductSpace.complexToReal
  let ρ : G →* (H ≃ₗᵢ[ℝ] H) :=
    { toFun := fun g =>
        { toLinearEquiv := (π g).toLinearEquiv.restrictScalars ℝ
          norm_map' := (π g).norm_map }
      map_one' := by
        apply LinearIsometryEquiv.ext
        intro x
        show (π 1) x = x
        rw [map_one]
        rfl
      map_mul' := by
        intro g g'
        apply LinearIsometryEquiv.ext
        intro x
        show (π (g * g')) x = (π g) ((π g') x)
        rw [map_mul]
        rfl }
  obtain ⟨y, hy, hinv⟩ := hQ H ρ ξ hξ (fun q hq => hnear q hq)
  exact ⟨y, hy, fun g => hinv g⟩

theorem kazhdanPair_of_hasPropertyT {G : Type} [Group G] (h : HasPropertyT G) :
    Nonempty (SoficGroups.KazhdanPair.{0, 0} G) := by
  obtain ⟨Q, κ, hκ, hQ⟩ := h
  exact ⟨{ generators := Q, kazhdanConstant := κ, positive := hκ, invariant := hQ }⟩

theorem hasPropertyT_elementaryGroup {A : Type} [Ring A] (hA : IsFinitelyGeneratedRing A)
    {n : ℕ} (hn : 3 ≤ n) {S : Type} [Group S] (f : elementaryGroup (Fin n) A →* S)
    (hf : Function.Surjective f) : HasPropertyT S :=
  hasPropertyT_of_real (Pestov91.hasKazhdanPropertyT_of_surjective hA hn f hf)

end B0062
