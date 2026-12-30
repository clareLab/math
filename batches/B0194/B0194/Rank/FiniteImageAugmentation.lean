module

public import B0194.Rank.QuotientBound
public import B0194.Rank.SoficQuotient
public import B0194.Rank.RankDenominator
public import B0194.Rank.FellAbsorption

@[expose] public noncomputable section

namespace B0194

open Filter Topology MonoidAlgebra
open scoped Classical

universe u

variable {G : Type u} [Group G] {k : Subfield ℂ}
  (ha : ∀ m n (A : Mat (MonoidAlgebra k G) m n), (augRank A : ℝ) ≤ tau k A)

include ha in
theorem augmentation_le_tau_subgroup (H : Subgroup G) (m n : ℕ)
    (A : Mat (MonoidAlgebra k H) m n) : (augRank A : ℝ) ≤ tau k A := by
  have he (x : MonoidAlgebra k H) : augmentation (mapDomain H.subtype x) = augmentation x := by
    induction x using MonoidAlgebra.induction_linear with
    | zero => rw [mapDomain_zero, augmentation_zero, augmentation_zero]
    | add x y hx hy => rw [mapDomain_add, augmentation_add, augmentation_add, hx, hy]
    | single g a => rw [mapDomain_single, augmentation_single, augmentation_single]
  have hh := ha m n (A.map (mapDomain H.subtype))
  have hm : (A.map (mapDomain H.subtype)).map augmentation = A.map augmentation :=
    Matrix.ext fun i j => he (A i j)
  rw [tau_mapDomain_eq, vnRank_map_injective _ H.subtype_injective, augRank, hm] at hh
  exact hh

include ha in
theorem tau_mapDomain_le_of_amenable_range {Q : Type*} [Group Q] (q : G →* Q)
    (hq : IsAmenable q.range) {m n : ℕ} (A : Mat (MonoidAlgebra k G) m n) :
    tau k (A.map (mapDomain q)) ≤ tau k A := by
  have hh := (isCoamenable_ker_of_isAmenable q hq).quotient_bound
    (augmentation_le_tau_subgroup ha _) A
  have he : q.ker = (QuotientGroup.mk' q.ker).ker := (QuotientGroup.ker_mk' _).symm
  rw [tau_mapDomain_eq] at hh ⊢
  rwa [vnRank_map_eq_of_ker_eq _ _ he]

theorem amenable_of_fintype (L : Type*) [Group L] [Fintype L] : IsAmenable L := by
  intro S η hη
  refine ⟨Finset.univ, Finset.univ_nonempty, fun s _ => ?_⟩
  have he : Finset.univ.image (s * ·) = Finset.univ :=
    Finset.image_univ_of_surjective (Equiv.mulLeft s).surjective
  rw [he, symmDiff_self, Finset.bot_eq_empty, Finset.card_empty, Nat.cast_zero]
  positivity

include ha in
theorem FiniteQuotientFamily.regularRank_tendsto_of_augmentation
    {I : Type u} {l : Filter I} (P : FiniteQuotientFamily G I) (h : P.Growing l)
    {m n : ℕ} (A : Mat (MonoidAlgebra k G) m n) :
    Tendsto (fun i => regularRank ((A.map (toComplex k)).map (mapDomain (P.π i)))) l
      (𝓝 (tau k A)) := by
  refine tendsto_order.mpr ⟨fun _ hr => P.regularRank_lower_bound h _ hr, fun _ hr => ?_⟩
  apply Eventually.of_forall
  intro i
  have ham : IsAmenable (P.π i).range := amenable_of_fintype _
  have hh := tau_mapDomain_le_of_amenable_range ha (P.π i) ham A
  rw [tau_mapDomain_eq, vnRank_eq_regularRank] at hh
  exact hh.trans_lt hr

end B0194
