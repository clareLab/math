-- Contains code adapted from openai/math (Apache License 2.0), changed by clareLab.
import B0008.Statements.Attachment
import OAI.LinearAlgebra.SpectralBooks.GridPriceRealization

namespace B0008

open OAI.LinearAlgebra.SpectralBooks OAI.MatrixMultiplication
open OAI.LinearAlgebra.SpectralBooks.SiteTensor
open OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors
open OAI.LinearAlgebra.SpectralBooks.PermutationStretch
open scoped Classical

noncomputable section

variable {K : Type} [Field K]

theorem price_congr_of_class {I : Type} [Fintype I] [Nonempty I] {Y : Type} [MetricSpace Y]
    (Q : SpectralPlacementPrices K Y) {T V : Raw.{0} I K} (he : ofRaw T = ofRaw V) (x : I → Y) :
    Q.price T x = Q.price V x := by
  obtain ⟨g, _, hg⟩ := Q.exists_spectralPrice_of_placement x
  rw [hg, hg, he]

theorem price_of_class_group {S I : Type} [Fintype S] [Nonempty S] [Fintype I] {Y : Type}
    [MetricSpace Y] (Q : SpectralPlacementPrices K Y) {R : Raw.{0} S K} {T : Raw.{0} I K}
    {s : I → S} (h : ofRaw R = ofRaw (T.group s)) (x : S → Y) :
    Q.price R x = Q.price T (x ∘ s) :=
  (price_congr_of_class Q h x).trans (Q.group T s x).symm

theorem price_diagonal_group {S A : Type} [Fintype S] [Fintype A] [Nonempty A] {Y : Type}
    [MetricSpace Y] (Q : SpectralPlacementPrices K Y) (s : A → S) (x : S → Y) :
    Q.price ((Raw.diagonal A K (Fin 2)).group s) x =
      Q.diagonal (Finset.univ.image (x ∘ s)) := by
  rw [← Q.group, Q.price_binaryDiagonal_eq]

theorem price_diagonal_pair {S : Type} [Fintype S] {Y : Type} [MetricSpace Y]
    (Q : SpectralPlacementPrices K Y) (s t : S) (x : S → Y) :
    Q.price ((Raw.diagonal (Fin 2) K (Fin 2)).group ![s, t]) x = dist (x s) (x t) := by
  rw [← Q.group, Q.wire]
  simp

theorem classPrice_smul {I : Type} [Fintype I] [Nonempty I] (g : NonzeroProduct.{0} I K →+ ℝ)
    (r : ℝ) (t : TensorClass.{0} I K) : classPrice (r • g) t = r * classPrice g t := by
  by_cases ht : t = 0 <;> simp [classPrice, ht]

theorem classPrice_ofRaw_zero {I : Type} [Fintype I] [Nonempty I]
    (g : NonzeroProduct.{0} I K →+ ℝ) (T : Raw.{0} I K) (hT : T.coeff = 0) :
    classPrice g (ofRaw T) = 0 := by
  rw [(ofRaw_eq_zero_iff T).mpr hT]
  simp [classPrice]

theorem isSpectralPrice_smul {I : Type} [Fintype I] [Nonempty I]
    {g : NonzeroProduct.{0} I K →+ ℝ} (hg : IsSpectralPrice unit_le_nonzeroClass g) {r : ℝ}
    (hr : 0 < r) : IsSpectralPrice unit_le_nonzeroClass (r • g) := by
  rcases hg with rfl | ⟨f, c, hc, rfl⟩
  · exact Or.inl (smul_zero r)
  · exact Or.inr ⟨f, r * c, mul_pos hr hc, smul_smul r c _⟩

theorem group_leg_subsingleton {L I J : Type} [Fintype I] (T : Raw.{0} I L) (σ : I → J) (j : J)
    (h : ∀ i, σ i ≠ j) : Subsingleton ((T.group σ).Leg j) := by
  have : IsEmpty {i : I // σ i = j} := ⟨fun i => h i.1 i.2⟩
  exact inferInstanceAs (Subsingleton ((i : {i : I // σ i = j}) → T.Leg i.1))

theorem isometry_of_price {Y Z : Type} [MetricSpace Y] [MetricSpace Z]
    (P : SpectralPlacementPrices K Y) (Q : SpectralPlacementPrices K Z) (f : Y → Z)
    (h : ∀ x : Fin 2 → Y, Q.price (Raw.diagonal (Fin 2) K (Fin 2)) (f ∘ x) =
      P.price (Raw.diagonal (Fin 2) K (Fin 2)) x) : Isometry f :=
  Isometry.of_dist_eq fun a b => by
    have hab := h ![a, b]
    rw [Q.wire, P.wire] at hab
    simpa using hab

theorem joint_class (B C O : Type) [Fintype B] [Fintype C] [Fintype O] :
    ofRaw ((Raw.diagonal (BookSite B C) K (Fin 2)).group
      (Sum.inl : BookSite B C → BookSite B C ⊕ O)) = ofRaw (jointRaw K B C O) := by
  apply (ofRaw_eq_iff.mpr (Raw.group_inl_equivalent _ _)).trans
  exact ofRaw_eq_iff.mpr ⟨Raw.withTrivial_restricts _ bookRaw_diagAll_equivalent.2,
    Raw.withTrivial_restricts _ bookRaw_diagAll_equivalent.1⟩

def leftSiteIndex {B C O : Type} : Unit ⊕ B → BookSite B C ⊕ O
  | .inl u => .inl (.inl u)
  | .inr b => .inl (.inr (.inl b))

theorem leftSiteIndex_injective {B C O : Type} : Function.Injective (@leftSiteIndex B C O) := by
  rintro (u | b) (v | d) h <;> simp_all [leftSiteIndex]

theorem left_class (B C O : Type) [Fintype B] [Fintype C] [Fintype O] :
    ofRaw ((Raw.diagonal (Unit ⊕ B) K (Fin 2)).group (@leftSiteIndex B C O)) =
      ofRaw ((privateDiagonal K B).leftRaw O C) := by
  let σ := @leftSiteIndex B C O
  let T := (Raw.diagonal (Unit ⊕ B) K (Fin 2)).group σ
  let U := Raw.withTrivial O (bookRaw (placeB C (privateDiagonal K B).coeff))
  let e (i : BookSite B C ⊕ O) : T.Leg i ≃ U.Leg i := by
    rcases i with ((u | (b | c)) | o)
    · exact fiberAtEquiv σ (fun _ ↦ Fin 2) (.inl u) (fun _ h ↦ leftSiteIndex_injective h)
    · exact fiberAtEquiv σ (fun _ ↦ Fin 2) (.inr b) (fun _ h ↦ leftSiteIndex_injective h)
    · exact fiberEmptyEquiv σ (fun _ ↦ Fin 2) _ (by rintro (_ | _) <;> simp [σ, leftSiteIndex])
    · exact fiberEmptyEquiv σ (fun _ ↦ Fin 2) _ (by rintro (_ | _) <;> simp [σ, leftSiteIndex])
  apply ofRaw_eq_iff.mpr (Raw.reindex_equivalent e ?_)
  intro x
  let z (i : Unit ⊕ B) : Fin 2 := x (σ i) ⟨i, rfl⟩
  change (Raw.diagonal (Unit ⊕ B) K (Fin 2)).coeff z =
    diagonalCoeff (z (.inl ())) (fun b ↦ z (.inr b))
  rw [Raw.diagonal_coeff_at (.inl ()), diagonalCoeff]
  have hiff : (∀ i, z i = z (.inl ())) ↔ ∀ b, z (.inr b) = z (.inl ()) := by
    constructor
    · exact fun h b ↦ h (.inr b)
    · rintro h (⟨⟩ | b)
      · rfl
      · exact h b
  by_cases h : ∀ b, z (.inr b) = z (.inl ())
  · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
  · rw [ite_eq_right (fun ht ↦ h (hiff.mp ht)), ite_eq_right h]

end

end B0008
