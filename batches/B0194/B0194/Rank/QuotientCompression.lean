module

public import B0194.Rank.FieldRank
public import B0194.Rank.CoamenableSelection

@[expose] public noncomputable section

namespace B0194

open MonoidAlgebra
open scoped Classical

variable {G : Type*} [Group G] {k : Subfield ℂ} {N : Subgroup G} [N.Normal]

abbrev trivialCoset (Q : Type*) [Group Q] (x : Q) : Q ⧸ (⊥ : Subgroup Q) := x

theorem trivialCoset_injective (Q : Type*) [Group Q] :
    Function.Injective (trivialCoset Q) := fun _ _ h => inv_mul_eq_one.mp (QuotientGroup.eq.mp h)

theorem trivialCoset_smul (g : G) (x : G ⧸ N) :
    QuotientGroup.mk' N g • trivialCoset (G ⧸ N) x = trivialCoset (G ⧸ N) (g • x) := by
  induction x using Quotient.inductionOn with
  | _ y => rfl

variable (c : G ⧸ N → G) (hc : ∀ x, ((c x : G) : G ⧸ N) = x)
  (d : (G ⧸ N) ⧸ (⊥ : Subgroup (G ⧸ N)) → (G ⧸ N))
  (hd : ∀ x, trivialCoset _ (d x) = x)

theorem augmentation_compressEntry (a : MonoidAlgebra k G) (x y : G ⧸ N) :
    augmentation (compressEntry d hd k (mapDomain (QuotientGroup.mk' N) a)
      (trivialCoset _ x) (trivialCoset _ y)) = augmentation (compressEntry c hc k a x y) := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => rw [mapDomain_zero, compressEntry_zero, compressEntry_zero, augmentation_zero,
      augmentation_zero]
  | add a b ha hb =>
    rw [mapDomain_add, compressEntry_add, compressEntry_add, augmentation_add,
      augmentation_add, ha, hb]
  | single g a =>
    rw [mapDomain_single, compressEntry_single, compressEntry_single]
    split_ifs with h h'
    · rw [augmentation_single, augmentation_single]
    · rw [trivialCoset_smul] at h
      exact (h' (trivialCoset_injective _ h)).elim
    · rename_i h'
      exact (h (by rw [trivialCoset_smul, h'])).elim
    · rfl

theorem vnRank_compress_eq {Q : Type*} [Group Q] {H : Subgroup Q}
    (b : Q ⧸ H → Q) (hb : ∀ x, ((b x : Q) : Q ⧸ H) = x)
    {m n : ℕ} (A : Mat (MonoidAlgebra k Q) m n) (S : Finset Q) (P : Finset (Q ⧸ H)) :
    vnRank (compress b hb (A.map (toComplex k)) S P) =
      (tauSylvester k H).rankOf (compressMatrix b hb k A S P) := by
  have he : compress b hb (A.map (toComplex k)) S P =
      (compressMatrix b hb k A S P).map (toComplex k) :=
    Matrix.ext fun _ _ => (toComplex_compressEntry b hb k _ _ _).symm
  rw [he, SylvesterRank.rankOf]
  change _ = tau k _
  rw [tau, ← Matrix.submatrix_map, vnRank_submatrix_equiv]

theorem rankOf_augmentation_le {H : Type*} [Group H] [Subsingleton H]
    {J : Type*} [Group J]
    (ha : ∀ m n (A : Mat (MonoidAlgebra k J) m n), (augRank A : ℝ) ≤ tau k A)
    {ι κ α β : Type*} [Fintype ι] [Fintype κ] [Fintype α] [Fintype β]
    (A : Matrix ι κ (MonoidAlgebra k H)) (B : Matrix α β (MonoidAlgebra k J))
    (p : ι → α) (q : κ → β) (he : ∀ i j, augmentation (A i j) = augmentation (B (p i) (q j))) :
    (tauSylvester k H).rankOf A ≤ (tauSylvester k J).rankOf B := by
  unfold SylvesterRank.rankOf
  rw [SylvesterRank.rank_eq_augRank]
  let X := B.submatrix (Fintype.equivFin α).symm (Fintype.equivFin β).symm
  let f := Fintype.equivFin α ∘ p ∘ (Fintype.equivFin ι).symm
  let g := Fintype.equivFin β ∘ q ∘ (Fintype.equivFin κ).symm
  refine le_trans ?_ ((tauSylvester k J).rank_submatrix_le X f g)
  have he' : (A.submatrix (Fintype.equivFin ι).symm (Fintype.equivFin κ).symm).map augmentation =
      (X.submatrix f g).map augmentation := by
    ext i j
    simp [X, f, g, he]
  rw [augRank, he']
  exact ha _ _ _

end B0194
