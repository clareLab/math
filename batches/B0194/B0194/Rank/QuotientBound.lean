module

public import B0194.Rank.QuotientCompression

@[expose] public noncomputable section

namespace B0194

open MonoidAlgebra
open scoped Classical

variable {G : Type*} [Group G] {k : Subfield ℂ} {N : Subgroup G} [N.Normal]

theorem quotient_compression_le
    (ha : ∀ m n (A : Mat (MonoidAlgebra k N) m n), (augRank A : ℝ) ≤ tau k A)
    {m n : ℕ} (A : Mat (MonoidAlgebra k G) m n)
    (S : Finset G) (P : Finset (G ⧸ N))
    (c : G ⧸ N → G) (hc : ∀ x, ((c x : G) : G ⧸ N) = x)
    (d : (G ⧸ N) ⧸ (⊥ : Subgroup (G ⧸ N)) → (G ⧸ N))
    (hd : ∀ x, trivialCoset _ (d x) = x) :
    vnRank (compress d hd ((A.map (mapDomain (QuotientGroup.mk' N))).map (toComplex k))
      (S.image (QuotientGroup.mk' N)) (P.image (trivialCoset _))) ≤
      vnRank (compress c hc (A.map (toComplex k)) S P) := by
  let f := trivialCoset (G ⧸ N)
  let q := QuotientGroup.mk' N
  let U := cosetProducts (⊥ : Subgroup (G ⧸ N)) (S.image q) (P.image f)
  have he (x : G ⧸ N) : d (f x) = x := trivialCoset_injective _ (hd _)
  have hu (x : U) : d x ∈ cosetProducts N S P := by
    obtain ⟨⟨a, y⟩, h, hxy⟩ := Finset.mem_image.mp x.property
    obtain ⟨ha', hy⟩ := Finset.mem_product.mp h
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp ha'
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
    change QuotientGroup.mk' N g • f z = x.val at hxy
    rw [← hxy, trivialCoset_smul, he]
    exact Finset.mem_image.mpr ⟨(g, z), Finset.mem_product.mpr ⟨hg, hz⟩, rfl⟩
  have hp (x : P.image f) : d x ∈ P := by
    obtain ⟨z, hz, h⟩ := Finset.mem_image.mp x.property
    rwa [← h, he]
  rw [vnRank_compress_eq, vnRank_compress_eq]
  refine rankOf_augmentation_le ha _ _ (fun x => (⟨d x.1, hu x.1⟩, x.2))
    (fun x => (⟨d x.1, hp x.1⟩, x.2)) ?_
  intro i j
  have h := augmentation_compressEntry c hc d hd (A i.2 j.2) (d j.1) (d i.1)
  rw [hd, hd] at h
  exact h

theorem IsCoamenable.quotient_bound (hn : IsCoamenable N)
    (ha : ∀ m n (A : Mat (MonoidAlgebra k N) m n), (augRank A : ℝ) ≤ tau k A)
    {m n : ℕ} (A : Mat (MonoidAlgebra k G) m n) :
    tau k (A.map (mapDomain (QuotientGroup.mk' N))) ≤ tau k A := by
  let q := QuotientGroup.mk' N
  let B := (A.map (mapDomain q)).map (toComplex k)
  let T := Finset.univ.biUnion fun p : Fin m × Fin n => (B p.1 p.2).coeff.support
  let S := (T.image Quotient.out) ∪
    Finset.univ.biUnion fun p : Fin m × Fin n => (A.map (toComplex k) p.1 p.2).coeff.support
  have hs : ∀ i j, ∀ g ∈ (A.map (toComplex k) i j).coeff.support, g ∈ S :=
    fun i j _ hg => Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨(i, j), Finset.mem_univ _, hg⟩)
  have ht : ∀ i j, ∀ g ∈ (B i j).coeff.support, g ∈ S.image q := by
    intro i j g hg
    have hm : g ∈ T := Finset.mem_biUnion.mpr ⟨(i, j), Finset.mem_univ _, hg⟩
    exact Finset.mem_image.mpr ⟨g.out,
      Finset.mem_union_left _ (Finset.mem_image_of_mem _ hm), Quotient.out_eq' g⟩
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨P, hp, hb⟩ := exists_small_boundary hn S m hε
  let f := trivialCoset (G ⧸ N)
  let c := fun x : G ⧸ N => x.out
  let d := fun x : (G ⧸ N) ⧸ (⊥ : Subgroup (G ⧸ N)) => x.out
  have hc : ∀ x, ((c x : G) : G ⧸ N) = x := Quotient.out_eq'
  have hd : ∀ x, f (d x) = x := Quotient.out_eq'
  have hl := (compress_vnRank_bounds d hd B _ ht (P.image f)).1
  rw [Finset.card_image_of_injective _ (trivialCoset_injective _)] at hl
  have hu := (compress_vnRank_bounds c hc _ S hs P).2
  have he := quotient_compression_le ha A S P c hc d hd
  refine le_of_mul_le_mul_left ?_ (show (0 : ℝ) < P.card by exact_mod_cast hp.card_pos)
  rw [mul_add]
  exact ((hl.trans he).trans hu).trans (add_le_add_right hb _)

end B0194
