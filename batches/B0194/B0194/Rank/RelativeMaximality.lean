module

public import B0194.Rank.Coamenable

@[expose] public noncomputable section

namespace B0194

open scoped Classical
open Matrix

universe u

namespace SylvesterRank

variable {R S : Type*} [Ring R] [Ring S]

def comap (φ : R →+* S) (ρ : SylvesterRank S) : SylvesterRank R where
  rank A := ρ.rank (A.map φ)
  rank_nonneg A := ρ.rank_nonneg _
  rank_zero m n := by rw [Matrix.map_zero _ (map_zero φ), ρ.rank_zero]
  rank_one := by rw [Matrix.map_one _ (map_zero φ) (map_one φ), ρ.rank_one]
  rank_mul_le_left A B := by
    rw [Matrix.map_mul]
    exact ρ.rank_mul_le_left _ _
  rank_mul_le_right A B := by
    rw [Matrix.map_mul]
    exact ρ.rank_mul_le_right _ _
  rank_directSum A B := by rw [directSum_map _ (map_zero φ), ρ.rank_directSum]
  le_rank_upperTriangular A C B := by
    rw [upperTriangular_map _ (map_zero φ)]
    exact ρ.le_rank_upperTriangular _ _ _

theorem comap_rank (φ : R →+* S) (ρ : SylvesterRank S) {m n : ℕ} (A : Mat R m n) :
    (ρ.comap φ).rank A = ρ.rank (A.map φ) :=
  rfl

end SylvesterRank

section Ranks

variable {G : Type*} [Group G] (k : Subfield ℂ)

theorem tau_map_subtype (H : Subgroup G) {m n : ℕ} (B : Mat (MonoidAlgebra k H) m n) :
    tau k (B.map (MonoidAlgebra.mapDomain ((↑) : H → G))) = tau k B := by
  have h : (B.map (MonoidAlgebra.mapDomain ((↑) : H → G))).map (toComplex k) =
      (B.map (toComplex k)).map (MonoidAlgebra.mapDomain ((↑) : H → G)) := by
    refine Matrix.ext fun i j => ?_
    exact toComplex_mapDomain k (B i j)
  rw [tau, tau, h, vnRank_map_subtype]

theorem vnRank_le_rankOf (s : SylvesterRank (MonoidAlgebra k G))
    (hdom : ∀ (m n : ℕ) (A : Mat (MonoidAlgebra k G) m n), tau k A ≤ s.rank A) {ι κ : Type*}
    [Fintype ι] [Fintype κ] (M : Matrix ι κ (MonoidAlgebra k G)) :
    vnRank (M.map (toComplex k)) ≤ s.rankOf M := by
  have h := hdom _ _ (M.submatrix (Fintype.equivFin ι).symm (Fintype.equivFin κ).symm)
  rw [tau, ← Matrix.submatrix_map, vnRank_submatrix_equiv] at h
  exact h

theorem rankOf_eq_vnRank {H : Subgroup G} (s : SylvesterRank (MonoidAlgebra k G))
    (hagree : ∀ (m n : ℕ) (B : Mat (MonoidAlgebra k H) m n),
      s.rank (B.map (MonoidAlgebra.mapDomain ((↑) : H → G))) =
        tau k (B.map (MonoidAlgebra.mapDomain ((↑) : H → G))))
    {ι κ : Type*} [Fintype ι] [Fintype κ] (M : Matrix ι κ (MonoidAlgebra k H)) :
    s.rankOf (M.map (MonoidAlgebra.mapDomain ((↑) : H → G))) =
      vnRank ((M.map (MonoidAlgebra.mapDomain ((↑) : H → G))).map (toComplex k)) := by
  unfold SylvesterRank.rankOf
  rw [Matrix.submatrix_map, hagree, tau, ← Matrix.submatrix_map, ← Matrix.submatrix_map,
    vnRank_submatrix_equiv]

end Ranks

section Coamenable

variable {G : Type*} [Group G]

theorem cosetBoundary_subset {H : Subgroup G} (S : Finset G) (P : Finset (G ⧸ H)) :
    cosetBoundary H S P ⊆ S.biUnion fun s => symmDiff (P.image (s • ·)) P := by
  intro x hx
  obtain ⟨hxQ, hxI⟩ := Finset.mem_filter.1 hx
  obtain ⟨⟨s0, p⟩, hsp, hx0⟩ := Finset.mem_image.1 hxQ
  obtain ⟨hs0, hp⟩ := Finset.mem_product.1 hsp
  have hx0' : s0 • p = x := hx0
  rw [Finset.mem_biUnion]
  by_cases hxP : x ∈ P
  · simp only [not_forall] at hxI
    obtain ⟨s, hs, hns⟩ := hxI
    refine ⟨s, hs, Finset.mem_symmDiff.2 (Or.inr ⟨hxP, fun hm => hns ?_⟩)⟩
    obtain ⟨q, hq, hqe⟩ := Finset.mem_image.1 hm
    have hqe' : s • q = x := hqe
    rw [← hqe', inv_smul_smul]
    exact hq
  · refine ⟨s0, hs0, Finset.mem_symmDiff.2 (Or.inl ⟨Finset.mem_image.2 ⟨p, hp, hx0'⟩, hxP⟩)⟩

theorem card_cosetBoundary_le {H : Subgroup G} (S : Finset G) (P : Finset (G ⧸ H)) :
    (cosetBoundary H S P).card ≤ ∑ s ∈ S, (symmDiff (P.image (s • ·)) P).card :=
  (Finset.card_le_card (cosetBoundary_subset S P)).trans Finset.card_biUnion_le

theorem relativelyMaximal_of_isCoamenable (H : Subgroup G) (hH : IsCoamenable H)
    (k : Subfield ℂ) : RelativelyMaximal k G H := by
  intro s hdom hagree m n A
  refine le_antisymm ?_ (hdom m n A)
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨c, hc⟩ : ∃ c : G ⧸ H → G, ∀ x, ((c x : G) : G ⧸ H) = x :=
    ⟨fun x => x.out, QuotientGroup.out_eq'⟩
  obtain ⟨S, hSdef⟩ : ∃ S : Finset G,
      S = insert 1 (Finset.univ.biUnion fun p : Fin m × Fin n => (A p.1 p.2).coeff.support) :=
    ⟨_, rfl⟩
  have hS : ∀ i j, ∀ g ∈ (A i j).coeff.support, g ∈ S := fun i j g hg => by
    rw [hSdef]
    exact Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨(i, j), Finset.mem_univ _, hg⟩)
  have hSc : ∀ i j, ∀ g ∈ ((A.map (toComplex k)) i j).coeff.support, g ∈ S := by
    intro i j g hg
    refine hS i j g ?_
    rw [Finsupp.mem_support_iff] at hg ⊢
    intro h0
    apply hg
    simp [Matrix.map_apply, toComplex, h0]
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = ε / (m * S.card + 1) := ⟨_, rfl⟩
  have hden : (0 : ℝ) < m * S.card + 1 := by positivity
  have hηpos : 0 < η := by
    rw [hη]
    exact div_pos hε hden
  obtain ⟨P, hPne, hP⟩ := hH S η hηpos
  have hPpos : (0 : ℝ) < P.card := by exact_mod_cast hPne.card_pos
  have hB : ((cosetBoundary H S P).card : ℝ) ≤ S.card * (η * P.card) := by
    have h1 : ((cosetBoundary H S P).card : ℝ) ≤
        ∑ s ∈ S, ((symmDiff (P.image (s • ·)) P).card : ℝ) := by
      exact_mod_cast card_cosetBoundary_le S P
    have h2 : ∑ s ∈ S, ((symmDiff (P.image (s • ·)) P).card : ℝ) ≤ ∑ s ∈ S, η * P.card :=
      Finset.sum_le_sum hP
    rw [Finset.sum_const, nsmul_eq_mul] at h2
    linarith
  obtain ⟨-, hY1⟩ := compress_rank_bounds c hc (A.map (toComplex k)) S hSc P
  have hY2 := vnDim_ker_compress_le c hc (A.map (toComplex k)) S P
  have hA := vnRank_add_vnDim_ker (A.map (toComplex k))
  have hsyl := s.rankOf_add_rankOf_fromRows_le A _ _ _ (mul_representativeMatrix c hc k A S hS P)
  rw [s.rankOf_fin, Fintype.card_fin] at hsyl
  have hfr := vnRank_le_rankOf k s hdom (fromRows
    ((compressMatrix c hc k A S P).map (MonoidAlgebra.mapDomain ((↑) : H → G)))
    (representativeMatrix c k P n))
  rw [Matrix.fromRows_map, map_compressMatrix, map_representativeMatrix] at hfr
  have hC := rankOf_eq_vnRank k s hagree (compressMatrix c hc k A S P)
  rw [map_compressMatrix] at hC
  have hmB : (m : ℝ) * (cosetBoundary H S P).card ≤ m * (S.card * (η * P.card)) :=
    mul_le_mul_of_nonneg_left hB (Nat.cast_nonneg m)
  have key : (P.card : ℝ) * (vnDim (convolveCLM (A.map (toComplex k))).ker -
      (vnRank (fromRows ((compress c hc (A.map (toComplex k)) S P).map
          (MonoidAlgebra.mapDomain ((↑) : H → G))) (representativeMatrix c ℂ P n)) -
        vnRank ((compress c hc (A.map (toComplex k)) S P).map
          (MonoidAlgebra.mapDomain ((↑) : H → G))))) ≤ P.card * (m * S.card * η) := by
    linarith
  have key2 := le_of_mul_le_mul_left key hPpos
  have hcancel : ε / (m * S.card + 1) * (m * S.card + 1) = ε := div_mul_cancel₀ ε hden.ne'
  rw [← hη] at hcancel
  have hmη : (m : ℝ) * S.card * η ≤ ε := by nlinarith
  show s.rank A ≤ vnRank (A.map (toComplex k)) + ε
  linarith

theorem isMaximalRank_of_relativelyMaximal (H : Subgroup G) (k : Subfield ℂ)
    (hrel : RelativelyMaximal k G H) (hmax : IsMaximalRank (tauFun k H)) :
    IsMaximalRank (tauFun k G) := by
  intro s hdom m n A
  refine hrel s hdom ?_ m n A
  intro m' n' B
  have hd : ∀ (m n : ℕ) (B : Mat (MonoidAlgebra k H) m n),
      tauFun k H m n B ≤ (s.comap (MonoidAlgebra.mapDomainRingHom k H.subtype)).rank B := by
    intro m n B
    have h : tau k (B.map (MonoidAlgebra.mapDomain ((↑) : H → G))) ≤
        s.rank (B.map (MonoidAlgebra.mapDomain ((↑) : H → G))) := hdom m n _
    rw [tau_map_subtype] at h
    exact h
  have h1 := hmax _ hd m' n' B
  rw [tau_map_subtype]
  exact h1

theorem coamenable_ranks : Statements.CoamenableRanks.{u} :=
  ⟨fun _ _ _ _ _ A S _ hS P hP c hc => coamenable_compress_bounds c hc A S hS P hP,
    fun _ _ H hH k => ⟨relativelyMaximal_of_isCoamenable H hH k,
      isMaximalRank_of_relativelyMaximal H k (relativelyMaximal_of_isCoamenable H hH k)⟩⟩

end Coamenable

end B0194
