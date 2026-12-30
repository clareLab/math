module

public import B0194.Analysis.AffiliatedRegularity
public import B0194.Analysis.BoundedRank
public import B0194.Rank.RankRealization
public import B0194.Rank.RegularEmbedding
public import B0194.Rank.RegularMatrices
public import B0194.Rank.InvertibleMinor

@[expose] public noncomputable section

namespace B0194.GroupVonNeumannAlgebra

open OreLocalization

abbrev Unbounded (G : Type*) [Group G] := Affiliated (Fin 1) G

variable {G : Type*} [Group G] {m n : ℕ}

theorem finite_denominator {ι : Type*} (x : ι → Unbounded G) (s : Finset ι) :
    ∃ S : Bounded G, IsUnit (inclusion S) ∧
      ∀ i ∈ s, ∃ A : Bounded G, inclusion S * x i = inclusion A := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨1, by rw [map_one]; exact isUnit_one, fun i hi => (Finset.notMem_empty i hi).elim⟩
  | @insert i s _ ih =>
    obtain ⟨S, hs, he⟩ := ih
    obtain ⟨T, B, ht, hb⟩ := exists_denominator (inclusion S * x i)
    refine ⟨T * S, by rw [map_mul]; exact (isUnit_inclusion T ht).mul hs, ?_⟩
    intro j hj
    rw [map_mul, mul_assoc]
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact ⟨B, hb⟩
    obtain ⟨A, ha⟩ := he j hj
    exact ⟨T * A, by rw [map_mul, ha]⟩

theorem matrix_denominator (A : Mat (Unbounded G) m n) :
    ∃ (S : Bounded G) (B : Mat (Bounded G) m n), IsUnit (inclusion S) ∧
      Matrix.scalar (Fin m) (inclusion S) * A = B.map inclusion := by
  obtain ⟨S, hs, he⟩ := finite_denominator (fun p : Fin m × Fin n => A p.1 p.2) Finset.univ
  choose B hb using fun i j => he (i, j) (Finset.mem_univ _)
  refine ⟨S, B, hs, Matrix.ext fun i j => ?_⟩
  change (Matrix.diagonal (fun _ : Fin m => inclusion S) * A) i j = _
  rw [Matrix.diagonal_mul]
  exact hb i j

theorem rank_of_denominator (ρ : SylvesterRank (Unbounded G))
    {S : Bounded G} {A : Mat (Unbounded G) m n} {B : Mat (Bounded G) m n}
    (hs : IsUnit (inclusion S))
    (he : Matrix.scalar (Fin m) (inclusion S) * A = B.map inclusion) :
    ρ.rank A = ρ.rank (B.map inclusion) := by
  obtain ⟨V, _, hv⟩ := isUnit_iff_exists.mp (hs.map (Matrix.scalar (Fin m)))
  have hh : V * B.map inclusion = A := by rw [← he, ← Matrix.mul_assoc, hv, Matrix.one_mul]
  have hl := ρ.rank_mul_le_right V (B.map inclusion)
  have hr := ρ.rank_mul_le_right (Matrix.scalar (Fin m) (inclusion S)) A
  rw [hh] at hl
  rw [he] at hr
  exact le_antisymm hl hr

theorem exists_rank (G : Type*) [Group G] :
    ∃ ρ : SylvesterRank (Unbounded G),
      ∀ m n (A : Mat (Bounded G) m n), ρ.rank (A.map inclusion) = boundedRank A := by
  obtain ⟨U, _, f, p, hp, _, hu⟩ := (boundedSylvester G).exists_realization
  have hs (s : denominators (Fin 1) G) : IsUnit (f s.val) := by
    apply isUnit_of_scalar_matrix
    apply hu
    let A : Mat (Bounded G) 1 1 := Matrix.of fun _ _ => s.val
    have hh := boundedRank_add_kernel A
    have he : operator A = s.val.val := operator_singleton _
    rw [he, (mem_nonZeroDivisors_iff _).mp s.property, vnDim_bot, add_zero] at hh
    exact (hp 1 1 A).trans hh
  let u := IsUnit.liftRight (f.toMonoidHom.comp (denominators (Fin 1) G).subtype) hs
  let g := universalHom f u (fun _ => rfl)
  have hg (x : Bounded G) : g (inclusion x) = f x := universalHom_commutes _ _ _
  refine ⟨p.comap g, fun m n A => ?_⟩
  have he : (A.map inclusion).map g = A.map f := Matrix.ext fun i j => hg (A i j)
  rw [SylvesterRank.comap_rank, he]
  exact hp _ _ _

def affiliatedRank (G : Type*) [Group G] : SylvesterRank (Unbounded G) :=
  (exists_rank G).choose

theorem affiliatedRank_map (A : Mat (Bounded G) m n) :
    (affiliatedRank G).rank (A.map inclusion) = boundedRank A :=
  (exists_rank G).choose_spec _ _ _

theorem affiliatedRank_unique (ρ : SylvesterRank (Unbounded G))
    (h : ∀ a b (B : Mat (Bounded G) a b), ρ.rank (B.map inclusion) = boundedRank B)
    (A : Mat (Unbounded G) m n) : ρ.rank A = (affiliatedRank G).rank A := by
  obtain ⟨S, B, hs, he⟩ := matrix_denominator A
  rw [rank_of_denominator ρ hs he, rank_of_denominator (affiliatedRank G) hs he,
    affiliatedRank_map, h]

theorem affiliatedRank_faithful (A : Mat (Unbounded G) m n)
    (ha : (affiliatedRank G).rank A = 0) : A = 0 := by
  obtain ⟨S, B, hs, he⟩ := matrix_denominator A
  rw [rank_of_denominator _ hs he, affiliatedRank_map] at ha
  obtain ⟨V, _, hv⟩ := isUnit_iff_exists.mp (hs.map (Matrix.scalar (Fin m)))
  have hh : V * B.map inclusion = A := by rw [← he, ← Matrix.mul_assoc, hv, Matrix.one_mul]
  rw [← hh, boundedRank_faithful B ha, Matrix.map_zero _ (map_zero _), Matrix.mul_zero]

theorem isUnit_iff_rank (A : Mat (Unbounded G) n n) :
    IsUnit A ↔ (affiliatedRank G).rank A = n := by
  obtain ⟨B, hb⟩ := InnerInverse.matrix exists_inner_inverse A
  exact ⟨(affiliatedRank G).rank_of_isUnit A,
    (affiliatedRank G).isUnit_of_full_rank affiliatedRank_faithful A B hb⟩

end B0194.GroupVonNeumannAlgebra
