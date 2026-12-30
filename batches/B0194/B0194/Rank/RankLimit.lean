module

public import B0194.Rank.RelativeMaximality

@[expose] public noncomputable section

namespace B0194.SylvesterRank

open Filter Topology

variable {I R S : Type*} [Ring R] [Ring S]

theorem rank_le_width (s : SylvesterRank R) {m n : ℕ} (A : Mat R m n) :
    s.rank A ≤ n := by
  have h := s.rank_mul_le_right A (1 : Mat R n n)
  rwa [Matrix.mul_one, s.rank_one_eq] at h

theorem exists_limit (ω : Ultrafilter I) (s : I → SylvesterRank R) :
    ∃ r : SylvesterRank R, ∀ (m n : ℕ) (A : Mat R m n),
      Tendsto (fun i => (s i).rank A) ω (𝓝 (r.rank A)) := by
  have ex (m n : ℕ) (A : Mat R m n) :
      ∃ x : ℝ, Tendsto (fun i => (s i).rank A) ω (𝓝 x) := by
    let f := fun i => (s i).rank A
    have hm : Set.Icc (0 : ℝ) n ∈ ω.map f :=
      show {i | f i ∈ Set.Icc (0 : ℝ) n} ∈ ω from
        Filter.Eventually.of_forall fun i => ⟨(s i).rank_nonneg A, (s i).rank_le_width A⟩
    obtain ⟨x, _, hx⟩ := isCompact_Icc.ultrafilter_le_nhds' _ hm
    exact ⟨x, hx⟩
  choose r hr using ex
  refine ⟨{ rank := fun {m n} => r m n
            rank_nonneg := fun A => ge_of_tendsto' (hr _ _ A) fun i => (s i).rank_nonneg A
            rank_zero := ?_
            rank_one := ?_
            rank_mul_le_left := ?_
            rank_mul_le_right := ?_
            rank_directSum := ?_
            le_rank_upperTriangular := ?_ }, hr⟩
  · intro m n
    exact tendsto_nhds_unique (hr m n 0) (tendsto_const_nhds.congr'
      (Eventually.of_forall fun i => ((s i).rank_zero m n).symm))
  · exact tendsto_nhds_unique (hr 1 1 1) (tendsto_const_nhds.congr'
      (Eventually.of_forall fun i => (s i).rank_one.symm))
  · intro l m n A B
    exact le_of_tendsto_of_tendsto' (hr l n _) (hr l m A) fun i => (s i).rank_mul_le_left A B
  · intro l m n A B
    exact le_of_tendsto_of_tendsto' (hr l n _) (hr m n B) fun i => (s i).rank_mul_le_right A B
  · intro m n u v A B
    exact tendsto_nhds_unique (hr _ _ _) (((hr _ _ A).add (hr _ _ B)).congr'
      (Eventually.of_forall fun i => ((s i).rank_directSum A B).symm))
  · intro m n u v A C B
    exact le_of_tendsto_of_tendsto' ((hr _ _ A).add (hr _ _ B)) (hr _ _ _)
      fun i => (s i).le_rank_upperTriangular A C B

theorem lift_matrix (φ : R →+* S) (hφ : Function.Surjective φ) {m n : ℕ} (A : Mat S m n) :
    ∃ B : Mat R m n, B.map φ = A := by
  choose B hB using fun i j => hφ (A i j)
  exact ⟨B, Matrix.ext hB⟩

theorem exists_of_surjective (φ : R →+* S) (hφ : Function.Surjective φ) (s : SylvesterRank R)
    (hs : ∀ (m n : ℕ) (A B : Mat R m n), A.map φ = B.map φ → s.rank A = s.rank B) :
    ∃ r : SylvesterRank S, ∀ (m n : ℕ) (A : Mat R m n), r.rank (A.map φ) = s.rank A := by
  let f := fun {m n} (A : Mat S m n) => s.rank (lift_matrix φ hφ A).choose
  have he (m n : ℕ) (A : Mat R m n) : f (A.map φ) = s.rank A :=
    hs _ _ _ A (lift_matrix φ hφ _).choose_spec
  refine ⟨{ rank := f
            rank_nonneg := fun _ => s.rank_nonneg _
            rank_zero := ?_
            rank_one := ?_
            rank_mul_le_left := ?_
            rank_mul_le_right := ?_
            rank_directSum := ?_
            le_rank_upperTriangular := ?_ }, he⟩
  · intro m n
    simpa only [Matrix.map_zero _ (map_zero φ), s.rank_zero] using he m n 0
  · simpa only [Matrix.map_one _ (map_zero φ) (map_one φ), s.rank_one] using he 1 1 1
  · intro l m n A B
    obtain ⟨X, rfl⟩ := lift_matrix φ hφ A
    obtain ⟨Y, rfl⟩ := lift_matrix φ hφ B
    rw [← Matrix.map_mul, he, he]
    exact s.rank_mul_le_left _ _
  · intro l m n A B
    obtain ⟨X, rfl⟩ := lift_matrix φ hφ A
    obtain ⟨Y, rfl⟩ := lift_matrix φ hφ B
    rw [← Matrix.map_mul, he, he]
    exact s.rank_mul_le_right _ _
  · intro m n u v A B
    obtain ⟨X, rfl⟩ := lift_matrix φ hφ A
    obtain ⟨Y, rfl⟩ := lift_matrix φ hφ B
    rw [← directSum_map _ (map_zero φ), he, he, he]
    exact s.rank_directSum _ _
  · intro m n u v A C B
    obtain ⟨X, rfl⟩ := lift_matrix φ hφ A
    obtain ⟨Y, rfl⟩ := lift_matrix φ hφ B
    obtain ⟨Z, rfl⟩ := lift_matrix φ hφ C
    rw [← upperTriangular_map _ (map_zero φ), he, he, he]
    exact s.le_rank_upperTriangular _ _ _

end B0194.SylvesterRank
