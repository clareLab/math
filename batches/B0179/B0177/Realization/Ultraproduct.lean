module

public import B0177.Rank.Field
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Order.Filter.Ultrafilter.Defs

@[expose] public noncomputable section

namespace B0177

open Matrix Filter Topology

universe u v

section Limit

variable {I : Type v} (𝒰 : Ultrafilter I)

theorem exists_tendsto_of_mem_Icc {g : I → ℝ} {a b : ℝ} (hg : ∀ i, g i ∈ Set.Icc a b) :
    ∃ L, Tendsto g 𝒰 (𝓝 L) := by
  obtain ⟨L, -, hL⟩ := (isCompact_Icc : IsCompact (Set.Icc a b)).ultrafilter_le_nhds (𝒰.map g)
    (by
      rw [le_principal_iff, Ultrafilter.mem_coe, Ultrafilter.mem_map]
      exact Filter.mem_of_superset Filter.univ_mem fun i _ => hg i)
  exact ⟨L, hL⟩

end Limit

variable {I : Type v} (𝒰 : Ultrafilter I) {B : I → Type u} [∀ i, Ring (B i)]
  (s : ∀ i, SylvesterRank (B i))

def piRankValue {m n : ℕ} (X : RM (∀ i, B i) m n) (i : I) : ℝ :=
  (s i).rank (X.map (Pi.evalRingHom B i))

theorem piRankValue_mem {m n : ℕ} (X : RM (∀ i, B i) m n) (i : I) :
    piRankValue s X i ∈ Set.Icc (0 : ℝ) n :=
  ⟨(s i).rank_nonneg _, (s i).rank_le_cols _⟩

theorem exists_tendsto_piRankValue {m n : ℕ} (X : RM (∀ i, B i) m n) :
    ∃ L, Tendsto (piRankValue s X) 𝒰 (𝓝 L) :=
  exists_tendsto_of_mem_Icc 𝒰 (piRankValue_mem s X)

theorem tendsto_piRankValue {m n : ℕ} (X : RM (∀ i, B i) m n) :
    Tendsto (piRankValue s X) 𝒰 (𝓝 (limUnder (𝒰 : Filter I) (piRankValue s X))) :=
  tendsto_nhds_limUnder (exists_tendsto_piRankValue 𝒰 s X)

theorem limUnder_eq_of_eventually {m n : ℕ} (X : RM (∀ i, B i) m n) {c : ℝ}
    (h : ∀ᶠ i in (𝒰 : Filter I), piRankValue s X i = c) :
    limUnder (𝒰 : Filter I) (piRankValue s X) = c :=
  tendsto_nhds_unique (tendsto_piRankValue 𝒰 s X)
    (tendsto_const_nhds.congr' (h.mono fun _ hi => hi.symm))

def ultraRank : SylvesterRank (∀ i, B i) where
  rank X := limUnder (𝒰 : Filter I) (piRankValue s X)
  rank_nonneg X := ge_of_tendsto (tendsto_piRankValue 𝒰 s X)
    (Filter.Eventually.of_forall fun i => (s i).rank_nonneg _)
  rank_zero m n := limUnder_eq_of_eventually 𝒰 s _ (Filter.Eventually.of_forall fun i => by
    rw [piRankValue, Matrix.map_zero _ (map_zero _), (s i).rank_zero])
  rank_one := limUnder_eq_of_eventually 𝒰 s _ (Filter.Eventually.of_forall fun i => by
    rw [piRankValue, Matrix.map_one _ (map_zero _) (map_one _), (s i).rank_one])
  rank_mul_le_left A B := le_of_tendsto_of_tendsto' (tendsto_piRankValue 𝒰 s _)
    (tendsto_piRankValue 𝒰 s _) fun i => by
      rw [piRankValue, piRankValue, Matrix.map_mul]
      exact (s i).rank_mul_le_left _ _
  rank_mul_le_right A B := le_of_tendsto_of_tendsto' (tendsto_piRankValue 𝒰 s _)
    (tendsto_piRankValue 𝒰 s _) fun i => by
      rw [piRankValue, piRankValue, Matrix.map_mul]
      exact (s i).rank_mul_le_right _ _
  rank_directSum A B := tendsto_nhds_unique (tendsto_piRankValue 𝒰 s _)
    (((tendsto_piRankValue 𝒰 s A).add (tendsto_piRankValue 𝒰 s B)).congr fun i => by
      show piRankValue s A i + piRankValue s B i = piRankValue s (directSum A B) i
      rw [piRankValue, piRankValue, piRankValue, map_directSum, (s i).rank_directSum])
  le_rank_upperTriangular A C B := le_of_tendsto_of_tendsto'
    ((tendsto_piRankValue 𝒰 s A).add (tendsto_piRankValue 𝒰 s B)) (tendsto_piRankValue 𝒰 s _)
    fun i => by
      show piRankValue s A i + piRankValue s B i ≤ piRankValue s (upperTriangular A C B) i
      rw [piRankValue, piRankValue, piRankValue, map_upperTriangular]
      exact (s i).le_rank_upperTriangular _ _ _

theorem ultraRank_rank_eq_of_eventually {m n : ℕ} (X : RM (∀ i, B i) m n) {c : ℝ}
    (h : ∀ᶠ i in (𝒰 : Filter I), (s i).rank (X.map (Pi.evalRingHom B i)) = c) :
    (ultraRank 𝒰 s).rank X = c :=
  limUnder_eq_of_eventually 𝒰 s X h

end B0177
