module

public import B0183.ProP.QuotientRank
public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section

noncomputable section

namespace B0183

open Filter Topology

universe u v w

variable {G : Type u} [Group G] [TopologicalSpace G]

variable {R : Type v} [CommRing R] [IsDomain R]
  [IsTopologicalGroup G] [CompactSpace G] {a b : ℕ}

def RankLimit (A : Matrix (Fin b) (Fin a) (LocalizedGroupAlgebra G R)) (d : ℝ) : Prop :=
  ∀ c : SeparatingChain G,
    Tendsto (fun n => normalizedRank A (c.subgroup n)) atTop (𝓝 d)

def QuotientRankLimit (A : Matrix (Fin b) (Fin a) (LocalizedGroupAlgebra G R)) (d : ℝ) : Prop :=
  Tendsto (normalizedRank A) atBot (𝓝 d)

def QuotientRankBound (A : Matrix (Fin b) (Fin a) (LocalizedGroupAlgebra G R)) (d : ℝ) : Prop :=
  ∀ U, normalizedRank A U ≤ d

end B0183
