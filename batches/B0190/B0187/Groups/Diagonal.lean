module

public import B0187.Groups.BlockCommutator
public import B0187.Groups.LinearModels
public import B0187.Envelope.Realization

@[expose] public section

namespace B0187

noncomputable section

open Matrix Statements Filter Topology
open scoped commutatorElement

variable {k : Type*} [Field k] {m q : ℕ}

def diagonalAmplification (q : ℕ) :
    Matrix (Fin m) (Fin m) k →+* Matrix (Fin (q * m)) (Fin (q * m)) k :=
  (reindexAlgEquiv k k ((Equiv.prodComm _ _).trans finProdFinEquiv)).toRingEquiv.toRingHom.comp
    ((blockDiagonalRingHom (Fin m) (Fin q) k).comp (Pi.constRingHom (Fin q) _))

theorem diagonalAmplification_eq (X : Matrix (Fin m) (Fin m) k) :
    diagonalAmplification q X =
      reindexAlgEquiv k k ((Equiv.prodComm _ _).trans finProdFinEquiv)
        (blockDiagonal fun _ : Fin q => X) := rfl

theorem rank_diagonalAmplification (X : Matrix (Fin m) (Fin m) k) :
    ((diagonalAmplification q X).rank : ℝ) = q * (X.rank : ℝ) := by
  rw [diagonalAmplification_eq, coe_reindexAlgEquiv, rank_reindex, rank_blockDiagonal_real]
  simp

theorem exists_commutator_diagonalAmplification (q : ℕ) [NeZero q] :
    ∃ b : GL (Fin (q * m)) k, ∀ u : GL (Fin m) k, ∃ a : GL (Fin (q * m)) k,
      ((diagonalAmplification q u.val - (⁅a, b⁆ : GL (Fin (q * m)) k).val).rank : ℝ) ≤ m := by
  obtain ⟨b, hb⟩ := exists_block_commutator (n := m) (k := k) q
  let e := (Equiv.prodComm (Fin m) (Fin q)).trans finProdFinEquiv
  let f := Units.map (reindexAlgEquiv k k e :
    Matrix (Fin m × Fin q) (Fin m × Fin q) k →* Matrix (Fin (q * m)) (Fin (q * m)) k)
  refine ⟨f b, fun u => ?_⟩
  obtain ⟨a, h⟩ := hb u
  refine ⟨f a, ?_⟩
  rw [← map_commutatorElement f]
  change ((diagonalAmplification q u.val - reindexAlgEquiv k k e (⁅a, b⁆ : GL _ k).val).rank :
    ℝ) ≤ m
  rw [diagonalAmplification_eq, ← map_sub, coe_reindexAlgEquiv, rank_reindex]
  exact h

variable {n : ℕ → ℕ} {ω : Ultrafilter ℕ}

def repeatedMatrix (X : MatrixSequence k n) : MatrixSequence k (pairedSize n) :=
  fun j => diagonalAmplification (2 ^ (Nat.unpair j).1) (X (Nat.unpair j).2)

theorem tendsto_repeatedMatrix {X : MatrixSequence k n} {x : ℝ}
    (h : Tendsto (expandedRank X) ω (𝓝 x)) :
    Tendsto (expandedRank (repeatedMatrix X)) (pairedUltrafilter ω) (𝓝 x) := by
  let G := fun p : ℕ × ℕ => expandedRank X p.2
  have he : expandedRank (repeatedMatrix X) = fun j => G (Nat.unpair j) := by
    funext j
    generalize hp : Nat.unpair j = p
    unfold expandedRank repeatedMatrix pairedSize
    rw [hp, rank_diagonalAmplification, Nat.cast_mul, mul_div_mul_left _ _ (by positivity)]
    rfl
  rw [he]
  exact tendsto_pairedUltrafilter (G := G)
    (tendsto_of_levels (c := fun _ => x) tendsto_const_nhds fun _ => h)

def projectedUnit (ω : Ultrafilter ℕ) (u : (i : ℕ) → GL (Fin (n i)) k) :
    (RankUltraproduct k n ω)ˣ where
  val := projection k n ω fun i => (u i).val
  inv := projection k n ω fun i => ((u i)⁻¹).val
  val_inv := by
    rw [← map_mul]
    convert map_one (projection k n ω) using 2
    funext i
    exact Units.mul_inv _
  inv_val := by
    rw [← map_mul]
    convert map_one (projection k n ω) using 2
    funext i
    exact Units.inv_mul _

theorem projectedUnit_commutator (a b : (i : ℕ) → GL (Fin (n i)) k) :
    (⁅projectedUnit ω a, projectedUnit ω b⁆ : (RankUltraproduct k n ω)ˣ).val =
      projection k n ω (fun i => (⁅a i, b i⁆ : GL _ k).val) := by
  simp only [commutatorElement_def, Units.val_mul]
  change projection k n ω _ * projection k n ω _ * projection k n ω _ * projection k n ω _ = _
  rw [← map_mul, ← map_mul, ← map_mul]
  rfl

end

end B0187
