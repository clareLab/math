module

public import B0194.Rank.Amplification
public import B0194.Rank.BoundaryRank
public import B0194.Rank.RelativeImage

@[expose] public noncomputable section

namespace B0194

open Filter MonoidAlgebra
open scoped Classical

universe u v w z

structure Biset (F : Type v) [Group F] where
  H : Type u
  [group : Group H]
  n : ℕ
  [positive : NeZero n]
  action : F →* Equiv.Perm (Fin n × H)
  commute : ∀ (g : F) (a : Fin n) (h : H),
    action g (a, h) = ((action g (a, 1)).1, (action g (a, 1)).2 * h)

attribute [instance] Biset.group Biset.positive

namespace Biset

variable {F : Type v} [Group F] {G : Type w} [Group G] {I : Type z}

def Good (X : Biset.{u} F) (q : F →* G) (S : Finset F) (j : Fin X.n) : Prop :=
  ∀ g ∈ S, X.action g (j, 1) = (j, 1) ↔ q g = 1

def Approximates (q : F →* G) (X : I → Biset.{u} F) (l : Filter I) : Prop :=
  ∀ (S : Finset F) (ε : ℝ), 0 < ε → ∀ᶠ i in l,
    ∃ P : Finset (Fin (X i).n), (∀ j ∈ P, (X i).Good q S j) ∧
      (1 - ε) * (X i).n ≤ (P.card : ℝ)

variable (X : Biset.{u} F)

def point (g : F) (a : Fin X.n) := X.action g (a, (1 : X.H))

theorem point_mul (g h : F) (a : Fin X.n) :
    X.point (g * h) a = ((X.point g (X.point h a).1).1,
      (X.point g (X.point h a).1).2 * (X.point h a).2) := by
  rw [point, map_mul, Equiv.Perm.mul_apply]
  exact X.commute _ _ _

def block (x : MonoidAlgebra ℂ F) : Mat (MonoidAlgebra ℂ X.H) X.n X.n :=
  fun i j => x.coeff.sum fun g c =>
    if (X.point g j).1 = i then single (X.point g j).2 c else 0

theorem block_add (x y : MonoidAlgebra ℂ F) :
    X.block (x + y) = X.block x + X.block y := by
  refine Matrix.ext fun i j => ?_
  simp only [block, coeff_add, Matrix.add_apply]
  refine Finsupp.sum_add_index' (fun g => by simp) (fun g a b => ?_)
  by_cases h : (X.point g j).1 = i <;> simp [h, single_add]

theorem block_single (g : F) (c : ℂ) (i j : Fin X.n) :
    X.block (single g c) i j =
      if (X.point g j).1 = i then single (X.point g j).2 c else 0 := by
  simp [block, Finsupp.sum_single_index]

theorem block_mul (x y : MonoidAlgebra ℂ F) :
    X.block (x * y) = X.block x * X.block y := by
  have hz : X.block 0 = 0 := by ext; simp [block]
  induction x using MonoidAlgebra.induction_linear with
  | zero => rw [zero_mul, hz, Matrix.zero_mul]
  | add x z hx hz' => rw [add_mul, block_add, block_add, Matrix.add_mul, hx, hz']
  | single g a =>
    induction y using MonoidAlgebra.induction_linear with
    | zero => rw [mul_zero, hz, Matrix.mul_zero]
    | add y z hy hz' => rw [mul_add, block_add, block_add, Matrix.mul_add, hy, hz']
    | single h b =>
      refine Matrix.ext fun i j => ?_
      rw [single_mul_single, block_single, Matrix.mul_apply, point_mul]
      simp only [block_single, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
        ite_true, ite_mul, zero_mul, single_mul_single]

def representation : MonoidAlgebra ℂ F →+* Mat (MonoidAlgebra ℂ X.H) X.n X.n where
  toFun := X.block
  map_zero' := by ext; simp [block]
  map_one' := by
    refine Matrix.ext fun i j => ?_
    rw [MonoidAlgebra.one_def, block_single]
    simp [point, Matrix.one_apply, eq_comm, MonoidAlgebra.one_def]
  map_add' := X.block_add
  map_mul' := X.block_mul

def rank : SylvesterRank (MonoidAlgebra ℂ F) :=
  ((vnRankSylvester X.H).amplification (Fin X.n)).comap X.representation

def matrix {m n : ℕ} (A : Mat (MonoidAlgebra ℂ F) m n) :=
  SylvesterRank.flatten (A.map X.representation)

theorem rank_eq {m n : ℕ} (A : Mat (MonoidAlgebra ℂ F) m n) :
    X.rank.rank A = vnRank (X.matrix A) / X.n := by
  change (vnRankSylvester X.H).rankOf (X.matrix A) / Fintype.card (Fin X.n) = _
  rw [rankOf_vnRankSylvester, Fintype.card_fin]

theorem scalarRank_eq (x : MonoidAlgebra ℂ F) :
    X.rank.scalarRank x = (vnRankSylvester X.H).rank (X.block x) / X.n := by
  change ((vnRankSylvester X.H).amplification (Fin X.n)).scalarRank (X.block x) = _
  rw [SylvesterRank.scalarRank_amplification, SylvesterRank.rankOf_fin, Fintype.card_fin]

def Converges (q : F →* G) (Y : I → Biset.{u} F) (l : Filter I) : Prop :=
  ∀ m n (A : Mat (MonoidAlgebra ℂ F) m n),
    Tendsto (fun i => (Y i).rank.rank A) l (nhds (vnRank (A.map (mapDomain q))))

end Biset

end B0194
