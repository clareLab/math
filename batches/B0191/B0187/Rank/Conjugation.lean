module

public import B0187.Rank.Tensor

@[expose] public section

namespace B0187

noncomputable section

open Statements Matrix
open scoped Kronecker

variable {k : Type*} [Field k] {n : ℕ → ℕ} {ω : Ultrafilter ℕ}

def tensorOperator (x y : RankUltraproduct k n ω) : RankUltraproduct k (squareSize n) ω :=
  projection k _ ω (tensorSequence (representative x) (representative y))

variable (hn : ∀ i, 0 < n i)
include hn

theorem tensorOperator_projection (X Y : MatrixSequence k n) :
    tensorOperator (projection k n ω X) (projection k n ω Y) =
      projection k _ ω (tensorSequence X Y) :=
  projection_tensorSequence_congr hn (projection_representative _) (projection_representative _)

theorem tensorOperator_mul (x y z w : RankUltraproduct k n ω) :
    tensorOperator x y * tensorOperator z w = tensorOperator (x * z) (w * y) := by
  unfold tensorOperator
  rw [← map_mul, tensorSequence_mul]
  exact projection_tensorSequence_congr hn (by simp) (by simp)

theorem tensorOperator_one :
    tensorOperator (1 : RankUltraproduct k n ω) 1 = 1 := by
  simpa [tensorSequence_one] using
    (tensorOperator_projection (k := k) (ω := ω) hn 1 1)

theorem tensorOperator_sub (x y : RankUltraproduct k n ω) :
    tensorOperator x 1 - tensorOperator y 1 = tensorOperator (x - y) 1 := by
  unfold tensorOperator
  rw [← map_sub, tensorSequence_sub_left]
  exact projection_tensorSequence_congr hn (by simp) rfl

theorem tensorOperator_injective :
    Function.Injective (fun x : RankUltraproduct k n ω => tensorOperator x 1) := by
  intro x y he
  have hz : tensorOperator (x - y) 1 = 0 := by
    rw [← tensorOperator_sub hn]; exact sub_eq_zero.mpr he
  have h := entryRank_tensorSequence (ω := ω) hn (representative (x - y))
    (representative (1 : RankUltraproduct k n ω))
  have hr := isSylvesterRank_quotientRank (k := k) (ω := ω) hn
  have h1 : entryRank (quotientRank k n ω) 1 = 1 := by
    have e : (Matrix.of fun _ _ => (1 : RankUltraproduct k n ω) :
        Matrix (Fin 1) (Fin 1) (RankUltraproduct k n ω)) = 1 := by
      ext i j
      simp [Matrix.one_apply, Subsingleton.elim i j]
    rw [entryRank, e, hr.one]
  unfold tensorOperator at hz
  have hq := isSylvesterRank_quotientRank (k := k) (ω := ω) (n := squareSize n)
    (fun i => Nat.mul_pos (hn i) (hn i))
  rw [hz, hq.entryRank_zero, projection_representative, projection_representative, h1, mul_one] at h
  exact sub_eq_zero.mp (isFaithful_quotientRank hn _ h.symm)

theorem tensorOperator_eq_iff (x : RankUltraproduct k n ω) :
    tensorOperator x 1 = tensorOperator 1 x ↔ x ∈ Set.center _ := by
  constructor
  · intro h
    apply Semigroup.mem_center_iff.mpr
    intro y
    apply tensorOperator_injective hn
    have hh := tensorOperator_mul hn y 1 x 1
    have he := tensorOperator_mul hn x 1 y 1
    rw [one_mul, h, tensorOperator_mul hn, mul_one, mul_one] at hh
    rw [one_mul, h, tensorOperator_mul hn, one_mul, one_mul] at he
    exact hh.symm.trans he
  · intro h
    obtain ⟨c, rfl⟩ := (mem_center_rankUltraproduct_iff x).mp h
    rw [← map_one (projection k n ω), tensorOperator_projection hn, tensorOperator_projection hn]
    congr 1
    funext i
    ext a b
    simp [tensorSequence, scalarSequence, kroneckerMap_apply, Matrix.one_apply]

def tensorConjugationHom (k : Type*) [Field k] (ω : Ultrafilter ℕ) {n : ℕ → ℕ} (hn : ∀ i, 0 < n i) :
    (RankUltraproduct k n ω)ˣ →* (RankUltraproduct k (squareSize n) ω)ˣ :=
  MonoidHom.toHomUnits
    { toFun := fun x => tensorOperator x.val (x⁻¹).val
      map_one' := by simp [tensorOperator_one hn]
      map_mul' := fun x y => by rw [tensorOperator_mul hn, _root_.mul_inv_rev]; rfl }

theorem tensorConjugationHom_eq_one_iff (x : (RankUltraproduct k n ω)ˣ) :
    tensorConjugationHom k ω hn x = 1 ↔ x.val ∈ Set.center _ := by
  rw [← tensorOperator_eq_iff hn]
  constructor
  · intro h
    have he : tensorOperator x.val (x⁻¹).val = 1 := congrArg Units.val h
    have hh := tensorOperator_mul hn x.val (x⁻¹).val 1 x.val
    rwa [he, one_mul, mul_one, Units.mul_inv, eq_comm] at hh
  · intro h
    apply Units.ext
    change tensorOperator x.val (x⁻¹).val = 1
    have hh := tensorOperator_mul hn x.val 1 1 (x⁻¹).val
    rw [mul_one, mul_one, h, tensorOperator_mul hn, one_mul, Units.inv_mul,
      tensorOperator_one hn] at hh
    exact hh.symm

end

end B0187
