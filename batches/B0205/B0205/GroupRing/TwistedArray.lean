module

public import B0205.GroupRing.Statements
public import B0205.GroupRing.Submodular
public import B0194.Rank.Amplification
public import B0194.Rank.RelativeMaximality
public import Mathlib.Algebra.MonoidAlgebra.Lift
public import Mathlib.Algebra.MonoidAlgebra.MapDomain

@[expose] public noncomputable section

namespace B0205.GroupRing

open Matrix MonoidAlgebra B0194
open scoped Classical

variable {G E Q : Type*} [Group G] [DivisionRing E] [Group Q] [Fintype Q] {m n : ℕ}

variable (E) in
def permutationHom (π : G →* Q) : G →* Matrix Q Q (MonoidAlgebra E G) where
  toFun g := Matrix.of fun x y => if π g * y = x then single g 1 else 0
  map_one' := by
    refine Matrix.ext fun x y => ?_
    simp only [Matrix.of_apply, map_one, one_mul, Matrix.one_apply, ← one_def]
    split_ifs <;> simp_all
  map_mul' a b := by
    refine Matrix.ext fun x y => ?_
    simp only [Matrix.mul_apply, Matrix.of_apply, ite_mul, mul_ite, zero_mul, mul_zero,
      single_mul_single, one_mul, map_mul, mul_assoc]
    rw [Finset.sum_eq_single (π b * y)]
    · simp
    · intro z _ hz
      simp [Ne.symm hz]
    · simp

theorem permutationHom_apply (π : G →* Q) (g : G) (x y : Q) :
    permutationHom E π g x y = if π g * y = x then single g 1 else 0 :=
  rfl

variable (G Q) in
def scalarHom : E →+* Matrix Q Q (MonoidAlgebra E G) :=
  (scalar Q).comp singleOneRingHom

omit [Group Q] in
theorem scalarHom_apply (c : E) : scalarHom G Q c = diagonal fun _ => single 1 c :=
  rfl

theorem scalarHom_commute (π : G →* Q) (c : E) (g : G) :
    Commute (scalarHom G Q c) (permutationHom E π g) := by
  change scalarHom G Q c * permutationHom E π g = permutationHom E π g * scalarHom G Q c
  refine Matrix.ext fun x y => ?_
  rw [scalarHom_apply, diagonal_mul, mul_diagonal, permutationHom_apply]
  split_ifs <;> simp [single_mul_single]

def diagonalTwist (π : G →* Q) : MonoidAlgebra E G →+* Matrix Q Q (MonoidAlgebra E G) :=
  liftNCRingHom (scalarHom G Q) (permutationHom E π) (scalarHom_commute π)

theorem diagonalTwist_single (π : G →* Q) (g : G) (c : E) (x y : Q) :
    diagonalTwist π (single g c) x y = if π g * y = x then single g c else 0 := by
  rw [diagonalTwist, liftNCRingHom_single, scalarHom_apply, diagonal_mul, permutationHom_apply]
  split_ifs <;> simp [single_mul_single]

theorem diagonalTwist_apply (π : G →* Q) (a : MonoidAlgebra E G) (x y : Q) :
    diagonalTwist π a x y = a.coeff.sum fun g c => if π g * y = x then single g c else 0 := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb =>
    rw [map_add, Matrix.add_apply, ha, hb, coeff_add, Finsupp.sum_add_index' (fun g => by simp)
      (fun g c d => by split_ifs <;> simp [MonoidAlgebra.single_add])]
  | single g c =>
    rw [diagonalTwist_single, coeff_single, Finsupp.sum_single_index (by simp)]

theorem flatten_map_diagonalTwist (π : G →* Q) (A : Mat (MonoidAlgebra E G) m n) :
    SylvesterRank.flatten (A.map (diagonalTwist π)) = permutationTwist π A := by
  refine Matrix.ext fun ⟨i, x⟩ ⟨j, y⟩ => ?_
  exact diagonalTwist_apply π (A i j) x y

def twistRank (s : SylvesterRank (MonoidAlgebra E G)) (π : G →* Q) :
    SylvesterRank (MonoidAlgebra E G) :=
  (s.amplification Q).comap (diagonalTwist π)

theorem twistRank_rank (s : SylvesterRank (MonoidAlgebra E G)) (π : G →* Q)
    (A : Mat (MonoidAlgebra E G) m n) :
    (twistRank s π).rank A = permutationTwistRank s π A := by
  change s.rankOf (SylvesterRank.flatten (A.map (diagonalTwist π))) / _ = _
  rw [flatten_map_diagonalTwist]
  rfl

omit [Fintype Q] in
theorem permutationTwist_mul_right (π : G →* Q) (A : Mat (MonoidAlgebra E G) m n)
    (i : Fin m) (j : Fin n) (x y g : Q) :
    permutationTwist π A (i, x * g) (j, y * g) = permutationTwist π A (i, x) (j, y) := by
  simp only [permutationTwist, ← mul_assoc, mul_left_inj]

theorem permutationTwistRank_nonneg (s : SylvesterRank (MonoidAlgebra E G)) (π : G →* Q)
    (A : Mat (MonoidAlgebra E G) m n) : 0 ≤ permutationTwistRank s π A :=
  div_nonneg (rankOf_nonneg s _) (by positivity)

theorem permutationTwistRank_le (s : SylvesterRank (MonoidAlgebra E G)) (π : G →* Q)
    (A : Mat (MonoidAlgebra E G) m n) : permutationTwistRank s π A ≤ n := by
  have h := rankOf_le_card s (permutationTwist π A)
  rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul] at h
  rw [permutationTwistRank, div_le_iff₀ (by exact_mod_cast Fintype.card_pos)]
  exact h

theorem diagonalTwist_comp_subtype (π : G →* Q) (H : Subgroup G) :
    (diagonalTwist π).comp (mapDomainRingHom E H.subtype) =
      (RingHom.mapMatrix (mapDomainRingHom E H.subtype)).comp
        (diagonalTwist (π.comp H.subtype)) := by
  refine MonoidAlgebra.ringHom_ext (fun c => ?_) (fun h => ?_) <;>
    refine Matrix.ext fun x y => ?_ <;>
    rw [RingHom.comp_apply, RingHom.comp_apply, mapDomainRingHom_apply, mapDomain_single,
      RingHom.mapMatrix_apply, Matrix.map_apply, diagonalTwist_single, diagonalTwist_single,
      apply_ite (mapDomainRingHom E H.subtype), map_zero, mapDomainRingHom_apply,
      mapDomain_single] <;> rfl

theorem permutationTwist_map_subtype (π : G →* Q) (H : Subgroup G)
    (B : Mat (MonoidAlgebra E H) m n) :
    permutationTwist π (B.map (mapDomainRingHom E H.subtype)) =
      (permutationTwist (π.comp H.subtype) B).map (mapDomainRingHom E H.subtype) := by
  rw [← flatten_map_diagonalTwist, ← flatten_map_diagonalTwist]
  refine Matrix.ext fun ⟨i, x⟩ ⟨j, y⟩ => ?_
  have h := RingHom.congr_fun (diagonalTwist_comp_subtype π H) (B i j)
  exact congrFun (congrFun h x) y

theorem permutationTwistRank_map_subtype (s : SylvesterRank (MonoidAlgebra E G)) (π : G →* Q)
    (H : Subgroup G) (B : Mat (MonoidAlgebra E H) m n) :
    permutationTwistRank s π (B.map (mapDomainRingHom E H.subtype)) =
      permutationTwistRank (s.comap (mapDomainRingHom E H.subtype)) (π.comp H.subtype) B := by
  rw [permutationTwistRank, permutationTwistRank, permutationTwist_map_subtype]
  rfl

end B0205.GroupRing
