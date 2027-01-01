module

public import B0205.Crossed.CrossedProduct
public import B0194.Rank.Amplification
public import B0194.Rank.RelativeMaximality

@[expose] public noncomputable section

namespace B0205

open B0194 Matrix
open scoped Classical

variable {E : Type*} {G : Type*} {R : Type*} [DivisionRing E] [Group G] [Ring R]

namespace CrossedProduct

variable (C : CrossedProduct E G R) {X : Type*}

def twistWith (f : G → Equiv.Perm X) (x : R) : Matrix X X R :=
  fun α β => (C.coeff x).sum fun g a => if f g β = α then C.ι a * C.u g else 0

theorem twistWith_homogeneous (f : G → Equiv.Perm X) (a : E) (g : G) :
    C.twistWith f (C.ι a * C.u g) =
      Matrix.of fun α β => if f g β = α then C.ι a * C.u g else 0 := by
  ext α β
  simp only [twistWith, coeff_homogeneous, Matrix.of_apply]
  rw [Finsupp.sum_single_index (by simp)]

theorem twistWith_zero (f : G → Equiv.Perm X) : C.twistWith f 0 = 0 := by
  ext α β
  simp [twistWith, coeff_zero]

theorem twistWith_add (f : G → Equiv.Perm X) (x y : R) :
    C.twistWith f (x + y) = C.twistWith f x + C.twistWith f y := by
  ext α β
  simp only [twistWith, coeff_add, Matrix.add_apply]
  rw [Finsupp.sum_add_index' (fun _ => by simp)
    (fun _ _ _ => by split_ifs <;> simp [map_add, add_mul])]

def twistAdd (f : G → Equiv.Perm X) : R →+ Matrix X X R where
  toFun := C.twistWith f
  map_zero' := C.twistWith_zero f
  map_add' := C.twistWith_add f

theorem twistWith_mul_homogeneous [Fintype X] (f : G → Equiv.Perm X) {g h : G}
    (hf : f (g * h) = f g * f h) (a b : E) :
    C.twistWith f (C.ι a * C.u g * (C.ι b * C.u h)) =
      C.twistWith f (C.ι a * C.u g) * C.twistWith f (C.ι b * C.u h) := by
  rw [homogeneous_mul, twistWith_homogeneous, twistWith_homogeneous, twistWith_homogeneous]
  ext α β
  rw [Matrix.mul_apply, Finset.sum_eq_single (f h β)]
  · simp only [Matrix.of_apply]
    rw [hf, Equiv.Perm.mul_apply]
    by_cases hα : f g (f h β) = α
    · simp only [hα, ↓reduceIte]
      rw [homogeneous_mul]
    · simp [hα]
  · intro γ _ hγ
    simp [Ne.symm hγ]
  · simp

theorem twistWith_mul [Fintype X] {H : Subgroup G} (f : G → Equiv.Perm X)
    (hf : ∀ g ∈ H, ∀ h ∈ H, f (g * h) = f g * f h) {x y : R} (hx : C.IsSupportedIn H x)
    (hy : C.IsSupportedIn H y) :
    C.twistWith f (x * y) = C.twistWith f x * C.twistWith f y := by
  refine C.induction_on_subgroup
    (P := fun x => C.twistWith f (x * y) = C.twistWith f x * C.twistWith f y) hx ?_ ?_ ?_
  · simp [twistWith_zero]
  · intro g hg a
    refine C.induction_on_subgroup (P := fun y => C.twistWith f (C.ι a * C.u g * y) =
      C.twistWith f (C.ι a * C.u g) * C.twistWith f y) hy ?_ ?_ ?_
    · simp [twistWith_zero]
    · intro h hh b
      exact C.twistWith_mul_homogeneous f (hf g hg h hh) a b
    · intro y z hy hz
      simp only [mul_add, twistWith_add, hy, hz]
  · intro x z hx hz
    simp only [add_mul, twistWith_add, hx, hz]

theorem twistWith_one [Fintype X] (f : G → Equiv.Perm X) (hf : f 1 = 1) :
    C.twistWith f 1 = 1 := by
  have h1 : (1 : R) = C.ι 1 * C.u 1 := by rw [map_one, one_mul, C.u_one, Units.val_one]
  rw [h1, twistWith_homogeneous, ← h1, hf]
  ext α β
  simp [Matrix.one_apply, eq_comm]

theorem isSupportedIn_top (x : R) : C.IsSupportedIn ⊤ x := fun _ _ => Subgroup.mem_top _

def twistHom [Fintype X] (ρ : G →* Equiv.Perm X) : R →+* Matrix X X R where
  toFun := C.twistWith ρ
  map_one' := C.twistWith_one ρ (map_one ρ)
  map_mul' x y := C.twistWith_mul (H := ⊤) ρ (fun g _ h _ => map_mul ρ g h)
    (C.isSupportedIn_top x) (C.isSupportedIn_top y)
  map_zero' := C.twistWith_zero ρ
  map_add' := C.twistWith_add ρ

theorem twistHom_apply [Fintype X] (ρ : G →* Equiv.Perm X) (x : R) :
    C.twistHom ρ x = C.twistWith ρ x :=
  rfl

theorem twistMatrix_eq_flatten [Fintype X] (ρ : G →* Equiv.Perm X) {m n : ℕ} (A : Mat R m n) :
    C.twistMatrix ρ A = SylvesterRank.flatten (A.map (C.twistHom ρ)) :=
  rfl

def twistRank [Fintype X] [Nonempty X] (s : SylvesterRank R) (ρ : G →* Equiv.Perm X) :
    SylvesterRank R :=
  (s.amplification X).comap (C.twistHom ρ)

theorem twistRank_rank [Fintype X] [Nonempty X] (s : SylvesterRank R) (ρ : G →* Equiv.Perm X)
    {m n : ℕ} (A : Mat R m n) :
    (C.twistRank s ρ).rank A = s.rankOf (C.twistMatrix ρ A) / Fintype.card X :=
  rfl

end CrossedProduct

end B0205
