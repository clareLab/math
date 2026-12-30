module

public import B0191.Hyperlinear.CornerUnitaries

@[expose] public section

namespace B0191

noncomputable section

open scoped ComplexOrder

open Matrix Filter Topology

variable {G : Type} [Group G] {a : G} {M : CornerModel G a}

structure CornerLift (M : CornerModel G a) where
  size : ℕ → ℕ
  isometry : ∀ i, Matrix (Fin (M.size i)) (Fin (size i)) ℂ
  unitary : ∀ i, G → Bool → UnitaryMatrix (size i)
  left : ∀ i, (isometry i)ᴴ * isometry i = 1
  right : ∀ i, isometry i * (isometry i)ᴴ = M.p i
  scalar_gap : ∀ i, HasScalarGap M.generators (unitary i) (M.gap ^ 2)
  mean : ∀ i g, (1 / 2 : ℂ) • ((unitary i g true).val + (unitary i g false).val) =
    (isometry i)ᴴ * (M.unitary i g).val * isometry i

theorem exists_cornerLift (M : CornerModel G a) : Nonempty (CornerLift M) := by
  choose m V hv hp using fun i => Spectral.exists_isometry_of_isProjection
    (M.hermitian i) (M.idempotent i)
  choose u hu he using fun i =>
    (M.expansion i).exists_unitaries M.gap_pos (hv i) (hp i)
  exact ⟨⟨m, V, u, hv, hp, hu, he⟩⟩

namespace CornerLift

variable (L : CornerLift M)

theorem positive (i : ℕ) : 0 < L.size i := by
  have ht := M.trace_pos i
  rw [cornerMatrix_trace (L.left i) (L.right i)] at ht
  by_contra! h
  simp [Nat.eq_zero_of_le_zero h] at ht

theorem identity (i : ℕ) (b : Bool) : L.unitary i 1 b = 1 := by
  have h := L.mean i 1
  rw [M.identity] at h
  exact unitary_compression_one (L.left i) (L.right i) (M.hermitian i) (M.idempotent i)
    (M.positive i) (v := L.unitary i 1) h b

def embedded (g : G) (b : Bool) (i : ℕ) : ComplexMatrix (M.size i) :=
  cornerMatrix (L.isometry i) (L.unitary i g b).val

theorem approx (g : G) (b : Bool) :
    M.Vanishes (fun i => (M.unitary i g).val * M.p i - L.embedded g b i) := by
  have h := Tendsto.const_mul 4 (M.vanishes_commutator g)
  rw [mul_zero] at h
  refine squeeze_zero' (Eventually.of_forall fun i => M.nonneg i _) ?_ h
  refine Eventually.of_forall fun i => ?_
  dsimp only [cornerSq]
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (cornerMatrix_distance (L.left i) (L.right i)
    (M.hermitian i) (M.idempotent i) (U := M.unitary i g) (v := L.unitary i g) (L.mean i g) b)
      (M.trace_pos i).le

theorem mul_right {X : ∀ i, ComplexMatrix (M.size i)} (h : M.Vanishes X) (g : G) (b : Bool) :
    M.Vanishes (fun i => X i * L.embedded g b i) := by
  refine squeeze_zero' (Eventually.of_forall fun i => M.nonneg i _)
    (Eventually.of_forall fun i => ?_) h
  refine div_le_div_of_nonneg_right ?_ (M.trace_pos i).le
  rw [← matrixVector_star_norm, star_mul, ← matrixVector_star_norm (X i)]
  have he : star (L.embedded g b i) =
      cornerMatrix (L.isometry i) ((L.unitary i g b)⁻¹).val := cornerMatrix_star _ _
  rw [he]
  exact matrixVector_contraction (cornerMatrix_contraction (L.left i) _) _

theorem multiplicative (g h : G) (b : Bool) :
    Tendsto (fun i => ‖matrixVector (matrixDefect (fun x => L.unitary i x b) g h)‖)
      (hyperfilter ℕ) (𝓝 0) := by
  have ht := (((M.defect_right g h).sub (L.approx (g * h) b)).add
    (L.mul_right (L.approx g b) h b)).add ((L.approx h b).left (fun i => M.unitary i g))
  have hs : Tendsto (fun i => ‖matrixVector (matrixDefect (fun x => L.unitary i x b) g h)‖ ^ 2)
      (hyperfilter ℕ) (𝓝 0) := by
    refine Tendsto.congr (fun i => ?_) ht
    rw [← cornerMatrix_sq (L.left i) (L.right i) (M.positive i)]
    dsimp only [matrixDefect, embedded]
    rw [cornerMatrix_sub, cornerMatrix_mul (L.left i), Matrix.sub_mul, Matrix.sub_mul,
      Matrix.mul_sub, Matrix.mul_assoc (M.unitary i g).val (M.p i),
      cornerMatrix_mul_right (L.left i) (L.right i), Matrix.mul_assoc (M.unitary i g).val]
    congr 1
    abel
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hs.sqrt

def model (b : Bool) : UnitaryModel G where
  size := L.size
  unitary i g := L.unitary i g b
  positive := L.positive
  identity i := L.identity i b
  multiplicative g h := L.multiplicative g h b

end CornerLift

end

end B0191
