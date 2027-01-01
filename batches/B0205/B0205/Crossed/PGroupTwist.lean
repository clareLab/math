module

public import B0205.Crossed.BlockTriangular
public import B0205.Crossed.CrossedProduct
public import B0205.Crossed.UnitriangularFlag

@[expose] public noncomputable section

namespace B0205

open B0194 Matrix
open scoped Classical

variable {E : Type*} {G : Type*} {R : Type*} [DivisionRing E] [Group G] [Ring R]

def permutationMatrix {p : ℕ} {X : Type*} (σ : Equiv.Perm X) : Matrix X X (ZMod p) :=
  fun α β => if σ β = α then 1 else 0

theorem permutationMatrix_mul {p : ℕ} {X : Type*} [Fintype X] (σ τ : Equiv.Perm X) :
    (permutationMatrix (σ * τ) : Matrix X X (ZMod p)) =
      permutationMatrix σ * permutationMatrix τ := by
  ext α β
  rw [Matrix.mul_apply, Finset.sum_eq_single (τ β)]
  · show (if (σ * τ) β = α then (1 : ZMod p) else 0) =
      (if σ (τ β) = α then 1 else 0) * (if τ β = τ β then 1 else 0)
    rw [ite_eq_left rfl, mul_one]
    rfl
  · intro γ _ hγ
    simp [permutationMatrix, Ne.symm hγ]
  · simp

def permutationHom (p : ℕ) (X : Type*) [Fintype X] : Equiv.Perm X →* Matrix X X (ZMod p) where
  toFun σ := permutationMatrix σ
  map_one' := by
    ext α β
    simp [permutationMatrix, Matrix.one_apply, eq_comm]
  map_mul' σ τ := permutationMatrix_mul σ τ

def leftScalarBlock {S : Type*} [Ring S] {N m : ℕ} {X : Type*} (W : Matrix (Fin N) X S) :
    Matrix (Fin N × Fin m) (Fin m × X) S :=
  fun a b => if a.2 = b.1 then W a.1 b.2 else 0

def rightScalarBlock {S : Type*} [Ring S] {N n : ℕ} {X : Type*} (Z : Matrix X (Fin N) S) :
    Matrix (Fin n × X) (Fin N × Fin n) S :=
  fun a b => if a.1 = b.2 then Z a.2 b.1 else 0

theorem leftScalarBlock_mul_apply {S : Type*} [Ring S] {N m : ℕ} {X κ : Type*} [Fintype X]
    (W : Matrix (Fin N) X S) (M : Matrix (Fin m × X) κ S) (l : Fin N) (i : Fin m) (b : κ) :
    (leftScalarBlock (m := m) W * M : Matrix (Fin N × Fin m) κ S) (l, i) b =
      ∑ α, W l α * M (i, α) b := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single i]
  · simp [leftScalarBlock]
  · intro i' _ hi'
    simp [leftScalarBlock, Ne.symm hi']
  · simp

theorem mul_rightScalarBlock_apply {S : Type*} [Ring S] {N n : ℕ} {X κ : Type*} [Fintype X]
    (Z : Matrix X (Fin N) S) (M : Matrix κ (Fin n × X) S) (a : κ) (l : Fin N) (j : Fin n) :
    (M * rightScalarBlock (n := n) Z : Matrix κ (Fin N × Fin n) S) a (l, j) =
      ∑ β, M a (j, β) * Z β l := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single j]
  · simp [rightScalarBlock]
  · intro j' _ hj'
    simp [rightScalarBlock, hj']
  · simp

namespace CrossedProduct

variable (C : CrossedProduct E G R)

theorem twistMatrix_apply {X : Type*} (ρ : G →* Equiv.Perm X) {m n : ℕ} (A : Mat R m n)
    (i : Fin m) (α : X) (j : Fin n) (β : X) :
    C.twistMatrix ρ A (i, α) (j, β) =
      (C.coeff (A i j)).sum fun g a => if ρ g β = α then C.ι a * C.u g else 0 :=
  rfl

theorem twist_conjugate_apply {p : ℕ} [Fact p.Prime] [CharP R p] {X : Type*} [Fintype X]
    (ρ : G →* Equiv.Perm X) {m n N : ℕ} (A : Mat R m n) (W : Matrix (Fin N) X (ZMod p))
    (Z : Matrix X (Fin N) (ZMod p)) (l l' : Fin N) (i : Fin m) (j : Fin n) :
    (leftScalarBlock (W.map (ZMod.castHom (dvd_refl p) R)) * C.twistMatrix ρ A *
      rightScalarBlock (Z.map (ZMod.castHom (dvd_refl p) R)) :
        Matrix (Fin N × Fin m) (Fin N × Fin n) R) (l, i) (l', j) =
      (C.coeff (A i j)).sum fun g a =>
        ZMod.castHom (dvd_refl p) R
          ((W * permutationMatrix (ρ g) * Z : Matrix (Fin N) (Fin N) (ZMod p)) l l') *
          (C.ι a * C.u g) := by
  set c := ZMod.castHom (dvd_refl p) R
  have hc : ∀ (x : ZMod p) (y : R), c x * y = y * c x := fun x y => by
    rw [ZMod.castHom_apply, ZMod.cast_eq_val]
    exact Nat.cast_comm _ _
  rw [mul_rightScalarBlock_apply]
  simp only [leftScalarBlock_mul_apply]
  simp only [Matrix.map_apply, twistMatrix_apply, Finsupp.sum, Finset.mul_sum, Finset.sum_mul]
  simp only [Matrix.mul_apply, map_sum, map_mul, Finset.sum_mul]
  refine (Finset.sum_congr rfl fun β _ => Finset.sum_comm).trans ?_
  refine Finset.sum_comm.trans ?_
  refine Finset.sum_congr rfl fun g _ => ?_
  refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun α _ => ?_
  by_cases h : ρ g β = α
  · simp only [permutationMatrix, h, ↓reduceIte, map_one, mul_one]
    have h1 := hc (Z β l') (C.ι (C.coeff (A i j) g) * C.u g)
    rw [mul_assoc, ← h1]
    exact (mul_assoc _ _ _).symm
  · simp [permutationMatrix, h]

end CrossedProduct

theorem pGroup_twist_domination {X : Type*} [Fintype X] [Nonempty X] (C : CrossedProduct E G R)
    (p : ℕ) [Fact p.Prime] [CharP E p] (ρ : G →* Equiv.Perm X) (hK : IsPGroup p ρ.range)
    (s : SylvesterRank R) {m n : ℕ} (A : Mat R m n) :
    s.rank A ≤ s.rankOf (C.twistMatrix ρ A) / Fintype.card X := by
  have := C.charP p
  let P : ρ.range →* Matrix X X (ZMod p) := (permutationHom p X).comp ρ.range.subtype
  obtain ⟨Z, W, hZW⟩ := exists_unitriangular hK (Fintype.card X) X P rfl
  have hP : ∀ g, P ⟨ρ g, g, rfl⟩ = permutationMatrix (ρ g) := fun g => rfl
  have hd : ∀ l i j, (leftScalarBlock (W.map (ZMod.castHom (dvd_refl p) R)) *
      C.twistMatrix ρ A * rightScalarBlock (Z.map (ZMod.castHom (dvd_refl p) R)) :
        Matrix (Fin (Fintype.card X) × Fin m) (Fin (Fintype.card X) × Fin n) R)
        (l, i) (l, j) = A i j := by
    intro l i j
    rw [C.twist_conjugate_apply]
    have h1 : ∀ g, (W * permutationMatrix (ρ g) * Z : Matrix _ _ (ZMod p)) l l = 1 :=
        fun g => by
      rw [← hP g]
      exact (hZW _).1 l
    simp only [h1, map_one, one_mul]
    exact C.sum_coeff (A i j)
  have hl : ∀ l l' i j, l' < l → (leftScalarBlock (W.map (ZMod.castHom (dvd_refl p) R)) *
      C.twistMatrix ρ A * rightScalarBlock (Z.map (ZMod.castHom (dvd_refl p) R)) :
        Matrix (Fin (Fintype.card X) × Fin m) (Fin (Fintype.card X) × Fin n) R)
        (l, i) (l', j) = 0 := by
    intro l l' i j hll
    rw [C.twist_conjugate_apply]
    have h1 : ∀ g, (W * permutationMatrix (ρ g) * Z : Matrix _ _ (ZMod p)) l l' = 0 :=
        fun g => by
      rw [← hP g]
      exact (hZW _).2 l l' hll
    simp [h1]
  have h2 := le_rankOf_blockTriangular s A (Fintype.card X) _ hd hl
  have h3 : s.rankOf (leftScalarBlock (W.map (ZMod.castHom (dvd_refl p) R)) *
      C.twistMatrix ρ A * rightScalarBlock (Z.map (ZMod.castHom (dvd_refl p) R)) :
        Matrix (Fin (Fintype.card X) × Fin m) (Fin (Fintype.card X) × Fin n) R) ≤
      s.rankOf (C.twistMatrix ρ A) :=
    (s.rankOf_mul_le_left _ _).trans (s.rankOf_mul_le_right _ _)
  have hX : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
  rw [le_div_iff₀ hX]
  linarith

theorem pGroupTwistDomination : Statements.PGroupTwistDomination := by
  intro G E R X _ _ _ _ _ C p _ _ ρ hK s m n A
  exact pGroup_twist_domination C p ρ hK s A

end B0205
