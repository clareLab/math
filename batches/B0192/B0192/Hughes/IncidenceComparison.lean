module

public import B0192.Hughes.IncidenceTwist
public import B0192.Sylvester.ColumnSpace

public section

namespace B0192

open SkewLaurentSeries MulAction Matrix

variable {G U D V : Type*} [Group G] [Group U] [DivisionRing D] [MulAction G V]
  {deg : U →* G} {φ : U →* Dˣ} {J : Subgroup G} {ψ : J →* Multiplicative ℤ}
  {μ ν : Type*} [Fintype μ] [Fintype ν]

theorem columnRank_eq_of_translated_twists
    (hd : Function.Surjective deg)
    (hi : ∀ (v : V) (P : Subgroup G), P ≤ stabilizer G v →
      ∀ β : P →* Multiplicative ℤ, Function.Surjective β → IsPowerIndependent deg φ β)
    {A : Matrix μ ν D} {B : Matrix μ ν (CentralLaurentSeries D)}
    (x : μ → V) (y : ν → V) (t : ν → U)
    (h : ∀ i j, TwistRelation deg φ ψ (x i) (y j) (A i j * (φ (t j) : D))
      (B i j * C 1 (φ (t j) : D))) : columnRank A = columnRank B := by
  rw [← columnRank_scale A (fun _ => 1) (fun j => (φ (t j) : D))
      (fun _ => one_ne_zero) (fun _ => Units.ne_zero _),
    ← columnRank_scale B (fun _ => 1) (fun j => C 1 (φ (t j) : D))
      (fun _ => one_ne_zero)
      (fun _ => (map_ne_zero_iff (C 1) (C (1 : RingAut D)).injective).mpr
        (Units.ne_zero _))]
  refine columnRank_eq_of_stabilizer_twists (ψ := ψ) (r := x) (c := y) ?_ hd hi
  intro i j
  rw [Matrix.of_apply, Matrix.of_apply, one_mul, one_mul]
  exact h i j

variable {I : Type*} [Fintype I] [DecidableEq I] {ι κ : I → Type*}
  [∀ i, Fintype (ι i)] [∀ i, Fintype (κ i)]
  {E : I → Subgroup G} {s : ∀ i, ι i → U} {v w : I → V} {x : μ → V}

theorem columnRank_eq_of_incidence_twists
    (hd : Function.Surjective deg)
    (hi : ∀ (v : V) (P : Subgroup G), P ≤ stabilizer G v →
      ∀ β : P →* Multiplicative ℤ, Function.Surjective β → IsPowerIndependent deg φ β)
    {P Q : Matrix μ (Σ i, ι i) D} {P' Q' : Matrix μ (Σ i, ι i) (CentralLaurentSeries D)}
    {W : ∀ i, Matrix (ι i) (κ i) (unitClosure deg φ (E i))}
    {B : ∀ i, Matrix (ι i) (κ i) (CentralLaurentSeries D)} {r : ∀ i, κ i → ι i}
    (hp : ∀ a i j, IncidenceTwist deg φ ψ (x a) (v i) (s i j) (P a ⟨i, j⟩) (P' a ⟨i, j⟩))
    (hq : ∀ a i j, IncidenceTwist deg φ ψ (x a) (w i) (s i j) (Q a ⟨i, j⟩) (Q' a ⟨i, j⟩))
    (hw : ∀ i j k, IsEdgeTwist V deg φ (E i) ψ (s i j) (s i (r i k)) (W i j k) (B i j k))
    (hv : ∀ i, E i ≤ stabilizer G (v i)) (hw' : ∀ i, E i ≤ stabilizer G (w i)) :
    let Y := blockDiagonal' (fun j => (W j).map (unitClosure deg φ (E j)).subtype)
    columnRank (fromCols (P * Y) (Q * Y)) =
      columnRank (fromCols (P' * blockDiagonal' B) (Q' * blockDiagonal' B)) := by
  let t (j : Σ i, κ i) := s j.1 (r j.1 j.2)
  let y (a : I → V) (j : Σ i, κ i) := deg (t j) • a j.1
  refine columnRank_eq_of_translated_twists (ψ := ψ) hd hi x (Sum.elim (y v) (y w))
    (Sum.elim (fun j => (t j)⁻¹) (fun j => (t j)⁻¹)) ?_
  rintro a (⟨i, b⟩ | ⟨i, b⟩)
  · exact twistRelation_mul_blockDiagonal' hp hw hv a i b
  · exact twistRelation_mul_blockDiagonal' hq hw hw' a i b

omit [Fintype μ] in
theorem columnRank_add_le_fromCols (P Q : Matrix μ ν D) :
    columnRank (P + Q) ≤ columnRank (fromCols P Q) := by
  classical
  have he : P + Q = fromCols P Q * fromRows 1 1 := by
    rw [fromCols_mul_fromRows, Matrix.mul_one, Matrix.mul_one]
  rw [he]
  exact columnRank_mul_le_left _ _

theorem columnRank_fromCols_le_of_annihilator (P Q : Matrix μ ν D)
    (h : ∀ Y : Matrix μ μ D, Y * (P + Q) = 0 → Y * Q = 0) :
    columnRank (fromCols P Q) ≤ columnRank (P + Q) := by
  classical
  obtain ⟨Z, hz⟩ := exists_mul_of_left_annihilator (P + Q) Q h
  have he : fromCols P Q = (P + Q) * fromCols (1 - Z) Z := by
    rw [mul_fromCols, Matrix.mul_sub, Matrix.mul_one, ← hz, add_sub_cancel_right]
  rw [he]
  exact columnRank_mul_le_left _ _

end B0192
