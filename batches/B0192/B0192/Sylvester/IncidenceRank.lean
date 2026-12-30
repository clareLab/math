module

public import B0192.Sylvester.Incidence

@[expose] public section

namespace B0192

universe u

open Matrix LinearMap

variable {E : Type*} [DivisionRing E] {R : Type u} [Ring R] {U : DivRep R}
  {ι κ : Type*} [Fintype ι] [Fintype κ]

def IsIncidenceRank {D : Type*} [DivisionRing D] (e : E →+* D) (A : Matrix ι κ D)
    (c : ∀ n : ℕ, Matrix κ (Fin n) E → ℕ) : Prop :=
  ∃ (l r : ℕ) (L : Matrix κ (Fin l) E) (V : Matrix κ (Fin r) E),
    columnRank A = c l L ∧ columnRank A = c r V ∧
    ∀ (n : ℕ) (W : Matrix κ (Fin n) E), columnRank A ≤ c n W ∧
      (columnRank A = c n W → ker (mulVecRight A) ≤ range (mulVecRight (W.map e)) ∧
        range (mulVecRight W) ≤ range (mulVecRight V)) ∧
      (ker (mulVecRight A) ≤ range (mulVecRight (W.map e)) →
        range (mulVecRight L) ≤ range (mulVecRight W))

theorem incidence_rank_of_derivation [DecidableEq ι] [DecidableEq κ]
    (hu : U.IsUniversal) (hr : IsSylvesterDomain R)
    (f : E →+* R) (A B : Matrix ι κ R)
    (c : ∀ n : ℕ, Matrix κ (Fin n) E → ℕ)
    (hc : ∀ n W, c n W = incidenceCost (U.map.comp f) (A.map U.map) (B.map U.map) W)
    (hd : let g := leftMultiplication U.D
      ∀ w : Module.End ℤ U.D, (∀ a, w * g (U.map (f a)) = g (U.map (f a)) * w) →
        ∃ (δ : R →+ Module.End ℤ U.D) (P : Matrix ι ι (Module.End ℤ U.D)),
          (∀ a b, δ (a * b) = δ a * g (U.map b) + g (U.map a) * δ b) ∧
          (∀ a, δ (f a) = 0) ∧
          A.map δ = (B.map U.map).map g * diagonal (fun _ : κ => w) +
            P * (A.map U.map).map g) :
    IsIncidenceRank (U.map.comp f) (A.map U.map) c := by
  let e := U.map.comp f
  let M := A.map U.map
  let N := B.map U.map
  suffices h : ∀ (n : ℕ) (W : Matrix κ (Fin n) E) (Z : Matrix (Fin n) κ U.D),
      M * W.map e * Z = 0 → IndependentRowsOver e Z →
      ∀ Y : Matrix ι ι U.D, Y * (M * W.map e) = 0 → Y * (N * W.map e) = 0 by
    obtain ⟨l, L, hl, hleast⟩ := exists_least_incidence_minimizer e M N h
    obtain ⟨r, V, hv, hgreat⟩ :=
      exists_greatest_incidence_minimizer e M N ⟨l, L, hl⟩
    refine ⟨l, r, L, V, (hc l L).symm ▸ hl, (hc r V).symm ▸ hv, fun n W => ?_⟩
    rw [hc]
    obtain ⟨hb, he⟩ := incidenceCost_bound e M N W
    exact ⟨hb, fun hh => ⟨(he.mp hh).1, hgreat n W hh⟩, hleast n W⟩
  intro n W Z hz hi Y hy
  apply hi.eq_zero_of_variation
  intro g w hw
  obtain ⟨δ, P, hδ, hf, ha⟩ := hd w hw
  have he : (A * W.map f).map U.map = M * W.map e := by rw [Matrix.map_mul]; rfl
  have hm := mul_derivation_mul_eq_zero hu hr g δ hδ (A * W.map f) Y Z
    (by rw [he]; exact hy) (by rw [he]; exact hz)
  have hw0 : (W.map f).map δ = 0 := by ext i j : 1; exact hf _
  have hw1 : diagonal (fun _ : κ => w) * (W.map e).map g =
      (W.map e).map g * diagonal (fun _ : Fin n => w) := by
    ext i j : 1
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
    exact hw _
  have he' : (A * W.map f).map δ = (N * W.map e).map g * diagonal (fun _ => w) +
      P * (M * W.map e).map g := by
    rw [map_matrix_mul_of_leibniz (g.comp U.map) δ hδ, hw0, Matrix.mul_zero, add_zero]
    change A.map δ * (W.map e).map g = _
    rw [ha, Matrix.add_mul, Matrix.mul_assoc, hw1, ← Matrix.mul_assoc,
      ← Matrix.map_mul, Matrix.mul_assoc P, ← Matrix.map_mul]
  have hx : (M * W.map e).map g * Z.map g = 0 := by
    rw [← Matrix.map_mul, hz, Matrix.map_zero _ (map_zero g)]
  rw [he', Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc _ (P * _), Matrix.mul_assoc P,
    hx, Matrix.mul_zero, Matrix.mul_zero, add_zero, ← Matrix.mul_assoc, ← Matrix.map_mul] at hm
  exact hm

end B0192
