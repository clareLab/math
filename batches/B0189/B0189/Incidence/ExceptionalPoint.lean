module

public import B0189.Incidence.CoordinateFrame

@[expose] public section

namespace B0189.Incidence.FourCoordinates

open Axes

variable {R : Type} [Ring R] [Algebra ℂ R] {K M X : R}

theorem exceptional_point (f : FourCoordinates R K) (g : Axes R M)
    (d : IdempotentDimension R)
    (left : ∀ a b, d.dim (a * b) ≤ d.dim a) (right : ∀ a b, d.dim (a * b) ≤ d.dim b)
    (hd : d.dim 1 = 5 * d.dim K) (hg : g.total = K)
    (P Z : Fin 4 → R) (hp : ∀ i, IsCoordinate K (P i))
    (hi : ∀ i, IsPoint d M (P i))
    (hs : ∀ i, ∃ V W,
      IsPair V (g.x - signed (secondSign i) g.y) (g.a - signed (secondSign i) g.b) ∧
      IsPair W (g.x - signed (thirdSign i) g.z) (g.a - signed (thirdSign i) g.c) ∧
      V * P i = 0 ∧ W * P i = 0 ∧ P i * V = 0 ∧ P i * W = 0)
    (hz : ∀ i, IsPoint d K (Z i))
    (k : Fin 4 → Fin 4) (hk : ∀ i, i ≠ k i)
    (U : R) (hu : IsCoordinate K U) (hu' : U * U + K = (6 : ℂ) • U)
    (hc : ∀ i j, j ≠ k i → (f.y j -
      (if i = j then (2 : ℂ) • U - (13 : ℂ) • K else K) * f.y (k i)) * Z i = 0)
    (hr : ∀ i j, j ≠ k i → Z i * (f.x j - f.x (k i) *
      (if i = j then (-2 : ℂ) • U - K else K)) = 0)
    (ht : ∀ i, (P i * f.y (k i) + (K - P i) * f.p) * Z i = 0)
    (ht' : ∀ i, Z i * (f.x (k i) * P i + f.e * (K - P i)) = 0)
    (hx : X * X = X) (he : X * f.e = 0) (hq : f.p * X = 0)
    (hxl : ∀ i, X * Z i = 0) (hxr : ∀ i, Z i * X = 0) :
    d.dim X ≤ d.dim K / 3 := by
  let A := (2 : ℂ) • U - (14 : ℂ) • K
  let B := (-2 : ℂ) • U - (2 : ℂ) • K
  have ha : (2 : ℂ) • U - (13 : ℂ) • K = K + A := by unfold A; module
  have hb : (-2 : ℂ) • U - K = K + B := by unfold B; module
  have hm := g.dimension d
  rw [hg] at hm
  have hmk : d.dim K / 3 = d.dim M := by linarith
  rw [hmk]
  obtain ⟨hA, hB, hab, hba⟩ := f.quadratic hu hu'
  refine f.rank_bound d left right hd g.rows g.columns g.pairing P Z hp
    (fun i => (hi i).idempotent) ?_ hz k hk A B hA hB hab hba ?_ ?_ ht ht' hx he hq hxl hxr
  · intro i
    obtain ⟨V, W, hv, hw, h₁, h₂, h₃, h₄⟩ := hs i
    exact g.projection i (hi i) (hg.symm ▸ (hp i).left) (hg.symm ▸ (hp i).right)
      hv hw h₁ h₂ h₃ h₄
  · intro i j
    by_cases hj : j = k i
    · subst j
      rw [ite_eq_right (hk i), add_zero]
    have h := hc i j hj
    rw [sub_mul, sub_eq_zero, mul_assoc] at h
    rw [h]
    split
    · rw [ha, _root_.add_mul, ← mul_assoc K, f.ky]
    · rw [← mul_assoc, f.ky, add_zero]
  · intro i j
    by_cases hj : j = k i
    · subst j
      rw [ite_eq_right (hk i), add_zero]
    have h := hr i j hj
    rw [mul_sub, sub_eq_zero, ← mul_assoc] at h
    rw [h]
    split
    · rw [hb, mul_add, mul_assoc _ _ K, f.xk]
    · rw [mul_assoc, f.xk, add_zero]

end B0189.Incidence.FourCoordinates
