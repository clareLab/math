module

public import B0198.RamifiedCharacters.Algebra.FrobeniusSquare
public import B0198.RamifiedCharacters.Algebra.InvolutionContraction
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

public section

namespace B0198.RamifiedCharacters

variable {V G : Type} [AddCommGroup V] [Group G] {L : AddSubgroup V}

theorem Defect.add_sub {x y z : Coefficients V} (hx : Defect L x) (hy : Defect L y)
    (hz : Defect L z) : Defect L (x + y - z) := by
  obtain ⟨a, b, c, d, e, f, g⟩ := hx
  obtain ⟨i, j, k, l, m, n, o⟩ := hy
  obtain ⟨p, r, s, t, u, v, w⟩ := hz
  have dbl {a b : V} (ha : a + a = 0) (hb : b + b = 0) :
      a + b + (a + b) = 0 := by rw [add_add_add_comm, ha, hb, add_zero]
  exact ⟨L.sub_mem (L.add_mem a i) p, L.sub_mem (L.add_mem b j) r,
    L.sub_mem (L.add_mem c k) s, L.sub_mem (L.add_mem d l) t, double_sub (dbl e m) u,
    double_sub (dbl f n) v, double_sub (dbl g o) w⟩

theorem transported_coboundary (q : Refinement V) (hL : Isotropic q L)
    (T : G → V →+ V) (hT : ∀ g v, v ∈ L → T g v ∈ L)
    (hB : ∀ g x y, q.B (T g x) (T g y) = q.B x y)
    (X c : G → Coefficients V) (α : G → R)
    (hc : ∀ g h, c (g * h) = c g + diagonalAction (T g) (c h))
    (he : ∀ g, Defect L (X g - c g)) (g h : G) :
    transportedCochain q T (fun _ => ⟨false, false⟩) X c α g h =
      -contraction q (c g) (c (g * h) - c g) +
      pair q (X (g * h)) (X (g * h) - c (g * h)) -
      pair q (X g) (X g - c g) - pair q (X h) (X h - c h) := by
  let i : G → Bits := fun _ => ⟨false, false⟩
  have hd (a b : G) :
      Defect L (X a + translate (i a) (diagonalAction (T a) (X b)) - X (a * b)) := by
    have d := (he a).add_sub ((he b).map_diagonal (T a) (hT a)) (he (a * b))
    rw [map_sub, hc, ← add_sub_add_comm, sub_sub_sub_cancel_right] at d
    exact d
  have hl := transported_replacement q L hL T hT hB i X c (X - c) α
    (fun s => (he s).coefficients) hd he g h
  have hz : transportedCochain q T i c c α g h =
      -contraction q (c g) (c (g * h) - c g) := by
    simp [transportedCochain, i, translate, hc, cochain, correction, central, bit,
      top, pair, q.zero_left, q.zero_right]
  rw [sub_sub_cancel, hz] at hl
  simp only [Pi.sub_apply] at hl
  rw [sub_eq_iff_eq_add.mp hl]
  abel

theorem involution_primitive : Statements.InvolutionPrimitive := by
  intro V G _ _ q L hL T hT hB σ inv hs n hn π t u v X α U A B c hc he f g h
  let b := fun s => (frobeniusMultiplicity t (π s) : R)
  have hc' (s : G) : contraction q (c g) (c s) = 2 * b g * b s * contraction q v B :=
    involution_contraction q σ inv hs u v (inertiaMultiplicity (π g))
      (frobeniusMultiplicity t (π g)) (inertiaMultiplicity (π s)) (frobeniusMultiplicity t (π s))
  have hs' (s : G) : b s ^ 2 = (frobeniusMultiplicity true (π s) : R) :=
    (frobenius_square hn π t s s).1
  have eq : b g ^ 2 + b h ^ 2 - b (g * h) ^ 2 = -(2 * b g * (b (g * h) - b g)) :=
    (frobenius_square hn π t g h).2
  dsimp only [f]
  rw [transported_coboundary q hL T hT hB X c α hc he, contraction_sub_right, hc', hc',
    ← hs' g, ← hs' h, ← hs' (g * h), show b (g * h) ^ 2 =
      b g ^ 2 + b h ^ 2 + 2 * b g * (b (g * h) - b g) by
        rw [← neg_neg (2 * _ * _), ← eq]
        abel]
  ring

end B0198.RamifiedCharacters
