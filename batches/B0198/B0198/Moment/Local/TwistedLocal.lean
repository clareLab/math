module

public import B0198.Moment.Local.ConstantInterpolant
public import B0198.RamifiedCharacters.Algebra.TransportedReplacement
public import B0198.RamifiedCharacters.Algebra.SimilitudeCoboundary
public import B0198.RamifiedCharacters.Algebra.LocalCocycle
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination

public section

namespace B0198.Moment.Local

open B0198.RamifiedCharacters

variable {W : Type} [AddCommGroup W] (q : Refinement W)

theorem refinement_similitude (T : W →+ W) (u : R) (hQ : ∀ v, q.Q (T v) = u * q.Q v)
    (a b : W) : q.B (T a) (T b) = u * q.B a b := by
  have e := q.polar (T a) (T b)
  rw [← map_add, hQ, hQ, hQ, q.polar] at e
  linear_combination -e

theorem pair_similitude (T : W →+ W) (u : R) (hQ : ∀ v, q.Q (T v) = u * q.Q v)
    (x y : Coefficients W) :
    pair q (diagonalAction T x) (diagonalAction T y) = u * pair q x y := by
  rw [pair, pair, mul_add]
  exact congrArg₂ (· + ·) (refinement_similitude q T u hQ _ _)
    (refinement_similitude q T u hQ _ _)

theorem top_similitude (T : W →+ W) (u : R) (hQ : ∀ v, q.Q (T v) = u * q.Q v)
    (x y : Coefficients W) :
    top q (diagonalAction T x) (diagonalAction T y) = u * top q x y := by
  obtain ⟨x₁, x₂, x₃, x₄⟩ := x
  obtain ⟨y₁, y₂, y₃, y₄⟩ := y
  change top q (T x₁, T x₂, T x₃, T x₄) (T y₁, T y₂, T y₃, T y₄) = _
  simp only [top, pair, ← map_add, refinement_similitude q T u hQ]
  ring

theorem twisted_local_replacement : TwistedLocalReplacement := by
  intro G W _ _ q L hL i T u _ hQ hT X c E α hx hd he g h
  let f := diagonalAction (T g)
  let y := translate (i g) (f (X h))
  let p := X g + y - X (g * h)
  have hh := (he h).map_diagonal (T g) (hT g)
  have ht := (hh.translate_mem (i g)).coefficients
  have hl := change_of_lifts q L hL (i g) (i h) (X g) (f (X h))
    p (E g) (f (E h)) (E (g * h)) (α g) (hd g h) (he g) hh (he _)
  have hm : X g + y - p = X (g * h) := sub_sub_cancel _ _
  have hn : p - E g - translate (i g) (f (E h)) + E (g * h) =
      X g - E g + translate (i g) (f (X h - E h)) - (X (g * h) - E (g * h)) := by
    rw [map_sub, translate_sub]
    unfold p y
    abel
  have hp : pair q (f (X h)) (f (E h)) = u g * pair q (X h) (E h) :=
    pair_similitude q (T g) (u g) (hQ g) _ _
  dsimp only [p, y, f] at hm hn hl hp
  rw [hm, hn, hp, map_sub, translate_sub] at hl
  dsimp only [transportedCochain, Pi.sub_apply]
  rw [map_sub, translate_sub, sub_right_comm (X g) (E g), top_sub_left q _ (E g),
    top_sub_right, top_sub_right, top_orthogonal q hL (hx g) ht,
    top_orthogonal q hL (he g).coefficients ht]
  linear_combination -hl

theorem twisted_constant_local_entry : TwistedConstantLocalEntry := by
  intro G W _ _ _ q L hL i T u hi hu hQ hT X c α hX hc crossed shape hE hD
  refine ⟨fun g => -pair q (X g) (X g - c g), hX.comp₂ hc fun x y => -pair q x (x - y),
    fun g h => ?_⟩
  have key := twisted_local_replacement q L hL i T u hu hQ hT X c (X - c) α
    (fun g => (hE g).coefficients) hD (fun g => hE g) g h
  have e : X - (X - c) = c := by
    funext g
    simp
  have zero : transportedCochain q T i c c α g h = 0 := by
    have hd : c g + translate (i g) (diagonalAction (T g) (c h)) - c (g * h) = 0 := by
      rw [crossed]
      exact sub_self _
    have act : diagonalAction (T g) (c h) = (T g (c h).1, 0, 0, 0) := by
      conv_lhs => rw [shape h]
      rw [show diagonalAction (T g) ((c h).1, 0, 0, 0) =
        (T g (c h).1, T g 0, T g 0, T g 0) from rfl, map_zero]
    unfold transportedCochain
    dsimp only
    rw [hd, sub_self, top_zero_left, act, hi g, hi h, shape g, zero_sub, neg_eq_zero]
    exact cochain_constant q (c g).1 (T g (c h).1) (α g)
  rw [e, zero, sub_zero] at key
  rw [key]
  simp only [Pi.sub_apply]
  ring

theorem twisted_cup_differential {G : Type} [Group G] (L : AddSubgroup W) (hL : Isotropic q L)
    (i : G → Bits) (T : G → W →+ W) (u : G → R) (hi : ∀ g h, i (g * h) = compose (i g) (i h))
    (hTm : ∀ g h v, T (g * h) v = T g (T h v)) (hQ : ∀ g v, q.Q (T g v) = u g * q.Q v)
    (hT : ∀ g v, v ∈ L → T g v ∈ L) (X c : G → Coefficients W)
    (hc : ∀ g h, c (g * h) = c g + translate (i g) (diagonalAction (T g) (c h)))
    (hx : ∀ g, coefficientsIn L (X g - c g))
    (hd : ∀ g h, Defect L (X g + translate (i g) (diagonalAction (T g) (X h)) - X (g * h)))
    (g h k : G) :
    u g * top q (X h - c h) (translate (i h) (diagonalAction (T h) (X k))) -
      top q (X (g * h) - c (g * h))
        (translate (i (g * h)) (diagonalAction (T (g * h)) (X k))) +
      top q (X g - c g) (translate (i g) (diagonalAction (T g) (X (h * k)))) -
      top q (X g - c g) (translate (i g) (diagonalAction (T g) (X h))) =
    top q (X g + translate (i g) (diagonalAction (T g) (X h)) - X (g * h))
      (translate (i (g * h)) (diagonalAction (T (g * h)) (X k))) := by
  have mulD (a b : G) (v : Coefficients W) :
      diagonalAction (T (a * b)) v = diagonalAction (T a) (diagonalAction (T b) v) :=
    Prod.ext (hTm a b _) (Prod.ext (hTm a b _) (Prod.ext (hTm a b _) (hTm a b _)))
  have comp : translate (i g) (diagonalAction (T g) (translate (i h)
      (diagonalAction (T h) (X k)))) =
      translate (i (g * h)) (diagonalAction (T (g * h)) (X k)) := by
    rw [diagonal_translate, ← translate_compose, ← hi, ← mulD]
  have he₀ := top_orthogonal q hL (hx g)
    (((hd h k).map_diagonal (T g) (hT g)).translate_mem (i g)).coefficients
  rw [map_sub, map_add, translate_sub, translate_add, comp] at he₀
  have hf : u g * top q (X h - c h) (translate (i h) (diagonalAction (T h) (X k))) =
      top q (translate (i g) (diagonalAction (T g) (X h)) -
        translate (i g) (diagonalAction (T g) (c h)))
        (translate (i (g * h)) (diagonalAction (T (g * h)) (X k))) := by
    rw [← comp, ← translate_sub, ← map_sub, top_translate,
      top_similitude q (T g) (u g) (hQ g)]
  rw [hf, hc g h]
  set t := translate (i (g * h)) (diagonalAction (T (g * h)) (X k))
  set z := translate (i g) (diagonalAction (T g) (X h))
  set w := translate (i g) (diagonalAction (T g) (c h))
  set s := translate (i g) (diagonalAction (T g) (X (h * k)))
  simp only [top_sub_left, top_add_left, top_sub_right, top_add_right] at he₀ ⊢
  linear_combination -he₀

theorem twisted_local_cocycle : TwistedLocalCocycle := by
  intro G W _ _ q L hL i T u hi hTm hu hQ hT X c α hc hx hd ha J g h k
  have h₁ := twisted_cup_differential q L hL i T u hi hTm hQ hT X c hc hx hd g h k
  have h₂ := similitude_coboundary q L hL i T u hi hTm hu hQ X α hd
    (fun a b e => (hd b e).map_diagonal (T a) (hT a)) ha g h k
  dsimp only at h₂
  dsimp only [J, transportedCochain]
  linear_combination h₁ - h₂

theorem unit_class_of_coboundary : UnitClassOfCoboundary := by
  intro F L _ _ _ _ _ H ζ hζ u hu z b hb hz
  have h4 : ζ ^ 4 = 1 := Units.ext (by rw [Units.val_pow_eq_pow_val, hζ.pow_eq_one, Units.val_one])
  have add (x y : R) : ζ ^ (x + y).val = ζ ^ x.val * ζ ^ y.val := by
    rw [ZMod.val_add, ← pow_eq_pow_mod _ h4, pow_add]
  have mul (x y : R) : ζ ^ (x * y).val = (ζ ^ x.val) ^ y.val := by
    rw [ZMod.val_mul, ← pow_eq_pow_mod _ h4, pow_mul]
  refine ⟨fun g => ζ ^ (b g).val, hb.comp fun r : R => ζ ^ r.val, fun g h => ?_⟩
  rw [smul_pow', hu g, ← mul, eq_div_iff_mul_eq', ← add, ← add, hz g h, sub_add_cancel]

end B0198.Moment.Local
