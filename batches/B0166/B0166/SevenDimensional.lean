module

public import B0166.Product.Power
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Tactic.ComputeDegree
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.LinearCombination

@[expose] public section

noncomputable section

namespace B0166

open Module Polynomial

variable {F : Type*} [Field F]

def sevenFormula (x y : Fin 7 → F) : Fin 7 → F :=
  ![0, 0, 0, x 1 * y 2 + x 2 * y 1,
    x 0 * y 2 + x 2 * y 0 + 2 * x 1 * y 1,
    x 0 * y 1 + x 1 * y 0 + 2 * x 2 * y 2,
    x 0 * y 3 + x 1 * y 4 + x 2 * y 5 + y 0 * x 3 + y 1 * x 4 + y 2 * x 5]

def sevenProduct : BilinearProduct F (Fin 7 → F) :=
  LinearMap.mk₂ F sevenFormula
    (fun x x' y => by funext i; fin_cases i <;> simp [sevenFormula] <;> ring)
    (fun c x y => by funext i; fin_cases i <;> simp [sevenFormula] <;> ring)
    (fun x y y' => by funext i; fin_cases i <;> simp [sevenFormula] <;> ring)
    (fun c x y => by funext i; fin_cases i <;> simp [sevenFormula] <;> ring)

theorem sevenProduct_apply (x y : Fin 7 → F) :
    sevenProduct (F := F) x y = sevenFormula x y := rfl

theorem sevenProduct_commAssoc : IsCommAssocProduct (sevenProduct (F := F)) := by
  refine ⟨fun x y z => ?_, fun x y => ?_⟩
  · funext i
    fin_cases i <;> simp [sevenProduct_apply, sevenFormula]
    ring
  · funext i
    fin_cases i <;> simp [sevenProduct_apply, sevenFormula] <;> ring

theorem sevenProduct_vanish : ProductsVanish (binaryProduct (sevenProduct (F := F))) 4 := by
  refine ⟨by norm_num, fun xs z hlen => ?_⟩
  rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, xs⟩⟩⟩⟩ <;> simp at hlen
  funext i
  fin_cases i <;> simp [binaryProduct, sevenProduct_apply, sevenFormula]

theorem cubic_vieta_contradiction (h2 : (2 : F) ≠ 0) (x y z : F) (h1 : x * y * z = 1)
    (hx : x ^ 2 - 2 * (x + y + z) * x - (x * y + x * z + y * z) = 0)
    (hy : y ^ 2 - 2 * (x + y + z) * y - (x * y + x * z + y * z) = 0)
    (hz : z ^ 2 - 2 * (x + y + z) * z - (x * y + x * z + y * z) = 0) : False := by
  have h8 : ∀ w : F, 8 * w ^ 2 = 0 → w = 0 := by
    intro w hw
    have : (2 : F) ^ 3 * w ^ 2 = 0 := by linear_combination hw
    rcases mul_eq_zero.mp this with h | h
    · exact absurd (pow_eq_zero_iff (by norm_num) |>.mp h) h2
    · exact pow_eq_zero_iff (by norm_num) |>.mp h
  have pair : ∀ a b c : F, a ^ 2 - 2 * (a + b + c) * a - (a * b + a * c + b * c) = 0 →
      b ^ 2 - 2 * (a + b + c) * b - (a * b + a * c + b * c) = 0 → a ≠ b → a + b + 2 * c = 0 := by
    intro a b c ha hb hab
    have : (a - b) * (a + b + 2 * c) = (a - b) * 0 := by linear_combination hb - ha
    exact mul_left_cancel₀ (sub_ne_zero.mpr hab) this
  by_cases hxy : x = y
  · subst hxy
    by_cases hxz : x = z
    · subst hxz
      have : x = 0 := h8 x (by linear_combination -hx)
      subst this
      simp at h1
    · have hz' := pair x z x (by linear_combination hx) (by linear_combination hz) hxz
      have : x = 0 := h8 x (by linear_combination hx + 4 * x * hz')
      subst this
      simp at h1
  · have e1 := pair x y z hx hy hxy
    by_cases hxz : x = z
    · subst hxz
      have : x = 0 := h8 x (by linear_combination hx + 4 * x * e1)
      subst this
      simp at h1
    · have e2 := pair x z y (by linear_combination hx) (by linear_combination hz) hxz
      have hyz : y = z := by linear_combination e2 - e1
      subst hyz
      have : y = 0 := h8 y (by linear_combination hy + 4 * y * e1)
      subst this
      simp at h1

theorem exists_cubic_root [IsAlgClosed F] (h2 : (2 : F) ≠ 0) (b c : F) :
    ∃ t : F, t ^ 3 - b * t ^ 2 + c * t - 1 = 0 ∧ t ^ 2 - 2 * b * t - c ≠ 0 := by
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root (X ^ 3 - C b * X ^ 2 + C c * X - 1 : F[X])
    (by rw [show (X ^ 3 - C b * X ^ 2 + C c * X - 1 : F[X]).degree = 3 by compute_degree!];
        norm_num)
  have hr' : r ^ 3 - b * r ^ 2 + c * r - 1 = 0 := by simpa using hr
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_root (X ^ 2 + C (r - b) * X + C (c + r * (r - b)) : F[X])
    (by rw [show (X ^ 2 + C (r - b) * X + C (c + r * (r - b)) : F[X]).degree = 2 by
          compute_degree!]; norm_num)
  have hs' : s ^ 2 + (r - b) * s + (c + r * (r - b)) = 0 := by simpa using hs
  set s' := b - r - s with hs'def
  have hb : b = r + s + s' := by rw [hs'def]; ring
  have hc : c = r * s + r * s' + s * s' := by rw [hs'def]; linear_combination hs'
  have h1 : r * s * s' = 1 := by rw [hs'def]; linear_combination hr' - r * hs'
  have root : ∀ t : F, (t - r) * (t - s) * (t - s') = 0 → t ^ 3 - b * t ^ 2 + c * t - 1 = 0 := by
    intro t ht
    rw [hb, hc]
    linear_combination ht + h1
  by_contra hne
  push Not at hne
  have qr := hne r (root r (by ring))
  have qs := hne s (root s (by ring))
  have qs' := hne s' (root s' (by ring))
  rw [hb, hc] at qr qs qs'
  exact cubic_vieta_contradiction h2 r s s' h1 qr qs qs'

theorem exists_normalized_triple [IsAlgClosed F] (h2 : (2 : F) ≠ 0) (b c : F) :
    ∃ x y z : F, y * z = 1 ∧ x * z + y ^ 2 = b ∧ x * y + z ^ 2 = c ∧ x + b * y + c * z ≠ 0 := by
  obtain ⟨t, ht, hq⟩ := exists_cubic_root h2 b c
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq t (n := 2) (by norm_num)
  have hy0 : y ≠ 0 := by
    rintro rfl
    apply one_ne_zero (α := F)
    linear_combination -ht - (t ^ 2 - b * t + c) * hy
  subst hy
  have hyz : y * y⁻¹ = 1 := mul_inv_cancel₀ hy0
  refine ⟨y * (b - y ^ 2), y, y⁻¹, hyz, ?_, ?_, fun h0 => hq ?_⟩
  · linear_combination (b - y ^ 2) * hyz
  · have : (y * (b - y ^ 2) * y + y⁻¹ ^ 2 - c) * y ^ 2 = 0 := by
      linear_combination (-1 : F) * ht + (y * y⁻¹ + 1) * hyz
    have := (mul_eq_zero.mp this).resolve_right (pow_ne_zero 2 hy0)
    linear_combination this
  · linear_combination (-y) * h0 + c * hyz

theorem exists_square_triple [IsAlgClosed F] (h2 : (2 : F) ≠ 0) (a b c : F) :
    ∃ x y z : F, ¬ (x = 0 ∧ y = 0 ∧ z = 0) ∧ y * z = a ∧ x * z + y ^ 2 = b ∧
      x * y + z ^ 2 = c ∧ (¬ (a = 0 ∧ b = 0 ∧ c = 0) → a * x + b * y + c * z ≠ 0) := by
  by_cases ha : a = 0
  · subst ha
    by_cases hc : c = 0
    · subst hc
      by_cases hb : b = 0
      · subst hb
        exact ⟨1, 0, 0, by simp, by ring, by ring, by ring, fun h => absurd ⟨rfl, rfl, rfl⟩ h⟩
      · obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq b (n := 2) (by norm_num)
        have hy0 : y ≠ 0 := by rintro rfl; apply hb; rw [← hy]; ring
        refine ⟨0, y, 0, by simp [hy0], by ring, by rw [← hy]; ring, by ring, fun _ => ?_⟩
        rw [← hy]
        simp [hy0]
    · obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq c (n := 2) (by norm_num)
      have hz0 : z ≠ 0 := by rintro rfl; apply hc; rw [← hz]; ring
      refine ⟨b / z, 0, z, by simp [hz0], by ring, by rw [div_mul_cancel₀ b hz0]; ring,
        by rw [← hz]; ring, fun _ => ?_⟩
      simp [hc, hz0]
  · obtain ⟨l, hl⟩ := IsAlgClosed.exists_pow_nat_eq a (n := 2) (by norm_num)
    have hl0 : l ≠ 0 := by rintro rfl; apply ha; rw [← hl]; ring
    obtain ⟨x, y, z, hyz, h1, h2', h3⟩ := exists_normalized_triple h2 (b / a) (c / a)
    have hy0 : y ≠ 0 := by rintro rfl; simp at hyz
    have hab : a * (b / a) = b := mul_div_cancel₀ b ha
    have hac : a * (c / a) = c := mul_div_cancel₀ c ha
    refine ⟨l * x, l * y, l * z, fun h => mul_ne_zero hl0 hy0 h.2.1, ?_, ?_, ?_,
      fun _ => ?_⟩
    · linear_combination l ^ 2 * hyz + hl
    · linear_combination l ^ 2 * h1 + (b / a) * hl + hab
    · linear_combination l ^ 2 * h2' + (c / a) * hl + hac
    · have : a * (l * x) + b * (l * y) + c * (l * z) = (l * a) * (x + b / a * y + c / a * z) := by
        linear_combination (-(l * y)) * hab - (l * z) * hac
      rw [this]
      exact mul_ne_zero (mul_ne_zero hl0 ha) h3

theorem exists_linear_solution (x y z d : F) (h : ¬ (x = 0 ∧ y = 0 ∧ z = 0)) :
    ∃ a b c : F, x * a + y * b + z * c = d := by
  by_cases hx : x = 0
  · by_cases hy : y = 0
    · have hz : z ≠ 0 := fun hz => h ⟨hx, hy, hz⟩
      exact ⟨0, 0, d / z, by rw [hx, hy, mul_div_cancel₀ d hz]; ring⟩
    · exact ⟨0, d / y, 0, by rw [hx, mul_div_cancel₀ d hy]; ring⟩
  · exact ⟨d / x, 0, 0, by rw [mul_div_cancel₀ d hx]; ring⟩

def embedFour : (Fin 4 → F) →ₗ[F] (Fin 7 → F) where
  toFun a := ![0, 0, 0, a 0, a 1, a 2, a 3]
  map_add' a b := by funext i; fin_cases i <;> simp
  map_smul' c a := by funext i; fin_cases i <;> simp

def embedThree : (Fin 3 → F) →ₗ[F] (Fin 7 → F) where
  toFun a := ![0, 0, 0, a 0, a 1, a 2, 0]
  map_add' a b := by funext i; fin_cases i <;> simp
  map_smul' c a := by funext i; fin_cases i <;> simp

theorem embedFour_injective : Function.Injective (embedFour (F := F)) := by
  intro a b h
  funext j
  fin_cases j
  · exact congrFun h 3
  · exact congrFun h 4
  · exact congrFun h 5
  · exact congrFun h 6

theorem embedThree_injective : Function.Injective (embedThree (F := F)) := by
  intro a b h
  funext j
  fin_cases j
  · exact congrFun h 3
  · exact congrFun h 4
  · exact congrFun h 5

theorem mem_range_embedFour (x : Fin 7 → F) :
    x ∈ LinearMap.range (embedFour (F := F)) ↔ x 0 = 0 ∧ x 1 = 0 ∧ x 2 = 0 := by
  constructor
  · rintro ⟨a, rfl⟩
    simp [embedFour]
  · rintro ⟨h0, h1, h2⟩
    refine ⟨![x 3, x 4, x 5, x 6], ?_⟩
    funext i
    fin_cases i <;> simp [embedFour, h0, h1, h2]

theorem mem_range_embedThree (x : Fin 7 → F) :
    x ∈ LinearMap.range (embedThree (F := F)) ↔
      x ∈ LinearMap.range (embedFour (F := F)) ∧ x 6 = 0 := by
  rw [mem_range_embedFour]
  constructor
  · rintro ⟨a, rfl⟩
    simp [embedThree]
  · rintro ⟨⟨h0, h1, h2⟩, h6⟩
    refine ⟨![x 3, x 4, x 5], ?_⟩
    funext i
    fin_cases i <;> simp [embedThree, h0, h1, h2, h6]

theorem power_three_eq (μ : BilinearProduct F (Fin 7 → F)) (r : Fin 7 → F) :
    power μ 3 r = μ r (μ r r) := rfl

theorem sevenDimensionalAlgebra :
    ∀ (F : Type) [Field F] [IsAlgClosed F], (2 : F) ≠ 0 →
      ∃ (μ : BilinearProduct F (Fin 7 → F)) (W U : Submodule F (Fin 7 → F)),
        (∀ x y : Fin 7 → F, μ x y =
          ![0, 0, 0, x 1 * y 2 + x 2 * y 1,
            x 0 * y 2 + x 2 * y 0 + 2 * x 1 * y 1,
            x 0 * y 1 + x 1 * y 0 + 2 * x 2 * y 2,
            x 0 * y 3 + x 1 * y 4 + x 2 * y 5 + y 0 * x 3 + y 1 * x 4 + y 2 * x 5]) ∧
        IsCommAssocProduct μ ∧ ProductsVanish (binaryProduct μ) 4 ∧
        (∀ x : Fin 7 → F, x ∈ W ↔ x 0 = 0 ∧ x 1 = 0 ∧ x 2 = 0) ∧
        (∀ x : Fin 7 → F, x ∈ U ↔ x ∈ W ∧ x 6 = 0) ∧
        finrank F W = 4 ∧ finrank F U = 3 ∧
        ConsistsOfPowers μ 2 W ∧ HasRootsWithNonzeroPower μ 2 3 U ∧
        finrank F (Fin 7 → F) < 2 * finrank F W ∧ finrank F (Fin 7 → F) < 3 * finrank F U := by
  intro F _ _ h2
  refine ⟨sevenProduct, LinearMap.range embedFour, LinearMap.range embedThree, fun x y => rfl,
    sevenProduct_commAssoc, sevenProduct_vanish, mem_range_embedFour, mem_range_embedThree, ?_,
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [LinearMap.finrank_range_of_inj embedFour_injective, Module.finrank_fin_fun]
  · rw [LinearMap.finrank_range_of_inj embedThree_injective, Module.finrank_fin_fun]
  · intro w hw
    obtain ⟨h0, h1, h2'⟩ := (mem_range_embedFour w).mp hw
    obtain ⟨x, y, z, hne, e3, e4, e5, -⟩ := exists_square_triple h2 (w 3 / 2) (w 4 / 2) (w 5 / 2)
    obtain ⟨a, b, c, e6⟩ := exists_linear_solution x y z (w 6 / 2) hne
    have k : ∀ t : F, 2 * (t / 2) = t := fun t => mul_div_cancel₀ t h2
    refine ⟨![x, y, z, a, b, c, 0], ?_⟩
    rw [power_two]
    funext i
    fin_cases i
    · simp [sevenProduct_apply, sevenFormula, h0]
    · simp [sevenProduct_apply, sevenFormula, h1]
    · simp [sevenProduct_apply, sevenFormula, h2']
    · simp [sevenProduct_apply, sevenFormula]
      linear_combination 2 * e3 + k (w 3)
    · simp [sevenProduct_apply, sevenFormula]
      linear_combination 2 * e4 + k (w 4)
    · simp [sevenProduct_apply, sevenFormula]
      linear_combination 2 * e5 + k (w 5)
    · simp [sevenProduct_apply, sevenFormula]
      linear_combination 2 * e6 + k (w 6)
  · intro w hw hw0
    obtain ⟨hw4, h6⟩ := (mem_range_embedThree w).mp hw
    obtain ⟨h0, h1, h2'⟩ := (mem_range_embedFour w).mp hw4
    have k : ∀ t : F, 2 * (t / 2) = t := fun t => mul_div_cancel₀ t h2
    have hne3 : ¬ (w 3 / 2 = 0 ∧ w 4 / 2 = 0 ∧ w 5 / 2 = 0) := by
      rintro ⟨a3, a4, a5⟩
      apply hw0
      funext i
      fin_cases i <;> simp_all [div_eq_zero_iff]
    obtain ⟨x, y, z, -, e3, e4, e5, hc⟩ := exists_square_triple h2 (w 3 / 2) (w 4 / 2) (w 5 / 2)
    have hc' := hc hne3
    refine ⟨![x, y, z, 0, 0, 0, 0], ?_, ?_⟩
    · rw [power_two]
      funext i
      fin_cases i
      · simp [sevenProduct_apply, sevenFormula, h0]
      · simp [sevenProduct_apply, sevenFormula, h1]
      · simp [sevenProduct_apply, sevenFormula, h2']
      · simp [sevenProduct_apply, sevenFormula]
        linear_combination 2 * e3 + k (w 3)
      · simp [sevenProduct_apply, sevenFormula]
        linear_combination 2 * e4 + k (w 4)
      · simp [sevenProduct_apply, sevenFormula]
        linear_combination 2 * e5 + k (w 5)
      · simp [sevenProduct_apply, sevenFormula, h6]
    · rw [power_three_eq]
      intro h3
      have h36 := congrFun h3 6
      simp [sevenProduct_apply, sevenFormula] at h36
      apply hc'
      have : (2 : F) * (w 3 / 2 * x + w 4 / 2 * y + w 5 / 2 * z) = 0 := by
        linear_combination h36 - 2 * x * e3 - 2 * y * e4 - 2 * z * e5
      exact (mul_eq_zero.mp this).resolve_left h2
  · rw [Module.finrank_fin_fun, LinearMap.finrank_range_of_inj embedFour_injective,
      Module.finrank_fin_fun]
    norm_num
  · rw [Module.finrank_fin_fun, LinearMap.finrank_range_of_inj embedThree_injective,
      Module.finrank_fin_fun]
    norm_num

end B0166
