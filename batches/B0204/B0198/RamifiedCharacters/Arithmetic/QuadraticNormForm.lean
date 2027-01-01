module

public import B0198.RamifiedCharacters.Arithmetic.QuadraticCupNorm
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.Topology.LocallyConstant.Basic

public section

namespace B0198.RamifiedCharacters

theorem quadratic_norm_form : Statements.QuadraticNormForm := by
  intro K L _ _ _ _ _ a b ha hb r z hr hz u v cu cv hu hv ur vz
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  let i := algebraMap K L
  have nr : r ≠ 0 := by
    intro e
    rw [e, zero_pow (by decide)] at hr
    exact ha ⟨0, i.injective (by rw [mul_zero, map_zero]; exact hr.symm)⟩
  have nz : z ≠ 0 := by
    intro e
    exact ((map_ne_zero i).mpr hb) (by rw [← show z ^ 2 = i b from hz, e, zero_pow (by decide)])
  have cases₂ : ∀ j : Binary, j = 0 ∨ j = 1 := by decide
  have nt : ∃ g, u g = 1 := by
    by_contra! h
    obtain ⟨x, ex⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := K) r).mpr
      (fun g => by rw [ur, (cases₂ _).resolve_right (h g), ZMod.val_zero, pow_zero, one_mul])
    exact ha ⟨x, (algebraMap K L).injective (by rw [map_mul, ex, ← sq, hr])⟩
  obtain ⟨s, hs⟩ := nt
  let H : Subgroup Gal(L/K) := ⊤
  let U (g : H) := u g.val
  let V (g : H) := v g.val
  let j (g : Gal(L/K)) : H := ⟨g, Subgroup.mem_top g⟩
  have cj : Continuous j := continuous_id.subtype_mk _
  let w := Units.mk0 z nz
  have hw (g : H) : g.val • w = (-1 : Lˣ) ^ (V g).val * w := by
    apply Units.ext
    rw [Units.val_mul, Units.val_pow_eq_pow_val]
    exact vz g.val
  have iff := quadratic_cup_norm H U V (cu.comp_continuous continuous_subtype_val)
    (cv.comp_continuous continuous_subtype_val) (fun g h => hu _ _) (fun g h => hv _ _)
    ⟨j s, hs⟩ w hw
  have pos (g : Gal(L/K)) (e : u g = 0) : g r = r := by
    rw [ur, e, ZMod.val_zero, pow_zero, one_mul]
  have neg (g : Gal(L/K)) (e : u g = 1) : g r = -r := by
    rw [ur, e, ZMod.val_one, pow_one, neg_one_mul]
  constructor
  · rintro ⟨c, cc, hc⟩
    obtain ⟨t, ht⟩ := iff.mp ⟨_, cc.comp_continuous continuous_subtype_val,
      fun g h => hc g.val h.val⟩
    let T := t.val
    let S := s T
    have act (g : Gal(L/K)) (e : u g = 0) : g T = T :=
      congrArg Units.val ((ht (j g)).1 e)
    have prod (g : Gal(L/K)) (e : u g = 1) : T * g T = i b := by
      have h := congrArg Units.val ((ht (j g)).2 e)
      rw [Units.val_pow_eq_pow_val] at h
      exact h.trans hz
    have flip (g : Gal(L/K)) (e : u g = 1) : g T = S :=
      mul_left_cancel₀ t.ne_zero ((prod g e).trans (prod s hs).symm)
    have gs (g : Gal(L/K)) : g T = T ∧ g S = S ∧ g r = r ∨
        g T = S ∧ g S = T ∧ g r = -r := by
      change g T = T ∧ (g * s) T = S ∧ g r = r ∨ g T = S ∧ (g * s) T = T ∧ g r = -r
      rcases cases₂ (u g) with e | e
      · exact .inl ⟨act g e, flip _ (by rw [hu, e, zero_add, hs]), pos g e⟩
      exact .inr ⟨flip g e, act _ (by rw [hu, e, hs]; decide), neg g e⟩
    obtain ⟨x, hx⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := K)
      ((T + S) / 2)).mpr (by
        intro g
        rw [map_div₀, map_ofNat, map_add]
        rcases gs g with ⟨e, f, _⟩ | ⟨e, f, _⟩ <;> rw [e, f]
        ring)
    obtain ⟨y, hy⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := K)
      ((T - S) / (2 * r))).mpr (by
        intro g
        rw [map_div₀, map_mul, map_ofNat, map_sub]
        rcases gs g with ⟨e, f, d⟩ | ⟨e, f, d⟩
        · rw [e, f, d]
        rw [e, f, d, mul_neg, ← neg_sub, neg_div_neg_eq])
    refine ⟨x, y, (algebraMap K L).injective ?_⟩
    rw [map_sub, map_pow, map_mul, map_pow, hx, hy, ← hr, ← show T * S = _ from prod s hs]
    field_simp
    ring
  rintro ⟨x, y, ex⟩
  let T := i x + i y * r
  have prod : T * (i x - i y * r) = z ^ 2 := by
    rw [hz, ← ex, map_sub, map_pow, map_mul, map_pow, ← hr]
    unfold T i
    ring
  let t := Units.mk0 T (left_ne_zero_of_mul (prod.symm ▸ pow_ne_zero 2 nz))
  have norm : ∀ g : H, (U g = 0 → g.val • t = t) ∧ (U g = 1 → t * (g.val • t) = w ^ 2) := by
    intro g
    constructor
    · intro e
      apply Units.ext
      change g.val (i x + i y * r) = _
      rw [map_add, map_mul, pos _ e, g.val.commutes, g.val.commutes]
      rfl
    intro e
    apply Units.ext
    rw [Units.val_pow_eq_pow_val]
    change T * g.val (i x + i y * r) = z ^ 2
    rw [map_add, map_mul, neg _ e, g.val.commutes, g.val.commutes, mul_neg, ← sub_eq_add_neg]
    exact prod
  obtain ⟨c, cc, hc⟩ := iff.mpr ⟨t, norm⟩
  exact ⟨_, cc.comp_continuous cj, fun g h => hc (j g) (j h)⟩

end B0198.RamifiedCharacters
