module

public import B0198.RamifiedCharacters.Arithmetic.QuadraticGenerator
public import B0198.Arithmetic.Valuations
import Mathlib.Topology.LocallyConstant.Basic

public section

namespace B0198.RamifiedCharacters

open B0198.Arithmetic Polynomial

variable {K L : Type} [Field K] [Field L] [Algebra K L]

theorem root_sign {x : L} {a : K} (hx : x ^ 2 = algebraMap K L a) (g : Gal(L/K)) :
    g x = x ∨ g x = -x := by
  apply sq_eq_sq_iff_eq_or_eq_neg.mp
  rw [← map_pow, hx, g.commutes]

theorem fixed_square_root [Normal K L] (h2 : (2 : K) ≠ 0) {x : L} {a : K}
    (na : a ≠ 0) (hx : x ^ 2 = algebraMap K L a) (h : ∀ g : Gal(L/K), g x = x) :
    ∃ b : K, algebraMap K L b = x := by
  have hs : x ∈ separableClosure K L := by
    apply mem_separableClosure_iff.mpr
    apply (separable_X_pow_sub_C (n := 2) a (by simpa using h2) na).of_dvd
    apply minpoly.dvd
    simp [hx]
  let M := separableClosure K L
  have hf (g : Gal(M/K)) : g ⟨x, hs⟩ = ⟨x, hs⟩ := by
    obtain ⟨σ, rfl⟩ := AlgEquiv.restrictNormalHom_surjective L g
    apply Subtype.ext
    rw [AlgEquiv.restrictNormalHom_apply]
    exact h σ
  obtain ⟨b, hb⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr hf
  exact ⟨b, congrArg Subtype.val hb⟩

theorem equal_square_class [Normal K L] (h2 : (2 : K) ≠ 0) {a b : Kˣ} {x y : L}
    (hx : x ^ 2 = algebraMap K L a.val) (hy : y ^ 2 = algebraMap K L b.val)
    (h : ∀ g : Gal(L/K), g x = x ↔ g y = y) :
    (QuotientGroup.mk a : SquareClass K) = QuotientGroup.mk b := by
  have hf (g : Gal(L/K)) : g (y / x) = y / x := by
    rw [map_div₀]
    by_cases e : g x = x
    · rw [(h g).mp e, e]
    rw [(root_sign hx g).resolve_left e, (root_sign hy g).resolve_left (mt (h g).mpr e),
      neg_div_neg_eq]
  have hs : (y / x) ^ 2 = algebraMap K L (b.val / a.val) := by
    rw [div_pow, hx, hy, map_div₀]
  obtain ⟨c, hc⟩ := fixed_square_root h2 (div_ne_zero b.ne_zero a.ne_zero) hs hf
  have e : c ^ 2 = b.val / a.val := (algebraMap K L).injective (by rw [map_pow, hc, hs])
  have nc : c ≠ 0 := by
    intro h0
    exact div_ne_zero b.ne_zero a.ne_zero (by rw [← e, h0, zero_pow (by decide)])
  refine (squareClass_eq _ _).mpr ⟨Units.mk0 c nc, Units.ext ?_⟩
  rw [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_mk0, e, mul_div_cancel₀ _ a.ne_zero]

theorem square_class_stabilizer {a b : Kˣ} {x : L}
    (hx : x ^ 2 = algebraMap K L a.val)
    (e : (QuotientGroup.mk a : SquareClass K) = QuotientGroup.mk b) :
    ∃ y : L, y ^ 2 = algebraMap K L b.val ∧ ∀ g : Gal(L/K), g y = y ↔ g x = x := by
  obtain ⟨c, rfl⟩ := (squareClass_eq _ _).mp e
  refine ⟨x * algebraMap K L c.val, ?_, ?_⟩
  · rw [mul_pow, hx, Units.val_mul, Units.val_pow_eq_pow_val, map_mul, map_pow]
  intro g
  have nc : algebraMap K L c.val ≠ 0 := (_root_.map_ne_zero (algebraMap K L)).mpr c.ne_zero
  rw [map_mul, g.commutes, mul_left_inj' nc]

set_option linter.concreteInstances false in
theorem character_of_root [IsAlgClosure K L] (a : Kˣ) :
    ∀ [TopologicalSpace Binary], ∃ χ : QuadraticCharacter K L, ∃ z : L,
      z ^ 2 = algebraMap K L a.val ∧ ∀ g : Gal(L/K), g z = z ↔ χ.val g = 0 := by
  classical
  intro _
  have : IsAlgClosed L := IsAlgClosure.isAlgClosed K
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K L a.val) zero_lt_two
  let f (g : Gal(L/K)) : Binary := if g z = z then 0 else 1
  let H := MulAction.stabilizer Gal(L/K) z
  have op : IsOpen (H : Set Gal(L/K)) := stabilizer_isOpen_of_isIntegral z
  have con : Continuous f := by
    apply IsLocallyConstant.continuous
    rw [IsLocallyConstant.iff_exists_open]
    intro g
    by_cases e : g z = z
    · exact ⟨H, op, e, fun h (he : h z = z) => by simp [f, he, e]⟩
    exact ⟨(H : Set Gal(L/K))ᶜ, (H.isClosed_of_isOpen op).isOpen_compl, e,
      fun h (he : h z ≠ z) => by simp [f, he, e]⟩
  have add (g h : Gal(L/K)) : f (g * h) = f g + f h := by
    unfold f
    rw [AlgEquiv.mul_apply]
    by_cases eh : h z = z
    · simp [eh]
    by_cases eg : g z = z
    · have ne : -z ≠ z := by rwa [← (root_sign hz h).resolve_left eh]
      simp [(root_sign hz h).resolve_left eh, eg, ne]
    rw [(root_sign hz h).resolve_left eh, map_neg, (root_sign hz g).resolve_left eg,
      neg_neg, ite_eq_left rfl]
    have ne : -z ≠ z := by rwa [← (root_sign hz h).resolve_left eh]
    rw [ite_eq_right ne]
    decide
  exact ⟨⟨f, con, add, by simp⟩, z, hz, fun g => by simp [f]⟩

theorem quadratic_kummer : Statements.QuadraticKummer := by
  classical
  intro K L _ _ _ _ _ _ h2
  choose a z hz he using fun χ : QuadraticCharacter K L => quadratic_generator h2 χ
  let f (χ : QuadraticCharacter K L) : SquareClass K := QuotientGroup.mk (a χ)
  have spec (χ : QuadraticCharacter K L) (b : Kˣ) :
      f χ = QuotientGroup.mk b ↔ ∃ x : L, x ^ 2 = algebraMap K L b.val ∧
        ∀ g : Gal(L/K), g x = x ↔ χ.val g = 0 := by
    constructor
    · intro h
      obtain ⟨x, hx, e⟩ := square_class_stabilizer (hz χ) h
      exact ⟨x, hx, fun g => (e g).trans (he χ g)⟩
    rintro ⟨x, hx, e⟩
    exact equal_square_class h2 (hz χ) hx fun g => (he χ g).trans (e g).symm
  have inj : Function.Injective f := by
    intro χ ψ h
    obtain ⟨x, hx, e⟩ := (spec χ (a ψ)).mp h
    apply Subtype.ext
    funext g
    rw [binary_eq, ← e, ← he]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hx.trans (hz ψ).symm) with eq | eq
    · rw [eq]
    · rw [eq, map_neg, neg_inj]
  have sur : Function.Surjective f := by
    intro t
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective t
    obtain ⟨χ, h⟩ := character_of_root (L := L) b
    exact ⟨χ, (spec χ b).mpr h⟩
  exact ⟨Equiv.ofBijective f ⟨inj, sur⟩, spec⟩

end B0198.RamifiedCharacters
