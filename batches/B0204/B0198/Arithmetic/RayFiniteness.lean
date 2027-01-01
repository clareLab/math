module

public import B0198.Arithmetic.RayEquivalence
public import Mathlib.NumberTheory.NumberField.ClassNumber
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings

public section

namespace B0198.Arithmetic

open NumberField
open scoped Classical nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K] {m : IntegralIdeal K}

theorem exists_inverse_residue (x : 𝓞 K) (h : IsCoprime (Ideal.span {x}) m.val) :
    ∃ u : 𝓞 K, u ≠ 0 ∧ Ideal.Quotient.mk m.val u * Ideal.Quotient.mk m.val x = 1 := by
  obtain ⟨a, ha, b, hb, he⟩ := Ideal.isCoprime_iff_exists.mp h
  obtain ⟨u, rfl⟩ := Ideal.mem_span_singleton'.mp ha
  have hh := congrArg (Ideal.Quotient.mk m.val) he
  rw [map_add, map_mul, Ideal.Quotient.eq_zero_iff_mem.mpr hb, add_zero, map_one] at hh
  by_cases hu : u = 0
  · rw [hu, map_zero, zero_mul] at hh
    exact ⟨1, one_ne_zero, by rw [map_one, ← hh, zero_mul]⟩
  exact ⟨u, hu, hh⟩

theorem rayEquivalent_of_residue {I J : IntegralIdeal K}
    {x y : 𝓞 K} (hx : x ≠ 0) (hy : y ≠ 0) (hi : I.val = Ideal.span {x})
    (hj : J.val = Ideal.span {y}) (hm : IsCoprime I.val m.val)
    (he : Ideal.Quotient.mk m.val x = Ideal.Quotient.mk m.val y)
    (hs : ∀ σ : K →+* ℝ, 0 < σ x.val ↔ 0 < σ y.val) :
    rayEquivalent m I J := by
  rw [hi] at hm
  obtain ⟨u, hu, h⟩ := exists_inverse_residue x hm
  let z := u ^ 2 * x
  have hz : z ≠ 0 := mul_ne_zero (pow_ne_zero _ hu) hx
  have hf (w : 𝓞 K) (hw : Ideal.Quotient.mk m.val w = Ideal.Quotient.mk m.val x) :
      z * w - 1 ∈ m.val := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, hw, map_one]
    unfold z
    rw [map_mul, map_pow, sub_eq_zero, mul_assoc, ← sq, ← mul_pow, h, one_pow]
  refine ⟨z * y, z * x, mul_ne_zero hz hy, mul_ne_zero hz hx, hf _ he.symm, hf _ rfl, ?_, ?_⟩
  · intro σ
    let i := σ.comp (algebraMap (𝓞 K) K)
    have hne (w : 𝓞 K) (hw : w ≠ 0) : i w ≠ 0 :=
      (map_ne_zero σ).mpr (by simpa using hw)
    change 0 < i (u ^ 2 * x * y) ∧ 0 < i (u ^ 2 * x * x)
    have hs' : 0 < i x ↔ 0 < i y := hs σ
    have hu' := sq_pos_of_ne_zero (hne u hu)
    have hx' := hne x hx
    have hy' := hne y hy
    simp only [map_mul, map_pow, mul_assoc]
    refine ⟨mul_pos hu' ?_, mul_pos hu' (mul_self_pos.mpr hx')⟩
    rcases hx'.lt_or_gt with hl | hl
    · exact mul_pos_of_neg_of_neg hl (lt_of_le_of_ne (not_lt.mp (mt hs'.mpr hl.not_gt)) hy')
    · exact mul_pos hl (hs'.mp hl)
  · rw [hi, hj, Ideal.span_singleton_mul_span_singleton,
      Ideal.span_singleton_mul_span_singleton, mul_right_comm z]

theorem exists_inverse_class {I : IntegralIdeal K} (hi : IsCoprime I.val m.val) :
    ∃ L : IntegralIdeal K, IsCoprime L.val m.val ∧ ClassGroup.mk0 I * ClassGroup.mk0 L = 1 := by
  let n := orderOf (ClassGroup.mk0 I)
  have hn : 0 < n := orderOf_pos _
  refine ⟨I ^ (n - 1), ?_, ?_⟩
  · have he (k : ℕ) : (I ^ k).val = I.val ^ k := map_pow (nonZeroDivisors _).subtype I k
    rw [he]
    exact hi.pow_left
  · rw [map_pow, ← pow_succ', Nat.sub_add_cancel hn, pow_orderOf_eq_one]

theorem finite_rayClass (m : IntegralIdeal K) : Finite (RayClass m) := by
  let f (c : RayClass m) := ClassGroup.mk0 (representative c)
  apply Set.finite_univ_iff.mp
  apply Set.Finite.of_finite_fibers f (Set.toFinite _)
  rintro _ ⟨c, _, rfl⟩
  obtain ⟨L, hl, he⟩ := exists_inverse_class (representative_coprime c)
  let t := Set.univ ∩ f ⁻¹' {f c}
  have hg (d : t) : ∃ x : 𝓞 K, x ≠ 0 ∧ (representative d.val * L).val = Ideal.span {x} := by
    let I := representative d.val * L
    have hd : ClassGroup.mk0 (representative d.val) = ClassGroup.mk0 (representative c) :=
      d.property.2
    have hi : I.val.IsPrincipal := by
      apply (ClassGroup.mk0_eq_one_iff I.property).mp
      change ClassGroup.mk0 (representative d.val * L) = 1
      rw [map_mul, hd, he]
    obtain ⟨x, hx⟩ := hi.principal
    change I.val = Ideal.span {x} at hx
    exact ⟨x, fun h => nonZeroDivisors.coe_ne_zero I
      (hx.trans (Ideal.span_singleton_eq_bot.mpr h)), hx⟩
  choose x hn hx using hg
  let g (d : t) := (Ideal.Quotient.mk m.val (x d), fun σ : K →+* ℝ => 0 < σ (x d).val)
  have : Finite (𝓞 K ⧸ m.val) :=
    Ring.HasFiniteQuotients.finiteQuotient (nonZeroDivisors.coe_ne_zero m)
  apply Set.finite_coe_iff.mp
  apply Finite.of_injective g
  intro d e h
  apply Subtype.ext
  apply (representative_eq _ _).mp
  apply (rayEquivalent.mul_cancel L).mp
  refine rayEquivalent_of_residue (hn d) (hn e) (hx d) (hx e)
    ((representative_coprime d.val).mul_left hl) (congrArg Prod.fst h) ?_
  exact fun σ => Iff.of_eq (congrFun (congrArg Prod.snd h) σ)

end B0198.Arithmetic
