module

public import B0198.Arithmetic.RayFiniteness
public import B0198.Arithmetic.SectorCount

@[expose] public section

namespace B0198.Arithmetic

open NumberField InfinitePlace mixedEmbedding
open scoped Classical nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K] {m : IntegralIdeal K}

noncomputable def rayData (m : IntegralIdeal K) (x : 𝓞 K) :
    (𝓞 K ⧸ m.val) × RealSigns K :=
  (Ideal.Quotient.mk m.val x, signSet (mixedEmbedding K x.val))

omit [NumberField K] in
theorem signSet_eq_iff (x y : 𝓞 K) :
    signSet (mixedEmbedding K x.val) = signSet (mixedEmbedding K y.val) ↔
      ∀ σ : K →+* ℝ, 0 < σ x.val ↔ 0 < σ y.val := by
  constructor
  · intro h σ
    let τ := Complex.ofRealHom.comp σ
    have ht : ComplexEmbedding.IsReal τ := by
      rw [ComplexEmbedding.isReal_iff]
      ext z
      simp [τ, ComplexEmbedding.conjugate]
    let w : {v : InfinitePlace K // IsReal v} := ⟨mk τ, isReal_mk_iff.mpr ht⟩
    have he (z : K) : embedding_of_isReal w.property z = σ z := by
      apply Complex.ofReal_injective
      rw [embedding_of_isReal_apply]
      change embedding (mk τ) z = _
      rw [embedding_mk_eq_of_isReal ht]
      rfl
    have hw := Set.ext_iff.mp h w
    change embedding_of_isReal w.property x.val ≤ 0 ↔
      embedding_of_isReal w.property y.val ≤ 0 at hw
    simpa [he] using not_congr hw
  · intro h
    ext w
    change embedding_of_isReal w.property x.val ≤ 0 ↔
      embedding_of_isReal w.property y.val ≤ 0
    simpa only [not_lt] using not_congr (h (embedding_of_isReal w.property))

theorem rayData_eq_iff (m : IntegralIdeal K) (x y : 𝓞 K) :
    rayData m x = rayData m y ↔
      Ideal.Quotient.mk m.val x = Ideal.Quotient.mk m.val y ∧
      ∀ σ : K →+* ℝ, 0 < σ x.val ↔ 0 < σ y.val := by
  rw [rayData, rayData, Prod.mk.injEq, signSet_eq_iff]

theorem rayData_mul_iff {w x y : 𝓞 K} (hw : w ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0)
    (hc : IsCoprime (Ideal.span {w}) m.val) :
    rayData m (w * x) = rayData m (w * y) ↔ rayData m x = rayData m y := by
  obtain ⟨u, _, hu⟩ := exists_inverse_residue w hc
  rw [rayData_eq_iff, rayData_eq_iff, map_mul, map_mul]
  apply and_congr
  · exact ⟨fun h => by
      simpa only [← mul_assoc, hu, one_mul] using
        congrArg (Ideal.Quotient.mk m.val u * ·) h, fun h => by rw [h]⟩
  apply forall_congr'
  intro σ
  change (0 < σ (w.val * x.val) ↔ 0 < σ (w.val * y.val)) ↔ _
  rw [map_mul, map_mul]
  have hn (a : 𝓞 K) (ha : a ≠ 0) : σ a.val ≠ 0 :=
    (map_ne_zero σ).mpr (RingOfIntegers.coe_ne_zero_iff.mpr ha)
  rcases (hn w hw).lt_or_gt with h | h
  · rw [← neg_mul_neg (σ w.val) (σ x.val), ← neg_mul_neg (σ w.val) (σ y.val),
      mul_pos_iff_of_pos_left (neg_pos.mpr h), mul_pos_iff_of_pos_left (neg_pos.mpr h),
      neg_pos, neg_pos,
      ← not_le, ← not_le, not_iff_not, le_iff_lt_or_eq, le_iff_lt_or_eq,
      or_iff_left (Ne.symm (hn x hx)), or_iff_left (Ne.symm (hn y hy))]
  · rw [mul_pos_iff_of_pos_left h, mul_pos_iff_of_pos_left h]

noncomputable abbrev UnitResidue (m : IntegralIdeal K) :=
  Set.range fun u : (𝓞 K)ˣ => rayData m u.val

theorem unitResidue_finite (m : IntegralIdeal K) : Finite (UnitResidue m) := by
  have : Finite (𝓞 K ⧸ m.val) :=
    Ring.HasFiniteQuotients.finiteQuotient (nonZeroDivisors.coe_ne_zero m)
  infer_instance

noncomputable def residueUnit (u : UnitResidue m) : (𝓞 K)ˣ := u.property.choose

theorem residueUnit_spec (u : UnitResidue m) : rayData m (residueUnit u).val = u.val :=
  u.property.choose_spec

end B0198.Arithmetic
