module

public import B0198.Arithmetic.RaySectors

@[expose] public section

namespace B0198.Arithmetic

open NumberField mixedEmbedding NumberField.Units Units.dirichletUnitTheorem
open scoped Classical nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

theorem exists_log_unit (t : unitLattice K) :
    ∃ u : (𝓞 K)ˣ, logEmbedding K (Additive.ofMul u) = t.val := by
  obtain ⟨x, _, hx⟩ := t.property
  exact ⟨x.toMul, hx⟩

noncomputable def logUnit (t : unitLattice K) := (exists_log_unit t).choose

theorem logUnit_spec (t : unitLattice K) : logEmbedding K (Additive.ofMul (logUnit t)) = t.val :=
  (exists_log_unit t).choose_spec

theorem logUnit_torsion (t : unitLattice K) (ζ : torsion K) :
    logEmbedding K (Additive.ofMul (logUnit t * ζ.val)) = t.val := by
  rw [ofMul_mul, map_add, logUnit_spec, logEmbedding_eq_zero_iff.mpr ζ.property, add_zero]

noncomputable def unitDecomposition (K : Type*) [Field K] [NumberField K] :
    torsion K × unitLattice K ≃ (𝓞 K)ˣ :=
  Equiv.ofBijective (fun z => logUnit z.2 * z.1.val) (by
    constructor
    · rintro ⟨u, t⟩ ⟨v, s⟩ e
      change logUnit t * u.val = logUnit s * v.val at e
      have he := congrArg (fun x => logEmbedding K (Additive.ofMul x)) e
      have h : t = s := Subtype.ext
        ((logUnit_torsion t u).symm.trans (he.trans (logUnit_torsion s v)))
      subst s
      exact Prod.ext (Subtype.ext (mul_left_cancel e)) rfl
    · intro u
      let t := logEmbeddingEquiv K (Additive.ofMul (QuotientGroup.mk u))
      have he : (logUnit t)⁻¹ * u ∈ torsion K := by
        rw [← logEmbedding_eq_zero_iff, ofMul_mul, ofMul_inv, map_add, map_neg, logUnit_spec]
        exact neg_add_cancel _
      exact ⟨(⟨_, he⟩, t), mul_inv_cancel_left _ _⟩)

noncomputable def rayGenerators (m J L : IntegralIdeal K) (Y : ℝ) : Set (𝓞 K) :=
  {x | ∃ I ∈ rayIdealSublevel m J Y, (I * L).val = Ideal.span {x}}

variable {m J L : IntegralIdeal K} {Y : ℝ}

theorem generator_ne_zero {x : 𝓞 K} (h : x ∈ rayGenerators m J L Y) : x ≠ 0 := by
  obtain ⟨I, _, he⟩ := h
  exact fun e => nonZeroDivisors.coe_ne_zero (I * L) (he.trans (Ideal.span_singleton_eq_bot.mpr e))

theorem exists_ray_generator (hL : ClassGroup.mk0 J * ClassGroup.mk0 L = 1)
    (I : rayIdealSublevel m J Y) : ∃ x : 𝓞 K, (I.val * L).val = Ideal.span {x} := by
  have he := (Finset.mem_filter.mp I.property).2.2.class_eq
  have hp := (ClassGroup.mk0_eq_one_iff (I.val * L).property).mp (by
    change ClassGroup.mk0 (I.val * L) = 1
    rw [map_mul, he, hL])
  exact hp.principal

theorem rayGenerator_bijective (g : rayIdealSublevel m J Y → 𝓞 K)
    (hg : ∀ I, (I.val * L).val = Ideal.span {g I}) :
    Set.BijOn (fun z : rayIdealSublevel m J Y × (𝓞 K)ˣ => g z.1 * z.2.val)
      Set.univ (rayGenerators m J L Y) := by
  have ht (I : rayIdealSublevel m J Y) (u : (𝓞 K)ˣ) :
      (I.val * L).val = Ideal.span {g I * u.val} := by
    rw [Ideal.span_singleton_mul_right_unit u.isUnit, hg]
  refine ⟨fun z _ => ⟨z.1, z.1.property, ht _ _⟩, ?_, ?_⟩
  · rintro ⟨I, u⟩ _ ⟨J, v⟩ _ h
    change g I * u.val = g J * v.val at h
    have e : I = J := by
      apply Subtype.ext
      apply mul_right_cancel (b := L)
      exact Subtype.ext ((ht I u).trans ((congrArg (fun t => Ideal.span {t}) h).trans
        (ht J v).symm))
    subst J
    have hn := generator_ne_zero (show g I ∈ rayGenerators m _ L Y from
      ⟨I, I.property, hg I⟩)
    exact Prod.ext rfl (Units.ext (mul_left_cancel₀ hn h))
  · rintro x ⟨I, hI, he⟩
    obtain ⟨u, hu⟩ := Ideal.span_singleton_eq_span_singleton.mp
      ((hg ⟨I, hI⟩).symm.trans he)
    exact ⟨(⟨I, hI⟩, u), Set.mem_univ _, hu⟩

end B0198.Arithmetic
