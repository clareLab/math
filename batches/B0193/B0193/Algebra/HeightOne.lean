module

public import B0193.Statements.Main
public import B0193.Algebra.PrincipalQuotient
public import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors

public section

namespace B0193

open Ideal

variable (p : ℕ) [Fact p.Prime]

local instance (d : ℕ) : IsDomain (Series p d) := NoZeroDivisors.to_isDomain _

theorem exists_series_projection (d : ℕ) :
    ∃ (f : Series p (d + 1) →+* Series p d) (t : Series p (d + 1)),
      Function.Surjective f ∧ t ≠ 0 ∧ (∀ r, f r = 0 ↔ t ∣ r) ∧ t ∈ Ring.jacobson _ := by
  let e := MvPowerSeries.finSuccEquiv (PadicInt p) d
  let f := PowerSeries.constantCoeff.comp e.toRingHom
  refine ⟨f, MvPowerSeries.X 0, PowerSeries.constantCoeff_surj.comp e.surjective,
    ?_, ?_, ?_⟩
  · intro h
    have := congrArg e h
    rw [map_zero, MvPowerSeries.finSuccEquiv_X_zero] at this
    exact PowerSeries.X_ne_zero this
  · intro r
    change PowerSeries.constantCoeff (e r) = 0 ↔ _
    rw [← PowerSeries.X_dvd_iff, ← MvPowerSeries.finSuccEquiv_X_zero]
    constructor
    · rintro ⟨x, hx⟩
      obtain ⟨y, rfl⟩ := e.surjective x
      exact ⟨y, e.injective (by rw [map_mul, hx])⟩
    · exact map_dvd e
  · rw [IsLocalRing.ringJacobson_eq_maximalIdeal, IsLocalRing.mem_maximalIdeal]
    change ¬ IsUnit _
    rw [MvPowerSeries.isUnit_iff_constantCoeff, MvPowerSeries.constantCoeff_X]
    exact not_isUnit_zero

theorem series_dimension_lower (d : ℕ) :
    (d : WithBot ENat) + 1 ≤ ringKrullDim (Series p d) := by
  induction d with
  | zero =>
    rw [Nat.cast_zero, zero_add,
      ringKrullDim_eq_of_ringEquiv (MvPowerSeries.isEmptyEquiv (Fin 0) (PadicInt p)).toRingEquiv]
    have h : (p : PadicInt p) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
    have hn : span {(p : PadicInt p)} ≠ ⊤ := by
      rw [Ne, span_singleton_eq_top]
      exact PadicInt.p_nonunit
    exact (WithBot.coe_le_coe.mpr (one_le_height_span_singleton_of_mem_nonZeroDivisors
      (mem_nonZeroDivisors_of_ne_zero h))).trans (height_le_ringKrullDim_of_ne_top hn)
  | succ d ih =>
    obtain ⟨f, t, hf, ht, hk, _⟩ := exists_series_projection p d
    rw [Nat.cast_succ]
    exact (add_le_add_left ih 1).trans
      (ringKrullDim_succ_le_of_surjective f hf (mem_nonZeroDivisors_of_ne_zero ht)
        ((hk t).mpr (dvd_refl _)))

theorem dimension_principal_colon (d : ℕ) (P : Ideal (Series p d)) [P.IsPrime]
    (h : ∀ a ∈ P, a ≠ 0 → ∃ b, P = (span {a}).colon {b}) :
    (d : WithBot ENat) ≤ ringKrullDim (Series p d ⧸ P) := by
  induction d with
  | zero =>
    rw [Nat.cast_zero]
    exact ringKrullDim_nonneg_of_nontrivial
  | succ d ih =>
    obtain ⟨f, t, hf, ht, hk, htj⟩ := exists_series_projection p d
    rw [Nat.cast_succ]
    by_cases hle : P ≤ RingHom.ker f
    · exact (series_dimension_lower p d).trans (ringKrullDim_le_of_surjective
        (Ideal.Quotient.lift P f hle) (Ideal.Quotient.lift_surjective_of_surjective _ _ hf))
    obtain ⟨a, ha, hna⟩ := IsConcreteLE.not_le_iff_exists.mp hle
    change f a ≠ 0 at hna
    obtain ⟨b, hb⟩ := h a ha (fun e => hna (e ▸ map_zero f))
    have hnb : ¬ a ∣ b := by
      intro hd
      apply (show P.IsPrime from inferInstance).ne_top
      rw [hb, Ideal.eq_top_iff_one, mem_principal_colon, one_mul]
      exact hd
    obtain ⟨Q, hQ, hPQ, c, hc⟩ := principal_colon_specialization f hf ht hk htj P hna hnb
      (fun z hz => mem_principal_colon.mp (hb ▸ hz))
    have hd := ih Q (fun x hx hx0 => by
      rw [hc] at hx ⊢
      exact principal_colon_change hna hx0 hx)
    let g := (Ideal.Quotient.mk Q).comp f
    have hs : Function.Surjective g := Ideal.Quotient.mk_surjective.comp hf
    have hg : P ≤ RingHom.ker g := fun z hz => Ideal.Quotient.eq_zero_iff_mem.mpr (hPQ z hz)
    have htp : Ideal.Quotient.mk P t ≠ 0 := by
      rw [Ne, Ideal.Quotient.eq_zero_iff_mem]
      intro hm
      have he : f t = 0 := (hk t).mpr (dvd_refl _)
      have hdv := mem_principal_colon.mp (show t ∈ (span {a}).colon {b} from hb ▸ hm)
      obtain ⟨r, hr⟩ := hdv
      have hr' := congrArg f hr
      rw [map_mul, he, zero_mul, map_mul] at hr'
      obtain ⟨s, rfl⟩ := (hk r).mp ((mul_eq_zero.mp hr'.symm).resolve_left hna)
      rw [mul_left_comm a t] at hr
      exact hnb ⟨s, mul_left_cancel₀ ht hr⟩
    refine (add_le_add_left hd 1).trans (ringKrullDim_succ_le_of_surjective
      (Ideal.Quotient.lift P g hg) (Ideal.Quotient.lift_surjective_of_surjective _ _ hs)
      (mem_nonZeroDivisors_of_ne_zero htp) ?_)
    change Ideal.Quotient.mk Q (f t) = 0
    rw [(hk t).mpr (dvd_refl _), map_zero]

theorem height_one_dimension (d : ℕ) (P : Ideal (Series p d)) [P.IsPrime]
    (hp : P.height < 2) : (d : WithBot ENat) ≤ ringKrullDim (Series p d ⧸ P) :=
  dimension_principal_colon p d P fun _ ha h0 => height_one_principal_colon P hp ha h0

end B0193
